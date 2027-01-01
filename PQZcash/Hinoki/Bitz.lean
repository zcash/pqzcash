module

public import PQZcash.Fields.Binary128
public import PQZcash.Fields.PowMod
public import PQZcash.Hinoki.BitSumcheck

@[expose] public section

/-!
# The BitZ reduction: what goes through its transcript

The fifth stage of Hinoki's verifier reduces the claim of the fp64 bit sumcheck and the claim of
the masked Pallas reduction to one claim over the field with `2 ^ 128` elements. The prover sends
integer folds of the witness's columns, quotients that fix five congruences, and a GKR proof over
product trees, all masked. This file has what goes through the stage's transcript: the messages
that the verifier reads, in order, and the challenges that it samples. What the verifier computes
with them, which is the claim that the stage leaves, is in `PQZcash/Hinoki/Bitz/Claim.lean`.

The specification is `writeups/PIOP.md` of halo2, "BitZ integer folds, fingerprints, and GKR". Of
what goes through the transcript it gives, under "Transcript and encoding":

* "The reduction stream has its own transcript, with the domain `Halo2 BitZ Akita reduction v1`.
  It absorbs the 32-byte context, the Merkle root, the mixer seed, the binding evaluations, the
  two-byte grid frame, and the six-byte opening frame. The grid frame holds the base-two
  logarithms of the row and column counts. Tags follow: `compact opening work v1` when the
  relation has factored lookup checks, then `masked binary reduction v1` and
  `masked GKR products v1`." The context is the 32 bytes that the circuit transcript samples
  after the last round of the bit sumcheck.
* "An element of `F_{2^128}` is 16 bytes, and every 16-byte string is valid. A challenge is 16
  sampled bytes."
* "A masked row fold takes `⌈(64 + r) / 8⌉` bytes for `2^r` rows. The verifier rejects a value of
  `2^{64 + r}` or more. Each masked quotient is 3 bytes. The transcript absorbs every message as
  it is read."
* "Each prime candidate is 8 sampled bytes with the top and bottom bits set. The transcript keeps
  a candidate that is prime and differs from the earlier primes, and absorbs it. The primes have
  no work check."
* "A block of `k` challenges carries `⌈log₂ 3k⌉` bits of work." The check is
  `Transcript.checkWork`. "On the wire a nonce takes 2 bytes when the relation has factored
  lookup checks and 8 bytes otherwise."
* "The stream holds the masked row folds, the Pallas bridge quotient, one quotient for each
  prime, and one for each fp64 coordinate. The primes are sampled after the bridge quotient. GKR
  follows. Its root point is a block of `c + 2` challenges for `2^c` columns. Each sumcheck round
  sends two masked fields and samples one scalar. Each layer sends two masked children, samples
  a sacrifice challenge `τ`, sends two differences, and samples the scalar that joins the
  children. The verifier rejects `τ = 0`. A final block batches the four mask checks of every
  layer. The verifier rejects a stream with bytes left over."

It does not give the number of rounds of a layer, or how the primality of a candidate is tested.
Those follow the Rust alone, under `halo2_proofs/src/plonk/hinoki/pcs/`:

| Here | The Rust |
| --- | --- |
| `Bitz.header` | `exchange` in `mod.rs` |
| `Bitz.read`, `Bitz.challenge` | `Exchange::message`, `Exchange::challenge` in `mod.rs` |
| `Bitz.isPrime`, `Bitz.prime` | `is_prime`, `sample` in `bitz/prime_fingerprints.rs` |
| `Bitz.round`, `Bitz.layer` | `reduce_round`, `finish_layer` in `gkr/mod.rs` |
| `Bitz.exchange` | `reduce` in `bitz/mod.rs`, `reduce_witness_with_auxiliary` in `gkr/mod.rs` |

The first layer of the product tree joins two blocks of lanes, and has a round for each of the
`c + 2` coordinates of a lane. The layer at depth `d` of the rows has `d` rounds for the rows
and `c + 3` for the lanes and the coordinate that joined them. The Rust tests primality by trial
division and then by Miller–Rabin on seven fixed bases.

## One difference, and two tests of counts

The Rust samples candidates until one is a prime that differs from the earlier ones. A
computation here is finite, so `Bitz.prime` takes a bound on the candidates, and the stage is
refused if none of them will do. The verifier's bound is `primeAttempts`. The bound only refuses:
with a larger one the exchange accepts whatever it accepted, and leaves the same
(`exchange_mono`, `runExchange_mono`). A run meets the bound with a chance of at most
`1 / 2 ^ 131` for each query, since the test takes one candidate in 49
(`Composition.Limits.primeLimit_prob_le` in
`PQZcash/Hinoki/Soundness/Composition/Limits/Prime.lean`).

The Rust refuses a congruence with more leaves than two lanes of the product tree hold, after
the quotients and before the root point. That is a count of what is computed with the messages,
so the exchange takes it as a function of the folds, `fits`, and refuses at the same place. The
stage gives it the count of `PQZcash/Hinoki/Bitz/Claim.lean`.

The Rust also tests, before the last block of challenges, that the rounds read all the masks of
the rounds that the layout has, and that there are four checks of the masks for each layer.
Both hold of the rounds that the exchange reads, for every layout (`layerRounds_gkr`), so there
is no such test here.

## What is proved

An accepted exchange read folds and quotients in their ranges, congruences that fit, and three
primes, no two of them the same, each of which passes the test of primality and is an integer of
64 bits with its top bit set (`Read`, by `of_exchange` and `of_runExchange`). The test takes
every prime below `2 ^ 64` (`isPrime_of_prime` in `PQZcash/Hinoki/Bitz/Primality.lean`). That what
it takes from `2 ^ 63` on is prime is not proved: it is the Rust's test, on seven bases that the
Rust says are enough for every integer below `2 ^ 64`, and what rests on it takes that the bases are
enough as a hypothesis (`BasesSuffice`).

## What it leaves

`Bitz.Messages` is what the verifier read and sampled, in order, and the stage's transcript. A
refusal is the state of the exchange where it stopped, so that a refused run can be compared too.

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the stage for the Recovery key on every recorded
run that got to it, with BLAKE3 for the oracles, and compares the two transcripts with the run
(`Capture.bitzAgreesWith` in `PQZcash/Hinoki/Capture/Key.lean`): the circuit transcript with the
sampled context, and every byte that the reduction's transcript hashed. `§ Small cases`
has the kernel check the test of primality on known integers and the refusals that need no hash.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Bitz

/-! ## The exchange -/

/-- The verifier's side of the exchange: the reduction's transcript, what is left of the
reduction stream, and whether a nonce takes 2 bytes of the stream. -/
structure Exchange where
  /-- The transcript of the reduction. -/
  transcript : Transcript
  /-- What is left of the reduction stream. -/
  bytes : List UInt8
  /-- Whether a nonce is 2 bytes of the stream, and 8 if not. -/
  compactWork : Bool

/-- A step of the exchange. It goes on with a new state, or it refuses, and a refusal is the state
where it stopped (`PQZcash/Hinoki/Step.lean`). -/
abbrev Step := Hinoki.Step Exchange

open PQZcash.Hinoki.Step (refuse)

/-- Read a message of `length` bytes, which the transcript absorbs (`Exchange::message`). -/
def read (length : ℕ) : Step (List UInt8) :=
  get >>= fun e =>
    match readBytes length e.bytes with
    | some (message, rest) =>
      set { e with bytes := rest, transcript := e.transcript.absorb message } >>= fun _ =>
        Pure.pure message
    | none => refuse

/-- The element of the field with `2 ^ 128` elements that 16 bytes spell: bit `i` of the integer
that they are, least significant byte first, is the coefficient of `X ^ i` (`F128::from_bytes`). -/
def fieldOfBytes (bytes : List UInt8) : F128 :=
  BF128Ghash.ofBitVec (BitVec.ofNat 128 (ofListLE bytes))

/-- The 16 bytes of an element of the field with `2 ^ 128` elements, least significant first
(`F128::to_bytes`). -/
def fieldBytes (x : F128) : List UInt8 := toListLE 16 x.toBitVec.toNat

/-- An element of the field is written in 16 bytes. -/
theorem length_fieldBytes (x : F128) : (fieldBytes x).length = 16 := length_toListLE _ _

/-- The 16 bytes of an element spell the element. -/
theorem fieldOfBytes_fieldBytes (x : F128) : fieldOfBytes (fieldBytes x) = x := by
  have hlt : x.toBitVec.toNat < 256 ^ 16 := by
    have h := x.toBitVec.isLt
    have h256 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
    rw [h256]
    exact h
  rw [fieldOfBytes, fieldBytes, ofListLE_toListLE_of_lt hlt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BF128Ghash.ofBitVec_toBitVec]

/-- An element has one spelling: the 16 bytes of the element that 16 bytes spell are those
bytes. -/
theorem fieldBytes_fieldOfBytes {bytes : List UInt8} (hlength : bytes.length = 16) :
    fieldBytes (fieldOfBytes bytes) = bytes := by
  have hlt : ofListLE bytes < 2 ^ 128 := by
    have h := ofListLE_lt bytes
    rw [hlength] at h
    exact h.trans_eq (by norm_num)
  have hlist := toListLE_ofListLE bytes
  rw [hlength] at hlist
  change toListLE 16 (BitVec.ofNat 128 (ofListLE bytes)).toNat = bytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hlist]

/-- Read a field element: a message of 16 bytes (`Exchange::field`). -/
def field : Step F128 := read 16 >>= fun bytes => Pure.pure (fieldOfBytes bytes)

/-- Read an integer of `width` bytes, least significant first (`Exchange::integer`). -/
def integer (width : ℕ) : Step ℕ := read width >>= fun bytes => Pure.pure (ofListLE bytes)

/-- Sample `count` field elements, 16 bytes each (`fields`). -/
def fields : ℕ → Step (List F128)
  | 0 => Pure.pure []
  | count + 1 =>
    get >>= fun e =>
      (e.transcript.sample 16 : Blake3Comp _) >>= fun (bytes, sampled) =>
        set { e with transcript := sampled } >>= fun _ =>
          fields count >>= fun rest => Pure.pure (fieldOfBytes bytes.toList :: rest)

/-- The number of bytes of a nonce on the stream: 2 if the key's nonces are compact, and 8 if not
(`Exchange::challenge` reads so many). -/
def nonceWidth (compactWork : Bool) : ℕ := if compactWork then 2 else 8

/-- **A block of challenges** (`Exchange::challenge`): `coordinates` field elements, behind a
proof of work of `⌈log₂ (3 * coordinates)⌉` bits on the next nonce of the stream. An empty block
reads nothing. A refused proof of work leaves the transcript as it was. -/
def challenge (coordinates : ℕ) : Step (List F128) :=
  if coordinates = 0 then Pure.pure []
  else
    get >>= fun e =>
      match readBytes (if e.compactWork then 2 else 8) e.bytes with
      | some (nonce, rest) =>
        (e.transcript.checkWork (arity (3 * coordinates)) (UInt64.ofNat (ofListLE nonce)) :
          Blake3Comp _) >>= fun
          | some checked =>
            set { e with bytes := rest, transcript := checked } >>= fun _ => fields coordinates
          | none => throw { e with bytes := rest }
      | none => refuse

/-- One challenge, behind its proof of work (`Exchange::scalar`). -/
def scalar : Step F128 := challenge 1 >>= fun block => Pure.pure (block.headD 0)

/-! ## The primes -/

/-- The number of zero bits below the lowest set bit of a number of at most `bits` bits
(`trailing_zeros`). It is `bits` for zero. -/
def trailingZeros : ℕ → ℕ → ℕ
  | 0, _ => 0
  | bits + 1, m => if m % 2 = 1 then 0 else trailingZeros bits (m / 2) + 1

/-- A number is a multiple of 2 to the number of its trailing zeros. -/
theorem two_pow_trailingZeros_dvd (bits m : ℕ) : 2 ^ trailingZeros bits m ∣ m := by
  induction bits generalizing m with
  | zero => simp [trailingZeros]
  | succ bits ih =>
    rw [trailingZeros]
    split
    · simp
    · obtain ⟨half, rfl⟩ : 2 ∣ m := by omega
      rw [Nat.mul_div_cancel_left half (by norm_num : 0 < 2), pow_succ']
      exact Nat.mul_dvd_mul_left 2 (ih half)

/-- **Whether an integer below `2 ^ 64` is prime, by the test of the Rust** (`is_prime`): trial
division by the primes up to 37, and then Miller–Rabin on seven bases. For a base `a` that is
not a multiple of `n`, with `n - 1 = 2 ^ twos * odd`, the test passes if `a ^ odd` is 1 modulo
`n`, or if `a ^ (odd * 2 ^ i)` is `n - 1` for an `i` below `twos`. The powers are taken by
`Fields.powMod64`. -/
def isPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else
    match [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].find? (n % · == 0) with
    | some small => n == small
    | none =>
      let twos := trailingZeros 64 (n - 1)
      let odd := (n - 1) >>> twos
      [2, 325, 9375, 28178, 450775, 9780504, 1795265022].all fun base =>
        base % n == 0 || powMod64 base odd n == 1
          || (List.range twos).any fun i => powMod64 base (odd * 2 ^ i) n == n - 1

/-- The candidate that 8 sampled bytes are: their integer, least significant byte first, with
its top bit and its bottom bit set. -/
def candidateOf (bytes : List UInt8) : ℕ := ofListLE bytes ||| 2 ^ 63 ||| 1

/-- **Sample a prime** that is none of `earlier`, within `attempts` candidates (`sample` in
`prime_fingerprints.rs`). A candidate is 8 sampled bytes. One that is prime and new is absorbed,
as its 8 bytes, and is the prime. With no candidate left, the stage is refused. The Rust has no
such bound: it samples until a candidate will do. -/
def prime (earlier : List ℕ) : ℕ → Step ℕ
  | 0 => refuse
  | attempts + 1 =>
    get >>= fun e =>
      (e.transcript.sample 8 : Blake3Comp _) >>= fun (bytes, sampled) =>
        let candidate := candidateOf bytes.toList
        if !earlier.contains candidate && isPrime candidate then
          set { e with transcript := sampled.absorb (encodeU64 candidate) } >>= fun _ =>
            Pure.pure candidate
        else set { e with transcript := sampled } >>= fun _ => prime earlier attempts

/-- The number of candidates that the verifier allows a prime. The Rust has no limit. At least
one candidate in 49 is prime (`card_primes_ge` in `PQZcash/Hinoki/Bitz/PrimeCount.lean`), so
`4500` of them hold no prime with a chance below `2 ^ -133`, if the samples are uniform, and
4,404 is the least number for a chance below `2 ^ -131`. `Composition.Limits.primeError_le`
has the bound `1 / 2 ^ 131` for each query. -/
def primeAttempts : ℕ := 4500

/-- `count` primes, one after another, each new and each within `attempts` candidates. -/
def primes (attempts : ℕ) : ℕ → List ℕ → Step (List ℕ)
  | 0, found => Pure.pure found
  | count + 1, found =>
    prime found attempts >>= fun next => primes attempts count (found ++ [next])

/-! ## The product tree -/

/-- A round of a sumcheck of the product tree (`reduce_round`): the two masked fields that the
prover sent, which are an endpoint of the round's polynomial and its leading coefficient, and the
challenge. -/
structure Round where
  /-- The masked endpoint. -/
  endpoint : F128
  /-- The masked leading coefficient. -/
  high : F128
  /-- The challenge of the round. -/
  challenge : F128
  deriving DecidableEq

/-- A layer of the product tree, as it goes through the transcript (`finish_layer`): its rounds,
the two masked children, the challenge of the sacrifice, the two differences that the prover
sent for it, and the challenge that joins the children. -/
structure Layer where
  /-- The rounds, in the order of the transcript. -/
  rounds : List Round
  /-- The masked left child. -/
  left : F128
  /-- The masked right child. -/
  right : F128
  /-- The challenge of the sacrifice, which is not zero. -/
  tau : F128
  /-- The first difference of the sacrifice. -/
  first : F128
  /-- The second difference of the sacrifice. -/
  second : F128
  /-- The challenge that joins the two children. -/
  join : F128
  deriving DecidableEq

/-- A round: two masked fields, and a challenge. -/
def round : Step Round :=
  field >>= fun endpoint => field >>= fun high => scalar >>= fun challenge =>
    Pure.pure { endpoint := endpoint, high := high, challenge := challenge }

/-- `count` rounds, one after another. -/
def rounds : ℕ → Step (List Round)
  | 0 => Pure.pure []
  | count + 1 => round >>= fun first => rounds count >>= fun rest => Pure.pure (first :: rest)

/-- **A layer** of `count` rounds: the rounds, the two masked children, the challenge of the
sacrifice, which is refused if it is zero, the two differences, and the challenge that joins the
children. -/
def layer (count : ℕ) : Step Layer :=
  rounds count >>= fun rounds => field >>= fun left => field >>= fun right =>
    scalar >>= fun tau =>
      if tau = 0 then refuse
      else
        field >>= fun first => field >>= fun second => scalar >>= fun join =>
          Pure.pure
            { rounds := rounds, left := left, right := right, tau := tau, first := first,
              second := second, join := join }

/-- Layers, one after another, by their numbers of rounds. -/
def layers : List ℕ → Step (List Layer)
  | [] => Pure.pure []
  | count :: counts =>
    layer count >>= fun first => layers counts >>= fun rest => Pure.pure (first :: rest)

/-- The numbers of rounds of the layers of the product tree over a grid, in the order of the
transcript: the layer that joins the two blocks of lanes, and then a layer for each bit of a row
address. -/
def layerRounds (grid : Grid) : List ℕ :=
  (grid.logColumns + 2) :: (List.range grid.logRows).map (grid.logColumns + 3 + ·)

/-- **The rounds of the layers are what the layout of the masks counts**, for every layout: two
masks for each round are all the masks of the rounds that the layout has, and there is a layer
for each of its layers (`BitzLayout.gkr`). The Rust tests both counts before it batches the
checks of the masks (`State::finish`). With the rounds that `layerRounds` gives, the test never
refuses, so the exchange here does not make it. -/
theorem layerRounds_gkr (l : BitzLayout) :
    2 * (layerRounds l.grid).sum = l.gkr.roundWords
      ∧ (layerRounds l.grid).length = l.gkr.layers := by
  have hsum : ∀ c r : ℕ,
      ((List.range r).map fun depth => 2 * (c + 2 + depth)).sum + 2 * (c + 2 + r)
        = 2 * (c + 2 + ((List.range r).map (c + 3 + ·)).sum) := by
    intro c r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  constructor
  · have h := hsum l.grid.logColumns l.grid.logRows
    simp only [layerRounds, List.sum_cons, BitzLayout.gkr, MaskLayout.withTree,
      MaskLayout.ofGrid, List.range_one, List.map_cons, List.map_nil, List.sum_nil]
    omega
  · simp [layerRounds, BitzLayout.gkr, MaskLayout.withTree, MaskLayout.ofGrid]

/-! ## The stage's messages -/

/-- What the verifier reads and samples in the reduction, in order. -/
structure Messages where
  /-- The masked row folds: one for each active column and each coordinate. -/
  folds : List ℕ
  /-- The masked quotient of the Pallas bridge. -/
  bridgeQuotient : ℕ
  /-- The three primes. -/
  primes : List ℕ
  /-- The masked quotients of the five congruences: one for each prime, and one for each
  coordinate of the fp64 extension. -/
  quotients : List ℕ
  /-- The root point of the product tree: a challenge for each coordinate of a lane. -/
  point : List F128
  /-- The layers of the product tree. -/
  layers : List Layer
  /-- The challenges that batch the checks of the masks: four for each layer. -/
  batch : List F128
  deriving DecidableEq

/-- Integers of `width` bytes, one after another, each below `bound`: a larger one is refused
after the transcript has absorbed it. -/
def integers (width bound : ℕ) : ℕ → Step (List ℕ)
  | 0 => Pure.pure []
  | count + 1 =>
    integer width >>= fun first =>
      if bound ≤ first then refuse
      else integers width bound count >>= fun rest => Pure.pure (first :: rest)

/-- **What goes through the reduction's transcript** (`reduce` in `bitz/mod.rs`), after its
header, for the layout of the key and a bound on the candidates of a prime. The masked row folds
are read, then the quotient of the Pallas bridge. Three primes are sampled, and five more
quotients are read. There the exchange is refused if the congruences do not fit the lanes of the
product tree, which `fits` says of the folds that were read. The root point is a block of
challenges, the layers of the product tree follow, and a last block batches the checks of the
masks. The stream has to be used up. -/
def exchange (attempts : ℕ) (layout : BitzLayout) (fits : List ℕ → Bool) : Step Messages :=
  integers (divCeil layout.foldBits 8) (2 ^ layout.foldBits) layout.folds >>= fun folds =>
    integers 3 (2 ^ 24) 1 >>= fun bridge =>
      primes attempts 3 [] >>= fun primes =>
        integers 3 (2 ^ 24) 5 >>= fun quotients =>
          if !fits folds then refuse
          else
            challenge (layout.grid.logColumns + 2) >>= fun point =>
              layers (layerRounds layout.grid) >>= fun layers =>
                challenge (4 * (layout.grid.logRows + 1)) >>= fun batch =>
                  get >>= fun e =>
                    if e.bytes.isEmpty then
                      Pure.pure
                        { folds := folds, bridgeQuotient := bridge.headD 0, primes := primes,
                          quotients := quotients, point := point, layers := layers,
                          batch := batch }
                    else refuse

/-- **The messages that the reduction's transcript absorbs first** (`exchange` in `mod.rs`): the
context, the root, the mixer seed and the binding evaluations of the proof, the logarithms of the
grid's rows and columns as a byte each, the frame of the opening's parameters, and the tags. The
first tag is there only if the nonces are compact. -/
def header (context : Vector UInt8 32) (proof : Proof) (grid : Grid) (frame : Vector UInt8 6)
    (compactWork : Bool) : List (List UInt8) :=
  [context.toList, proof.root.toList, proof.mixerSeed.toList, proof.bindingValues.toList,
    [UInt8.ofNat grid.logRows, UInt8.ofNat grid.logColumns], frame.toList]
    ++ (if compactWork then ["compact opening work v1".toUTF8.toList] else [])
    ++ ["masked binary reduction v1".toUTF8.toList, "masked GKR products v1".toUTF8.toList]

/-- What the exchange leaves: the context, the circuit transcript after it sampled the context,
what was read and sampled, and the reduction's transcript. -/
structure Output where
  /-- The context that the circuit transcript sampled. -/
  context : Vector UInt8 32
  /-- The circuit transcript, after the sample. It is not used again. -/
  circuit : Transcript
  /-- What the verifier read and sampled. -/
  messages : Messages
  /-- The transcript of the reduction, after the exchange. -/
  transcript : Transcript

/-- A refused exchange: the circuit transcript after it sampled the context, and the state of
the exchange where it stopped. -/
structure Refusal where
  /-- The circuit transcript, after the sample. -/
  circuit : Transcript
  /-- The exchange where it stopped. -/
  exchange : Exchange

/-- **The exchange of the reduction, from the circuit transcript after the bit sumcheck**
(`verify_inner`, from the sample of the context to `verify_reduction`), for a layout, whether
the congruences fit for the folds that are read, the frame of the opening's parameters, and
whether the nonces are compact. The circuit transcript samples the context. The reduction's
transcript absorbs its header, and the exchange runs on the proof's reduction stream. -/
def runExchange (attempts : ℕ) (layout : BitzLayout) (fits : List ℕ → Bool)
    (frame : Vector UInt8 6) (compactWork : Bool) (proof : Proof) (circuit : Transcript) :
    Blake3Comp (Except Refusal Output) :=
  circuit.sample 32 >>= fun (context, circuit) =>
    let start : Exchange :=
      { transcript := (Transcript.new .fp64Reduction).absorbAll
          (header context proof layout.grid frame compactWork)
        bytes := proof.reduction
        compactWork := compactWork }
    ((exchange attempts layout fits).run start).run >>= fun result =>
      Pure.pure (match result with
        | .ok (messages, last) =>
          .ok { context := context, circuit := circuit, messages := messages,
                transcript := last.transcript }
        | .error stopped => .error { circuit := circuit, exchange := stopped })

/-! ## More candidates for a prime

The bound on the candidates of a prime only refuses. With a larger bound, whatever was accepted
is accepted, with the same messages and the same transcript. -/

/-- A prime within one more candidate extends the prime. -/
theorem prime_succ_extends (earlier : List ℕ) (attempts : ℕ) :
    Step.Extends (prime earlier attempts) (prime earlier (attempts + 1)) := by
  induction attempts with
  | zero => exact Step.extends_refuse _
  | succ attempts ih =>
    unfold prime
    refine Step.Extends.bind (Step.Extends.refl _) fun e => ?_
    refine Step.Extends.bind (Step.Extends.refl _) fun sampled => ?_
    obtain ⟨bytes, sampled⟩ := sampled
    dsimp only
    split
    · exact Step.Extends.refl _
    · exact Step.Extends.bind (Step.Extends.refl _) fun _ => ih

/-- A prime within more candidates extends the prime within fewer. -/
theorem prime_mono {few many : ℕ} (h : few ≤ many) (earlier : List ℕ) :
    Step.Extends (prime earlier few) (prime earlier many) := by
  induction h with
  | refl => exact Step.Extends.refl _
  | step _ ih => exact ih.trans (prime_succ_extends _ _)

/-- Primes within more candidates extend the same number of primes within fewer. -/
theorem primes_mono {few many : ℕ} (h : few ≤ many) (count : ℕ) (found : List ℕ) :
    Step.Extends (primes few count found) (primes many count found) := by
  induction count generalizing found with
  | zero => exact Step.Extends.refl _
  | succ count ih =>
    unfold primes
    exact Step.Extends.bind (prime_mono h found) fun _ => ih _

/-- **A larger bound on the candidates changes nothing that is accepted.** The exchange within
more candidates of a prime accepts whatever the exchange within fewer accepts, and leaves the
same messages and the same state. -/
theorem exchange_mono {few many : ℕ} (h : few ≤ many) (layout : BitzLayout)
    (fits : List ℕ → Bool) :
    Step.Extends (exchange few layout fits) (exchange many layout fits) := by
  unfold exchange
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  exact Step.Extends.bind (primes_mono h 3 []) fun _ => Step.Extends.refl _

/-! ## What an accepted exchange read -/

/-- Sampled field elements are as many as were asked for. -/
theorem length_of_fields {O : blake3.Tables} {count : ℕ} {e last : Exchange}
    {sampled : List F128} (h : (fields count).result O e = .ok (sampled, last)) :
    sampled.length = count := by
  induction count generalizing e sampled last with
  | zero =>
    rw [fields, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ count ih =>
    rw [fields] at h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨⟨bytes, drawn⟩, state, -, h⟩ := Step.of_result_bind h
    dsimp only at h
    obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, ih hrest]

/-- A block of challenges is as long as was asked for. -/
theorem length_of_challenge {O : blake3.Tables} {coordinates : ℕ} {e last : Exchange}
    {block : List F128} (h : (challenge coordinates).result O e = .ok (block, last)) :
    block.length = coordinates := by
  rw [challenge] at h
  split at h
  · rename_i hzero
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, hzero]
    rfl
  · obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    split at h
    · obtain ⟨checked, state, -, h⟩ := Step.of_result_bind h
      split at h
      · obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
        exact length_of_fields h
      · exact absurd h (by intro h'; cases h')
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)

/-- Rounds that were read are as many as were asked for. -/
theorem length_of_rounds {O : blake3.Tables} {count : ℕ} {e last : Exchange}
    {read : List Round} (h : (rounds count).result O e = .ok (read, last)) :
    read.length = count := by
  induction count generalizing e read last with
  | zero =>
    rw [rounds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ count ih =>
    rw [rounds] at h
    obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, ih hrest]

/-- A prime that was sampled is none of the earlier ones, passes the test, and is an integer of
64 bits with its top bit set. -/
theorem of_prime {O : blake3.Tables} {earlier : List ℕ} {attempts : ℕ} {e last : Exchange}
    {p : ℕ} (h : (prime earlier attempts).result O e = .ok (p, last)) :
    p ∉ earlier ∧ isPrime p = true ∧ 2 ^ 63 ≤ p ∧ p < 2 ^ 64 := by
  induction attempts generalizing e with
  | zero =>
    rw [prime, Step.result_refuse] at h
    exact absurd h (by simp)
  | succ attempts ih =>
    rw [prime] at h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨⟨bytes, sampled⟩, state, -, h⟩ := Step.of_result_bind h
    dsimp only at h
    split at h
    · rename_i hcandidate
      obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hcandidate
      refine ⟨fun hmem => ?_, hcandidate.2, Nat.le_trans Nat.right_le_or Nat.left_le_or, ?_⟩
      · rw [List.contains_iff_mem.mpr hmem] at hcandidate
        exact absurd hcandidate.1 (by simp)
      · have hbytes : ofListLE bytes.toList < 2 ^ 64 := by
          have hlt := ofListLE_lt bytes.toList
          rw [Vector.length_toList] at hlt
          calc ofListLE bytes.toList < 256 ^ 8 := hlt
            _ = 2 ^ 64 := by norm_num
        exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hbytes (by norm_num)) (by norm_num)
    · obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
      exact ih h

/-- Primes that were sampled one after another, after those found: as many as were asked for,
each of which passes the test and is of 64 bits with its top bit set, and no two of them the
same if no two of those found were. -/
theorem of_primes {O : blake3.Tables} {attempts count : ℕ} {found out : List ℕ}
    {e last : Exchange} (h : (primes attempts count found).result O e = .ok (out, last)) :
    ∃ new, out = found ++ new ∧ new.length = count ∧ (found.Nodup → out.Nodup)
      ∧ ∀ p ∈ new, isPrime p = true ∧ 2 ^ 63 ≤ p ∧ p < 2 ^ 64 := by
  induction count generalizing e found with
  | zero =>
    rw [primes, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [h.1], rfl, fun hfound => h.1 ▸ hfound, by simp⟩
  | succ count ih =>
    rw [primes] at h
    obtain ⟨next, state, hnext, h⟩ := Step.of_result_bind h
    obtain ⟨hnew, hprime, hlarge⟩ := of_prime hnext
    obtain ⟨new, hout, hlength, hnodup, hall⟩ := ih h
    refine ⟨next :: new, by simp [hout], by simp [hlength], fun hfound => hnodup ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hfound, List.nodup_singleton next, fun a ha b hb heq => hnew ?_⟩
      rw [List.mem_singleton] at hb
      rw [← hb, ← heq]
      exact ha
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hprime, hlarge⟩
      · exact hall p hp

/-- Integers that were read one after another are as many as were asked for, and each is below
the bound. -/
theorem of_integers {O : blake3.Tables} {width bound count : ℕ} {e last : Exchange}
    {found : List ℕ} (h : (integers width bound count).result O e = .ok (found, last)) :
    found.length = count ∧ ∀ x ∈ found, x < bound := by
  induction count generalizing e found last with
  | zero =>
    rw [integers, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | succ count ih =>
    rw [integers] at h
    obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
    · rename_i hbound
      obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hlength, hall⟩ := ih hrest
      rw [← h.1]
      refine ⟨by simp [hlength], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hall x hx

/-- **What an accepted exchange read**, for a layout and the test of whether the congruences
fit. -/
structure Read (layout : BitzLayout) (fits : List ℕ → Bool) (m : Messages) : Prop where
  /-- There is a masked fold for each active column and each coordinate. -/
  folds_length : m.folds.length = layout.folds
  /-- A masked fold is an integer of as many bits as a fold has. -/
  folds_lt : ∀ fold ∈ m.folds, fold < 2 ^ layout.foldBits
  /-- The masked quotient of the Pallas bridge is an integer of 24 bits. -/
  bridgeQuotient_lt : m.bridgeQuotient < 2 ^ 24
  /-- There is a masked quotient for each of the five congruences. -/
  quotients_length : m.quotients.length = 5
  /-- A masked quotient is an integer of 24 bits. -/
  quotients_lt : ∀ quotient ∈ m.quotients, quotient < 2 ^ 24
  /-- There are three primes. -/
  primes_length : m.primes.length = 3
  /-- No two of the primes are the same. -/
  primes_nodup : m.primes.Nodup
  /-- Each prime passes the test of primality, and is an integer of 64 bits with its top bit
  set. -/
  primes : ∀ p ∈ m.primes, isPrime p = true ∧ 2 ^ 63 ≤ p ∧ p < 2 ^ 64
  /-- The congruences fit the product tree, for the folds that were read. -/
  fits : fits m.folds = true

/-- **What an accepted exchange read.** The masked folds and the masked quotients are as many as
the layout has, and each is in its range. There are three primes, no two of them the same, and
each passes the test of primality and is an integer of 64 bits with its top bit set. The
congruences fit, for the folds that were read. -/
theorem of_exchange {O : blake3.Tables} {attempts : ℕ} {layout : BitzLayout}
    {fits : List ℕ → Bool} {e last : Exchange} {m : Messages}
    (h : (exchange attempts layout fits).result O e = .ok (m, last)) : Read layout fits m := by
  unfold exchange at h
  obtain ⟨folds, state, hfolds, h⟩ := Step.of_result_bind h
  obtain ⟨bridge, state, hbridge, h⟩ := Step.of_result_bind h
  obtain ⟨found, state, hprimes, h⟩ := Step.of_result_bind h
  obtain ⟨quotients, state, hquotients, h⟩ := Step.of_result_bind h
  obtain ⟨new, hfound, hlength, hnodup, hall⟩ := of_primes hprimes
  rw [List.nil_append] at hfound
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · rename_i hfits
    obtain ⟨point, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨layers, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨batch, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      have hbridgeLt : bridge.headD 0 < 2 ^ 24 := by
        match bridge, of_integers hbridge with
        | [quotient], ⟨_, hall⟩ => exact hall quotient (List.mem_singleton.mpr rfl)
      exact
        { folds_length := (of_integers hfolds).1
          folds_lt := (of_integers hfolds).2
          bridgeQuotient_lt := hbridgeLt
          quotients_length := (of_integers hquotients).1
          quotients_lt := (of_integers hquotients).2
          primes_length := by rw [hfound, hlength]
          primes_nodup := hnodup List.nodup_nil
          primes := by rw [hfound]; exact hall
          fits := by simpa using hfits }
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)

/-! ## The exchange from the circuit transcript, against fixed oracles -/

/-- What `runExchange` computes, against fixed oracles: the exchange from the transcript that
has absorbed the header, with the context that the circuit transcript samples. -/
theorem runTables_runExchange (O : blake3.Tables) (attempts : ℕ) (layout : BitzLayout)
    (fits : List ℕ → Bool) (frame : Vector UInt8 6) (compactWork : Bool) (proof : Proof)
    (circuit : Transcript) :
    (runExchange attempts layout fits frame compactWork proof circuit).runTables O
      = match (circuit.sample 32).runTables O with
        | (context, sampled) =>
          match (exchange attempts layout fits).result O
              { transcript := (Transcript.new .fp64Reduction).absorbAll
                  (header context proof layout.grid frame compactWork)
                bytes := proof.reduction
                compactWork := compactWork } with
          | .ok (messages, last) =>
            .ok { context := context, circuit := sampled, messages := messages,
                  transcript := last.transcript }
          | .error stopped => .error { circuit := sampled, exchange := stopped } := by
  unfold runExchange
  rw [runTables_bind]
  generalize (circuit.sample 32).runTables O = first
  obtain ⟨context, sampled⟩ := first
  dsimp only
  rw [runTables_bind, runTables_pure]
  rfl

/-- **With more candidates for a prime, the exchange from the circuit transcript accepts whatever
it accepted with fewer, and leaves the same.** So does a verifier with no bound at all, which is
the Rust's, wherever it ends. -/
theorem runExchange_mono {O : blake3.Tables} {few many : ℕ} (hle : few ≤ many)
    {layout : BitzLayout} {fits : List ℕ → Bool} {frame : Vector UInt8 6} {compactWork : Bool}
    {proof : Proof} {circuit : Transcript} {output : Output}
    (h : (runExchange few layout fits frame compactWork proof circuit).runTables O
      = .ok output) :
    (runExchange many layout fits frame compactWork proof circuit).runTables O = .ok output := by
  rw [runTables_runExchange] at h ⊢
  generalize (circuit.sample 32).runTables O = first at h ⊢
  obtain ⟨context, sampled⟩ := first
  dsimp only at h ⊢
  split at h
  · rename_i messages last hresult
    rw [exchange_mono hle layout fits O _ _ hresult]
    exact h
  · exact absurd h (by simp)

/-- **What an accepted exchange from the circuit transcript read**: folds and quotients in their
ranges, three primes that pass the test, and congruences that fit (`Read`). -/
theorem of_runExchange {O : blake3.Tables} {attempts : ℕ} {layout : BitzLayout}
    {fits : List ℕ → Bool} {frame : Vector UInt8 6} {compactWork : Bool} {proof : Proof}
    {circuit : Transcript} {output : Output}
    (h : (runExchange attempts layout fits frame compactWork proof circuit).runTables O
      = .ok output) : Read layout fits output.messages := by
  rw [runTables_runExchange] at h
  generalize (circuit.sample 32).runTables O = first at h
  obtain ⟨context, sampled⟩ := first
  dsimp only at h
  split at h
  · rename_i messages last hresult
    rw [Except.ok.injEq] at h
    rw [← h]
    exact of_exchange hresult
  · exact absurd h (by simp)

/-! ## Small cases

The test of primality on known integers, the numbers of rounds for the grid of the Recovery key,
and the exchange against oracles that answer with fixed bytes. The kernel checks them. -/

/-- The test takes 2, 37, 41, `2 ^ 61 - 1` and `2 ^ 64 - 59`, the last of which is the order of
the fp64 field and is prime (`Fields.Fp64.modulus_prime`). It refuses 0, 1 and 4, and 561 and
2047, which have a factor below 37. It refuses two products whose least factor is above 37, so
that the trial division passes them on: `3215031751 = 151 * 751 * 28351` and
`(2 ^ 32 - 5) * (2 ^ 32 - 17)`. And it refuses `2 ^ 64 - 1`. -/
example :
    [2, 37, 41, 2 ^ 61 - 1, 2 ^ 64 - 59].all isPrime = true
      ∧ [0, 1, 4, 561, 2047, 3215031751, (2 ^ 32 - 5) * (2 ^ 32 - 17), 2 ^ 64 - 1].all
        (!isPrime ·) = true
      ∧ 3215031751 = 151 * 751 * 28351 := by
  decide +kernel

/-- The trailing zeros of 1, of 12, of `2 ^ 63` and of zero. -/
example :
    trailingZeros 64 1 = 0 ∧ trailingZeros 64 12 = 2 ∧ trailingZeros 64 (2 ^ 63) = 63
      ∧ trailingZeros 64 0 = 64 := by
  decide +kernel

/-- A candidate has its top bit and its bottom bit set. -/
example :
    candidateOf (List.replicate 8 0) = 2 ^ 63 + 1
      ∧ candidateOf [2, 0, 0, 0, 0, 0, 0, 0x7f] = 2 ^ 63 + 0x7f * 2 ^ 56 + 3 := by
  decide +kernel

/-- For the grid of the Recovery key, `2 ^ 16` rows and `2 ^ 6` columns, the product tree has 17
layers and 272 rounds: 8 in the first layer, and 9 to 24 in the others. Two masks a round and 17
layers are what the layout of the masks has (`BitzLayout.gkr`). -/
example :
    let grid : Grid := { logRows := 16, logColumns := 6 }
    (layerRounds grid).length = 17 ∧ (layerRounds grid).sum = 272
      ∧ (layerRounds grid).take 3 = [8, 9, 10] ∧ (layerRounds grid).getLast? = some 24
      ∧ ((MaskLayout.ofGrid grid).withTree (6 + 2 + 16) 1).roundWords = 2 * 272
      ∧ ((MaskLayout.ofGrid grid).withTree (6 + 2 + 16) 1).layers = 17 := by
  decide +kernel

/-- A block of 1, of 8 and of 68 challenges carries 2, 5 and 8 bits of work. -/
example : arity (3 * 1) = 2 ∧ arity (3 * 8) = 5 ∧ arity (3 * 68) = 8 := by decide +kernel

/-- Oracles for the tests. A proof of work is always accepted: its hash is zeros. A query of a
transcript is answered with one byte in every place, which is the first of `bytes` whose bound is
above the length of the query, and `last` if there is none. -/
def testTables (bytes : List (ℕ × UInt8)) (last : UInt8) : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (context, asked) =>
    if context = .openingWork then Vector.replicate 64 0
    else
      Vector.replicate 64
        (((bytes.find? fun (bound, _) => asked.length < bound).map fun (_, byte) => byte).getD
          last)
  | .merkleLeaf => fun _ => Vector.replicate 32 0
  | .merkleSaltedLeaf => fun _ => Vector.replicate 32 0
  | .merkleNode => fun _ => Vector.replicate 32 0
  | .bindingWeights => fun _ => Vector.replicate 64 0

/-- What a step leaves, for a test: the number of steps of its transcript, the bytes that are
left of the stream, and whether it was refused. -/
structure TestOutcome where
  /-- The number of steps of the transcript. -/
  steps : ℕ
  /-- The number of bytes that are left of the stream. -/
  left : ℕ
  /-- Whether the step was refused. -/
  refused : Bool
  deriving DecidableEq

/-- A step from a new transcript of the reduction, on a stream with compact nonces. -/
def testStep {α : Type} (step : Step α) (O : blake3.Tables) (stream : List UInt8) : TestOutcome :=
  match step.result O
      { transcript := Transcript.new .fp64Reduction, bytes := stream, compactWork := true } with
  | .ok (_, last) =>
    { steps := last.transcript.history.length, left := last.bytes.length, refused := false }
  | .error stopped =>
    { steps := stopped.transcript.history.length, left := stopped.bytes.length, refused := true }

/-- An integer that is not below its bound is refused after the transcript has absorbed it: a
fold of 9 bytes with the top bit of its last byte set is not below `2 ^ 71`. -/
example :
    testStep (integers 9 (2 ^ 71) 1) (testTables [] 0) (List.replicate 8 0 ++ [0x80])
        = { steps := 1, left := 0, refused := true }
      ∧ testStep (integers 9 (2 ^ 71) 1) (testTables [] 0) (List.replicate 8 0 ++ [0x7f])
        = { steps := 1, left := 0, refused := false } := by
  decide +kernel

/-- The work of a block grows with the block. Against oracles that answer with ones, a work hash
has 7 leading zero bits: a block of 8 challenges, which carries 5 bits, is accepted, and a block
of 68, which carries 8, is refused with nothing absorbed. -/
example :
    testStep (challenge 8) (Pallas.testTables 1) [0, 0]
        = { steps := 9, left := 0, refused := false }
      ∧ testStep (challenge 68) (Pallas.testTables 1) [0, 0]
        = { steps := 0, left := 0, refused := true } := by
  decide +kernel

/-- The candidate of bytes of 3 is prime. Against oracles that answer with them, the first prime
takes one candidate, which is absorbed. A second prime has to be another, so it is refused when
its four candidates are spent. -/
example :
    isPrime (candidateOf (List.replicate 8 3)) = true
      ∧ testStep (primes 4 1 []) (testTables [] 3) [] = { steps := 2, left := 0, refused := false }
      ∧ testStep (primes 4 2 []) (testTables [] 3) []
        = { steps := 6, left := 0, refused := true } := by
  decide +kernel

/-- A layer whose sacrifice challenge is zero is refused: against oracles that answer with zeros,
the layer reads its two children and a nonce, samples zero, and reads no more. Against oracles
that answer with ones, it reads the two differences and a second nonce. -/
example :
    testStep (layer 0) (testTables [] 0) (List.replicate 68 0)
        = { steps := 4, left := 34, refused := true }
      ∧ testStep (layer 0) (testTables [] 1) (List.replicate 68 0)
        = { steps := 8, left := 0, refused := false } := by
  decide +kernel

/-- A layout with a grid of one row and one column, and one active column: two folds of 8
bytes, a root point of two challenges, and one layer of two rounds. -/
def testLayout : BitzLayout where
  grid := { logRows := 0, logColumns := 0 }
  firstBit := 0
  pallas := { messages := 0, products := 0, gateRounds := 0 }
  activeColumns := 1
  columnBits := 1

/-- A stream of zeros that the exchange on the small layout uses up: two folds, six quotients,
and then fields and nonces. -/
def testStream : List UInt8 := List.replicate (2 * 8 + 6 * 3 + 2 + 2 * 34 + 68 + 2) 0

/-- **The exchange on the small layout.** The oracles answer the three first samples with bytes
of 3, of 97 and of 98, whose candidates are three primes, and every later sample with bytes of
98. The congruences are taken to fit. The exchange uses the stream up, in 38 steps of its
transcript: 3 messages before the primes, 6 steps for the primes, 5 quotients, 3 steps for the
first block, 8 for the two rounds, 8 for the end of the layer, and 5 for the last block. With a
byte more in the stream it is refused. With one candidate for a prime, where each took one, it
is the same, and with none it is refused at the first prime. -/
example :
    let oracles := testTables [(60, 3), (100, 97)] 98
    let fits (_ : List ℕ) : Bool := true
    testStep (exchange 4 testLayout fits) oracles testStream
        = { steps := 38, left := 0, refused := false }
      ∧ testStep (exchange 4 testLayout fits) oracles (testStream ++ [0])
        = { steps := 38, left := 1, refused := true }
      ∧ testStep (exchange 1 testLayout fits) oracles testStream
        = { steps := 38, left := 0, refused := false }
      ∧ testStep (exchange 0 testLayout fits) oracles testStream
        = { steps := 3, left := 155, refused := true } := by
  decide +kernel

/-- Congruences that do not fit are refused after the quotients and before the root point: 14
steps of the transcript, with the nonce of the root point still in the stream. The count is of
the folds that were read, which here are two zeros. -/
example :
    let oracles := testTables [(60, 3), (100, 97)] 98
    testStep (exchange 4 testLayout fun folds => folds != [0, 0]) oracles testStream
        = { steps := 14, left := 140, refused := true }
      ∧ testStep (exchange 4 testLayout fun folds => folds == [0, 0]) oracles testStream
        = { steps := 38, left := 0, refused := false } := by
  decide +kernel

end Bitz

end PQZcash.Hinoki
