module

public import PQZcash.Hinoki.ZK.Schedule
public import PQZcash.Hinoki.ZK.PlacementSRounds
public import PQZcash.Hinoki.ZK.FiatShamirTreesBridge

@[expose] public section

/-!
# A schedule of masked steps as a prefix in rounds

`PlacementSRounds.lean` takes the prefix of the game in rounds as a structure
`Interactive.PrefixRounds`: a decoding of the verifier's coins from challenges, a reading of
these coins from the final public state, and the message of the prover before each challenge.
This file builds that structure for `Schedule.game`, for every list of steps, in the order of
an implementation: the prover sends the masked values of a step, then the verifier draws the
coins of that step.

## The rounds

A coin of code `c` is decoded from `cnt c` challenges by a public map `d c`. So a step has as
many rounds as its coins need: `cnt c` for `coins`, `mask`, `xor` and `triple`,
`cnt c₁ + cnt c₂` for `trace`, and none for `free`. With `cnt c = 1` for every code this is one
round for each recorded coin of the verifier. With `cnt c` the number of field elements of the
code it is one challenge for each field element, as `Transcript::field` draws them
(`transcript/mod.rs:75-79`): the rounds inside a coin have empty messages.

What the prover sends between two challenges is a `Chunk`: a list of values and a flag.

| `Kind` | before its coins | between its two coins | after its coins |
| --- | --- | --- | --- |
| `coins c` | nothing | | nothing |
| `free n w` | nothing: no value is sent | | nothing |
| `mask φ n c` | the `n` masked elements | | nothing |
| `xor n w c` | the `n` masked words | | nothing |
| `triple φ c` | the two masked operands | | the two differences |
| `trace n c₁ c₂` | the `n` words | the blinded combination | nothing |

The values after the coins of a step are in the chunk before the next challenge, with the
values that the next steps send before it. A step without rounds adds its values to that chunk.

## A public stop of a step

`chunk` sets the flag `halted` once the rule of a completed step has stopped the run
(`Stop.halt`): the prover sends nothing more and says so. A game in rounds may then stop on the
flag (`CompactS.flagHalt`, `Interactive.DecodedLayout.withHalt`). The flag is set after the
last coin of the step. So a stop of trace packing at its first rule is reported after its
second coin. A prover that is stuck
(`Stop.stuck`) sends nothing more and does not set the flag: that stop would read the secret,
and it has probability zero for an honest prover (`Schedule.Honest.ready`).

## Results

* `chunk_take`: a chunk does not read the challenge that follows it, or a later one.
* `chunk_of_run_done`, `run_done_events`: on a completed run the chunks and the coins are public
  values of the final log (`evChunk`, `recTape`).
* `decTape_close`: the decoded tape is within `tapeErr kind ε sch` of the tape of the game,
  where `ε c` is the distance of one decoded coin of code `c` from its law. The error is the sum
  of `ε c` over the recorded coins. For the laws `blockLaws` of the decoded challenges
  themselves it is zero (`blockLaws_coin_close`, `blockLaws_header_close`, `tapeErr_zero`).
* `prefixRounds`: the `Interactive.PrefixRounds` of `Schedule.game`. Every field is proved.
  `recH_header` is the hypothesis `hrecH` on the header of the replay.
* `Interactive.DecodedLayout.withHalt`, `CompactS.placementS_flagHalt`: a layout in rounds with
  one more public stop, and the proof that a passing view of the placement S has no flagged
  message. So the game in rounds may stop where a rule of the prefix stops.

## What the errors are for Hinoki

The zero-knowledge theorems hold for every law `ν` of the verifier's coins. The hashed verifier
decodes its coins from oracle answers, so the law of its coins is `blockLaws`, and the error is
zero by definition. If `ν` is asked to be uniform instead, a code is exact when `d c` has
fibres of one size. That is so for binary field elements and bytes, which are truncations of
the answer (`F128::from_bytes` is a bijection of 16 bytes). A Pallas or `Fq2` challenge of rows
1 to 17 is a reduction of bytes modulo the field size and costs the bias that `Sampling.lean`
bounds, once for each such field element.

## What is not covered

* That a `ProverModel` is the Rust prover, and that `d` is the decoding of the Rust.
* The flag `halted` is a function of the public log by construction of `Kind.real`. It is
  computed by the prover here. It is not shown to be a function of the transcript in rounds,
  which would need a parser of the chunks into records.
-/

namespace PQZcash.Hinoki.ZK.Schedule

open PQZcash.Oracle
open scoped ENNReal

variable {Φ Γ : Type}

/-! ## Values and chunks -/

/-- A value that the prover of a schedule sends: an element of one of the fields, a word of
bits of a given width, or an element of the binary field of trace packing. -/
inductive Val (𝔖 : Sorts Φ Γ) : Type where
  /-- An element of the field `φ`. -/
  | el (φ : Φ) (v : 𝔖.El φ)
  /-- A word of `w` bits. -/
  | word (w : ℕ) (v : BitVec w)
  /-- An element of the binary field. -/
  | bin (v : 𝔖.B)

/-- What the prover sends between two challenges: the values, and whether a rule of the
verifier has stopped the run before them. -/
structure Chunk (𝔖 : Sorts Φ Γ) : Type where
  /-- The values, in the order in which they are sent. -/
  vals : List (Val 𝔖)
  /-- A rule of a completed step has stopped the run. -/
  halted : Bool

instance (𝔖 : Sorts Φ Γ) : Inhabited (Chunk 𝔖) := ⟨⟨[], false⟩⟩

/-- Put values before a chunk. -/
def Chunk.cons {𝔖 : Sorts Φ Γ} (vs : List (Val 𝔖)) (c : Chunk 𝔖) : Chunk 𝔖 :=
  ⟨vs ++ c.vals, c.halted⟩

/-! ## One step -/

namespace Kind

variable {𝔖 : Sorts Φ Γ} (cnt : Γ → ℕ)

/-- The number of rounds of a step: the challenges from which its coins are decoded. -/
def rounds : Kind Φ Γ → ℕ
  | coins c => cnt c
  | free _ _ => 0
  | mask _ _ c => cnt c
  | xor _ _ c => cnt c
  | triple _ c => cnt c
  | trace _ c₁ c₂ => cnt c₁ + cnt c₂

/-- The round of a step before which its middle message is sent: the number of challenges of
the first coin of trace packing. -/
def midAt : Kind Φ Γ → ℕ
  | trace _ c₁ _ => cnt c₁
  | _ => 0

/-- The values that the honest prover sends before the coins of a step: the clear values `v`
under the draws `u`. -/
def pre : (k : Kind Φ Γ) → k.Clear 𝔖 → k.Pad 𝔖 → List (Val 𝔖)
  | coins _, _, _ => []
  | free _ _, _, _ => []
  | mask φ _ _, v, u => (List.ofFn (v + u)).map (Val.el φ)
  | xor _ w _, v, u => List.ofFn fun i => Val.word (w i) (Xor.maskAll (Xor.encode w v) u i)
  | triple φ _, v, u => [Val.el φ (v.1 + u.1.1), Val.el φ (v.2 + u.1.2)]
  | trace _ _ _, v, u => (List.ofFn (Trace.announce v u.1)).map Val.bin

/-- The value that the honest prover sends between the two coins of trace packing: the blinded
combination for the batch weights that the first rule gives. It reads the first coin only. -/
def mid {Q Why : Type} : (k : Kind Φ Γ) → k.Rule 𝔖 Q Why → Q → k.Clear 𝔖 → k.Pad 𝔖 →
    k.VCoin 𝔖 → List (Val 𝔖)
  | coins _, _, _, _, _, _ => []
  | free _ _, _, _, _, _, _ => []
  | mask _ _ _, _, _, _, _, _ => []
  | xor _ _ _, _, _, _, _, _ => []
  | triple _ _, _, _, _, _, _ => []
  | trace _ _ _, rule, q, v, u, c =>
      match rule.1 q (Trace.announce v u.1) c.1 with
      | .done δ => [Val.bin (Trace.respond u δ)]
      | .abort _ => []

/-- The values that the honest prover sends after the coins of a step: the two differences of
a sacrificed product. -/
def post {Q Why : Type} : (k : Kind Φ Γ) → k.Rule 𝔖 Q Why → Q → k.Clear 𝔖 → k.Pad 𝔖 →
    k.VCoin 𝔖 → List (Val 𝔖)
  | coins _, _, _, _, _, _ => []
  | free _ _, _, _, _, _, _ => []
  | mask _ _ _, _, _, _, _, _ => []
  | xor _ _ _, _, _, _, _, _ => []
  | triple φ _, rule, q, v, u, c =>
      [Val.el φ (Triple.respond (rule q (v.1 + u.1.1, v.2 + u.1.2) c) u).1,
        Val.el φ (Triple.respond (rule q (v.1 + u.1.1, v.2 + u.1.2) c) u).2]
  | trace _ _ _, _, _, _, _, _ => []

/-- The values of a step that are sent just before its round `i`, or after its last round if
`i` is the number of its rounds. -/
def part {Q Why : Type} (k : Kind Φ Γ) (rule : k.Rule 𝔖 Q Why) (q : Q) (v : k.Clear 𝔖)
    (u : k.Pad 𝔖) (c : k.VCoin 𝔖) (i : ℕ) : List (Val 𝔖) :=
  (if i = 0 then k.pre v u else []) ++ (if i = k.midAt cnt then k.mid rule q v u c else []) ++
    (if i = k.rounds cnt then k.post rule q v u c else [])

/-- The coins of a completed step, from its record. -/
def recCoin : (k : Kind Φ Γ) → k.Record 𝔖 → k.VCoin 𝔖
  | coins _, e => e
  | free _ _, _ => ()
  | mask _ _ _, e => e.2
  | xor _ _ _, e => e.2
  | triple _ _, e => e.2.2.2
  | trace _ _ _, e => e.2

/-- The values sent before the coins of a completed step, from its record. -/
def recPre : (k : Kind Φ Γ) → k.Record 𝔖 → List (Val 𝔖)
  | coins _, _ => []
  | free _ _, _ => []
  | mask φ _ _, e => (List.ofFn e.1).map (Val.el φ)
  | xor _ w _, e => List.ofFn fun i => Val.word (w i) (e.1 i)
  | triple φ _, e => [Val.el φ e.1.1, Val.el φ e.1.2]
  | trace _ _ _, e => (List.ofFn e.1.values).map Val.bin

/-- The blinded combination of completed trace packing, from its record. -/
def recMid : (k : Kind Φ Γ) → k.Record 𝔖 → List (Val 𝔖)
  | coins _, _ => []
  | free _ _, _ => []
  | mask _ _ _, _ => []
  | xor _ _ _, _ => []
  | triple _ _, _ => []
  | trace _ _ _, e => [Val.bin e.1.blinded]

/-- The differences of a completed product, from its record. -/
def recPost : (k : Kind Φ Γ) → k.Record 𝔖 → List (Val 𝔖)
  | coins _, _ => []
  | free _ _, _ => []
  | mask _ _ _, _ => []
  | xor _ _ _, _ => []
  | triple φ _, e => [Val.el φ e.2.2.1.1, Val.el φ e.2.2.1.2]
  | trace _ _ _, _ => []

/-- The values of a completed step that were sent just before its round `i`, from its
record. -/
def recPart (k : Kind Φ Γ) (e : k.Record 𝔖) (i : ℕ) : List (Val 𝔖) :=
  (if i = 0 then k.recPre e else []) ++ (if i = k.midAt cnt then k.recMid e else []) ++
    (if i = k.rounds cnt then k.recPost e else [])

variable {cnt}

/-- The record of a completed step holds its coins. -/
theorem Sent.recCoin {Q Why : Type} {k : Kind Φ Γ} {rule : k.Rule 𝔖 Q Why} {q : Q}
    {v : k.Clear 𝔖} {c : k.Pad 𝔖 × k.VCoin 𝔖} {e : k.Record 𝔖} (h : k.Sent rule q v c e) :
    k.recCoin e = c.2 := by
  cases k with
  | coins _ => exact h.2 ▸ rfl
  | free _ _ => rfl
  | mask _ _ _ => exact h.2 ▸ rfl
  | xor _ _ _ => exact h.2 ▸ rfl
  | triple _ _ => exact h.2 ▸ rfl
  | trace _ _ _ =>
    obtain ⟨δ, η, -, -, rfl⟩ := h
    rfl

/-- The record of a completed step holds every value that the honest prover sent in it. -/
theorem Sent.part {Q Why : Type} {k : Kind Φ Γ} {rule : k.Rule 𝔖 Q Why} {q : Q}
    {v : k.Clear 𝔖} {c : k.Pad 𝔖 × k.VCoin 𝔖} {e : k.Record 𝔖} (h : k.Sent rule q v c e)
    (i : ℕ) : k.part cnt rule q v c.1 c.2 i = k.recPart cnt e i := by
  cases k with
  | coins _ => rfl
  | free _ _ => rfl
  | mask _ _ _ => exact h.2 ▸ rfl
  | xor _ _ _ => exact h.2 ▸ rfl
  | triple _ _ => exact h.2 ▸ rfl
  | trace _ _ _ =>
    obtain ⟨δ, η, hw, -, rfl⟩ := h
    simp only [Kind.part, Kind.recPart, Kind.mid, Kind.recMid, hw]
    rfl

end Kind

/-! ## Decoding the verifier's tape -/

section Decode

variable {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ} {C : Type} [Inhabited C]
  (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)

/-- The coins of a step, decoded from the challenges of its rounds. Missing challenges read as
`default`. -/
def decCoin : (k : Kind Φ Γ) → List C → k.VCoin 𝔖
  | .coins c, cs => d c fun j => cs.getD j default
  | .free _ _, _ => ()
  | .mask _ _ c, cs => d c fun j => cs.getD j default
  | .xor _ _ c, cs => d c fun j => cs.getD j default
  | .triple _ c, cs => d c fun j => cs.getD j default
  | .trace _ c₁ c₂, cs =>
      (d c₁ fun j => cs.getD j default, d c₂ fun j => cs.getD (cnt c₁ + j) default)

variable (kind) in
/-- The number of rounds of a schedule. -/
def nRounds (sch : List L) : ℕ := (sch.map fun l => (kind l).rounds cnt).sum

/-- The verifier's tape of a schedule, decoded from a list of challenges: each step reads the
challenges of its rounds. -/
def decTape : (sch : List L) → List C → VerifierTape 𝔖 kind sch
  | [], _ => ()
  | l :: r, cs => (decCoin cnt d (kind l) cs, decTape r (cs.drop ((kind l).rounds cnt)))

variable {cnt d}

/-- The coins of a step read the challenges of its rounds only. -/
theorem decCoin_congr (k : Kind Φ Γ) {cs cs' : List C}
    (h : ∀ j < k.rounds cnt, cs.getD j default = cs'.getD j default) :
    decCoin cnt d k cs = decCoin cnt d k cs' := by
  cases k with
  | free _ _ => rfl
  | coins c => exact congrArg (d c) (funext fun j => h j j.isLt)
  | mask _ _ c => exact congrArg (d c) (funext fun j => h j j.isLt)
  | xor _ _ c => exact congrArg (d c) (funext fun j => h j j.isLt)
  | triple _ c => exact congrArg (d c) (funext fun j => h j j.isLt)
  | trace _ c₁ c₂ =>
    refine Prod.ext (congrArg (d c₁) (funext fun j => h j ?_))
      (congrArg (d c₂) (funext fun j => h _ ?_))
    · exact lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left j.isLt _

/-- The first coin of trace packing reads the challenges before the middle message only. -/
theorem decCoin_trace_fst {n : ℕ} {c₁ c₂ : Γ} {cs cs' : List C}
    (h : ∀ j < cnt c₁, cs.getD j default = cs'.getD j default) :
    (decCoin cnt d (.trace n c₁ c₂) cs).1 = (decCoin cnt d (.trace n c₁ c₂) cs').1 :=
  congrArg (d c₁) (funext fun j => h j j.isLt)

end Decode

/-! ## The messages of a run, in rounds -/

section Run

variable {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data]
  {C : Type} [Inhabited C]

/-- A stop by a rule of the verifier, and not by a prover that is stuck. -/
def Stop.isHalt : Stop 𝔖 kind Why → Bool
  | .halt _ _ => true
  | .stuck _ => false

variable (M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data)
  (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (cnt : Γ → ℕ)
  (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)

/-- What the honest prover of a schedule sends just before challenge `i`, after the challenges
`cs`, from the public state `q` and the private state `t` on the tape `s`. The coins of a step
are decoded from the challenges of its rounds. A step whose rounds are not all in `cs` reads
`default` for the missing challenges, and `chunk_take` shows that the chunk does not depend on
them. After a stop by a rule the chunk is empty and flagged. A prover that is stuck sends
nothing. -/
def chunk : (sch : List L) → Pub 𝔖 kind Stmt Hd Pins → Sec 𝔖 kind Wit →
    ProverTape 𝔖 kind sch → List C → ℕ → Chunk 𝔖
  | [], _, _, _, _, _ => default
  | l :: r, q, t, s, cs, i =>
    match M.clear l q t with
    | none => default
    | some v =>
      if (kind l).Admissible 𝔖 v then
        if i < (kind l).rounds cnt then
          ⟨(kind l).part cnt (R.rule l) q v s.1 (decCoin cnt d (kind l) cs) i, false⟩
        else
          match step M R l q t (s.1, decCoin cnt d (kind l) cs) with
          | .done y =>
            (chunk r y.1 y.2 s.2 (cs.drop ((kind l).rounds cnt)) (i - (kind l).rounds cnt)).cons
              ((kind l).part cnt (R.rule l) q v s.1 (decCoin cnt d (kind l) cs) i)
          | .abort e => ⟨[], e.2.isHalt⟩
      else default

variable (kind) in
/-- The chunk before challenge `i` of a completed run, from the events of its log. -/
def evChunk : List (Ev 𝔖 kind) → ℕ → Chunk 𝔖
  | [], _ => default
  | ev :: es, i =>
    if i < (kind ev.1).rounds cnt then ⟨(kind ev.1).recPart cnt ev.2 i, false⟩
    else (evChunk es (i - (kind ev.1).rounds cnt)).cons ((kind ev.1).recPart cnt ev.2 i)

/-- A chunk read from a log is not flagged. -/
theorem evChunk_halted : ∀ (evs : List (Ev 𝔖 kind)) (i : ℕ),
    (evChunk kind cnt evs i).halted = false
  | [], _ => rfl
  | ev :: es, i => by
    rw [evChunk]
    split_ifs
    · rfl
    · exact evChunk_halted es _

variable {M R cnt d}

/-- The values of a step before its round `i` do not read challenge `i` or a later one. -/
theorem part_decCoin_take (k : Kind Φ Γ) (rule : k.Rule 𝔖 (Pub 𝔖 kind Stmt Hd Pins) Why)
    (q : Pub 𝔖 kind Stmt Hd Pins) (v : k.Clear 𝔖) (u : k.Pad 𝔖) (cs : List C) {i : ℕ}
    (hi : i < k.rounds cnt) :
    k.part cnt rule q v u (decCoin cnt d k (cs.take i)) i =
      k.part cnt rule q v u (decCoin cnt d k cs) i := by
  have hne : ¬i = k.rounds cnt := hi.ne
  cases k with
  | coins _ => rfl
  | free _ _ => rfl
  | mask _ _ _ => simp only [Kind.part, Kind.mid, Kind.post]
  | xor _ _ _ => simp only [Kind.part, Kind.mid, Kind.post]
  | triple _ _ => simp only [Kind.part, hne, Kind.mid, ↓reduceIte]
  | trace n c₁ c₂ =>
    simp only [Kind.part, Kind.post, Kind.midAt]
    by_cases hm : i = cnt c₁
    · have h1 : (decCoin cnt d (.trace n c₁ c₂) (cs.take i)).1 =
          (decCoin cnt d (.trace n c₁ c₂) cs).1 :=
        decCoin_trace_fst fun j hj => getD_take_of_lt _ _ (hm ▸ hj)
      simp only [hm, ↓reduceIte, Kind.mid]
      rw [← hm, h1]
    · simp only [hm, ↓reduceIte]

/-- **A chunk does not read the challenge that follows it.** The chunk before challenge `i`
is the same after the first `i` challenges of a list as after the whole list. -/
theorem chunk_take : ∀ (sch : List L) (q : Pub 𝔖 kind Stmt Hd Pins) (t : Sec 𝔖 kind Wit)
    (s : ProverTape 𝔖 kind sch) (cs : List C) (i : ℕ),
    chunk M R cnt d sch q t s (cs.take i) i = chunk M R cnt d sch q t s cs i
  | [], _, _, _, _, _ => rfl
  | l :: r, q, t, s, cs, i => by
    rw [chunk, chunk]
    cases M.clear l q t with
    | none => rfl
    | some v =>
      dsimp only
      by_cases ha : (kind l).Admissible 𝔖 v
      · simp only [ha, ↓reduceIte]
        by_cases hi : i < (kind l).rounds cnt
        · simp only [hi, ↓reduceIte]
          rw [part_decCoin_take (kind l) (R.rule l) q v s.1 cs hi]
        · simp only [hi, ↓reduceIte]
          have hc : decCoin cnt d (kind l) (cs.take i) = decCoin cnt d (kind l) cs :=
            decCoin_congr (kind l) fun j hj => getD_take_of_lt _ _ (by omega)
          rw [hc]
          cases step M R l q t (s.1, decCoin cnt d (kind l) cs) with
          | abort e => rfl
          | done y =>
            dsimp only
            rw [List.drop_take, chunk_take r y.1 y.2 s.2]
      · simp only [ha, ↓reduceIte]

/-- **On a completed run the chunks are public.** If the run on the tape decoded from `cs`
completes, every chunk of the prover is `evChunk` of the events that the run added to the
log. -/
theorem chunk_of_run_done : ∀ (sch : List L) {q q' : Pub 𝔖 kind Stmt Hd Pins}
    {t t' : Sec 𝔖 kind Wit} {s : ProverTape 𝔖 kind sch} (cs : List C),
    run M R sch q t (s, decTape cnt d sch cs) = .done (q', t') →
      ∃ evs, q'.events = q.events ++ evs ∧
        ∀ i, chunk M R cnt d sch q t s cs i = evChunk kind cnt evs i
  | [], q, q', t, t', s, cs, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.done.inj h)
    exact ⟨[], (List.append_nil _).symm, fun _ => rfl⟩
  | l :: r, q, q', t, t', s, cs, h => by
    have h' : (step M R l).compTapes (run M R r) q t (s, decTape cnt d (l :: r) cs) =
        .done (q', t') := h
    obtain ⟨q₁, t₁, h₁, h₂⟩ := CoinStage.compTapes_done h'
    obtain ⟨v, e, hv, ha, he, rfl, rfl⟩ := step_done h₁
    obtain ⟨evs, hq, hch⟩ := chunk_of_run_done r (cs.drop ((kind l).rounds cnt)) h₂
    refine ⟨⟨l, e⟩ :: evs, ?_, fun i => ?_⟩
    · rw [hq]
      simp [Log.push]
    · have h₁' : step M R l q t (s.1, decCoin cnt d (kind l) cs) =
          .done (q.push [⟨l, e⟩], t.push ⟨l, s.1⟩) := h₁
      rw [chunk, evChunk]
      simp only [hv, ha, ↓reduceIte, h₁']
      have hp := he.part (cnt := cnt) i
      change (kind l).part cnt (R.rule l) q v s.1 (decCoin cnt d (kind l) cs) i = _ at hp
      split_ifs with hi
      · rw [hp]
      · rw [hp, hch]

variable [DecidableEq L] (dflt : (l : L) → (kind l).VCoin 𝔖)

/-- The verifier's tape of a completed run, from the events of its log: event `j` gives the
coins of step `j`. An event that is missing or has another label gives `dflt`. -/
def recTape : (sch : List L) → List (Ev 𝔖 kind) → VerifierTape 𝔖 kind sch
  | [], _ => ()
  | l :: r, [] => (dflt l, recTape r [])
  | l :: r, ev :: es =>
    (if h : ev.1 = l then (kind l).recCoin (h ▸ ev.2) else dflt l, recTape r es)

/-- **The log of a completed run records the verifier's tape.** -/
theorem run_done_events : ∀ (sch : List L) {q q' : Pub 𝔖 kind Stmt Hd Pins}
    {t t' : Sec 𝔖 kind Wit} {s : ProverTape 𝔖 kind sch} {v : VerifierTape 𝔖 kind sch},
    run M R sch q t (s, v) = .done (q', t') →
      ∃ evs, q'.events = q.events ++ evs ∧ recTape dflt sch evs = v
  | [], q, q', t, t', s, v, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.done.inj h)
    exact ⟨[], (List.append_nil _).symm, rfl⟩
  | l :: r, q, q', t, t', s, v, h => by
    have h' : (step M R l).compTapes (run M R r) q t (s, v) = .done (q', t') := h
    obtain ⟨q₁, t₁, h₁, h₂⟩ := CoinStage.compTapes_done h'
    obtain ⟨v₀, e, -, -, he, rfl, rfl⟩ := step_done h₁
    obtain ⟨evs, hq, hrec⟩ := run_done_events r h₂
    refine ⟨⟨l, e⟩ :: evs, ?_, ?_⟩
    · rw [hq]
      simp [Log.push]
    · rw [recTape]
      simp only [↓reduceDIte]
      exact Prod.ext he.recCoin hrec

end Run

/-! ## The law of the decoded tape -/

section Law

variable {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ} {HC : Type} {C : Type} [Inhabited C]
  [Fintype C] {cnt : Γ → ℕ} {d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c}

/-- The distance of the decoded coins of a step from their law, for the distances `ε` of the
codes. -/
def Kind.err (ε : Γ → ℝ≥0∞) : Kind Φ Γ → ℝ≥0∞
  | .coins c => ε c
  | .free _ _ => 0
  | .mask _ _ c => ε c
  | .xor _ _ c => ε c
  | .triple _ c => ε c
  | .trace _ c₁ c₂ => ε c₁ + ε c₂

variable (kind) in
/-- The distance of the decoded tape of a schedule from the tape of the game: the sum of the
distances of its coins. -/
def tapeErr (ε : Γ → ℝ≥0∞) (sch : List L) : ℝ≥0∞ := (sch.map fun l => (kind l).err ε).sum

/-- With exact codes the decoded tape is exact. -/
theorem tapeErr_zero (sch : List L) : tapeErr kind (fun _ => 0) sch = 0 := by
  induction sch with
  | nil => rfl
  | cons l r ih =>
    have hl : (kind l).err (fun _ => 0) = 0 := by
      cases kind l <;> simp [Kind.err]
    change (kind l).err (fun _ => 0) + tapeErr kind (fun _ => 0) r = 0
    rw [hl, ih, add_zero]

/-- The coins of a step decoded from uniform challenges are close to the coins of the step. -/
theorem decCoin_close (ν : (c : Γ) → PMF (𝔖.Coin c)) (ε : Γ → ℝ≥0∞)
    (hd : ∀ c, EventClose ((uniform (Fin (cnt c) → C)).map (d c)) (ν c) (ε c))
    (k : Kind Φ Γ) :
    EventClose ((uniform (Fin (k.rounds cnt) → C)).map fun f => decCoin cnt d k (List.ofFn f))
      (k.coinLaw ν) (k.err ε) := by
  have hone : ∀ c : Γ, (fun f : Fin (cnt c) → C => d c fun j => (List.ofFn f).getD j default) =
      d c := fun c => funext fun f => congrArg (d c) (funext fun j => getD_ofFn f default j.isLt)
  cases k with
  | coins c =>
    change EventClose ((uniform (Fin (cnt c) → C)).map fun f =>
      d c fun j => (List.ofFn f).getD j default) (ν c) (ε c)
    rw [hone]
    exact hd c
  | mask _ _ c =>
    change EventClose ((uniform (Fin (cnt c) → C)).map fun f =>
      d c fun j => (List.ofFn f).getD j default) (ν c) (ε c)
    rw [hone]
    exact hd c
  | xor _ _ c =>
    change EventClose ((uniform (Fin (cnt c) → C)).map fun f =>
      d c fun j => (List.ofFn f).getD j default) (ν c) (ε c)
    rw [hone]
    exact hd c
  | triple _ c =>
    change EventClose ((uniform (Fin (cnt c) → C)).map fun f =>
      d c fun j => (List.ofFn f).getD j default) (ν c) (ε c)
    rw [hone]
    exact hd c
  | free _ _ =>
    change EventClose ((uniform (Fin 0 → C)).map fun _ => ()) (PMF.pure ()) 0
    rw [PMF.map_const]
    exact EventClose.refl _
  | trace n c₁ c₂ =>
    change EventClose ((uniform (Fin (cnt c₁ + cnt c₂) → C)).map fun f =>
      (d c₁ fun j => (List.ofFn f).getD j default,
        d c₂ fun j => (List.ofFn f).getD (cnt c₁ + j) default))
      (prodLaw (ν c₁) (ν c₂)) (ε c₁ + ε c₂)
    have hmap : ((uniform (Fin (cnt c₁ + cnt c₂) → C)).map fun f =>
        (d c₁ fun j => (List.ofFn f).getD j default,
          d c₂ fun j => (List.ofFn f).getD (cnt c₁ + j) default)) =
        prodLaw ((uniform (Fin (cnt c₁) → C)).map (d c₁))
          ((uniform (Fin (cnt c₂) → C)).map (d c₂)) := by
      rw [← uniform_fin_append, ← prodLaw_map_prodMap, prodLaw_map]
      refine congrArg _ (funext fun b₁ => congrArg (PMF.map · _) (funext fun b₂ => ?_))
      refine Prod.ext (congrArg (d c₁) (funext fun j => ?_)) (congrArg (d c₂) (funext fun j => ?_))
      · rw [getD_ofFn _ default (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))]
        exact Fin.append_left b₁ b₂ j
      · rw [getD_ofFn _ default (Nat.add_lt_add_left j.isLt _)]
        exact Fin.append_right b₁ b₂ j
    rw [hmap]
    exact Retry.eventClose_prodLaw (hd c₁) (hd c₂)

/-- **The decoded tape is close to the tape of the game.** Let one coin of code `c` decoded
from `cnt c` uniform challenges be within `ε c` of `ν.coin c` (`hd`). Then the verifier's tape
decoded from `nRounds` uniform challenges is within `tapeErr ε kind sch` of the tape of the
game, on every event. -/
theorem decTape_close (ν : Laws 𝔖 HC) (ε : Γ → ℝ≥0∞)
    (hd : ∀ c, EventClose ((uniform (Fin (cnt c) → C)).map (d c)) (ν.coin c) (ε c)) :
    ∀ sch : List L,
      EventClose ((uniform (Fin (nRounds kind cnt sch) → C)).map fun f =>
        decTape (kind := kind) cnt d sch (List.ofFn f)) (verifierLaw ν sch) (tapeErr kind ε sch)
  | [] => by
    change EventClose ((uniform (Fin 0 → C)).map fun _ => ()) (PMF.pure ()) 0
    rw [PMF.map_const]
    exact EventClose.refl _
  | l :: r => by
    change EventClose ((uniform (Fin ((kind l).rounds cnt + nRounds kind cnt r) → C)).map fun f =>
        (decCoin cnt d (kind l) (List.ofFn f),
          decTape (kind := kind) cnt d r ((List.ofFn f).drop ((kind l).rounds cnt))))
      (prodLaw ((kind l).coinLaw ν.coin) (verifierLaw ν r))
      ((kind l).err ε + tapeErr kind ε r)
    have hmap : ((uniform (Fin ((kind l).rounds cnt + nRounds kind cnt r) → C)).map fun f =>
        (decCoin cnt d (kind l) (List.ofFn f),
          decTape (kind := kind) cnt d r ((List.ofFn f).drop ((kind l).rounds cnt)))) =
        prodLaw ((uniform (Fin ((kind l).rounds cnt) → C)).map fun f =>
            decCoin cnt d (kind l) (List.ofFn f))
          ((uniform (Fin (nRounds kind cnt r) → C)).map fun f =>
            decTape (kind := kind) cnt d r (List.ofFn f)) := by
      rw [← uniform_fin_append, ← prodLaw_map_prodMap, prodLaw_map]
      refine congrArg _ (funext fun b₁ => congrArg (PMF.map · _) (funext fun b₂ => ?_))
      rw [List.ofFn_fin_append]
      refine Prod.ext (decCoin_congr (kind l) fun j hj => ?_) ?_
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_ofFn]; exact hj)]
      · exact congrArg (decTape (kind := kind) cnt d r)
          (List.drop_left' (List.length_ofFn (f := b₁)))
    rw [hmap]
    exact Retry.eventClose_prodLaw (decCoin_close ν.coin ε hd (kind l)) (decTape_close ν ε hd r)

end Law

/-! ## The prefix in rounds -/

section Prefix

variable {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} [DecidableEq L] {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data]
  {C : Type} [Inhabited C] [Fintype C]

/-- **The prefix of a schedule in rounds.** For every prover model, replay and list of steps,
the game of the schedule is a prefix in rounds, in the order of the steps: the verifier's
coins of a step are decoded from the challenges of its rounds by `d`, and the message before
a challenge is `chunk`, the values that the steps send before it.

* `decH`, `hH`, `recH`, `hrecH`: the header coins are decoded from `nh` challenges, and the
  header of the replay determines them.
* `hd`: a coin of code `c` decoded from uniform challenges is within `ε c` of `ν.coin c`.
* `dflt`: a default for the coins of each step. It is not read on the log of a completed run.

The fields `recV_real` and `msg_shown` are proved: `run_done_events`, `chunk_take` and
`chunk_of_run_done`. -/
noncomputable def prefixRounds (M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data)
    (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (ν : Laws 𝔖 HC) (sch : List L)
    (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)
    (dflt : (l : L) → (kind l).VCoin 𝔖) {nh : ℕ} (decH : (Fin nh → C) → HC) {εh : ℝ≥0∞}
    (hH : EventClose ((uniform (Fin nh → C)).map decH) ν.header εh) (recH : Stmt → Hd → HC)
    (hrecH : ∀ x hc, recH x (R.header x hc) = hc) (ε : Γ → ℝ≥0∞)
    (hd : ∀ c, EventClose ((uniform (Fin (cnt c) → C)).map (d c)) (ν.coin c) (ε c)) :
    Interactive.PrefixRounds (game M R sch) (tapes ν sch) nh (nRounds kind cnt sch) C
      (Chunk 𝔖) εh (tapeErr kind ε sch) where
  decH := decH
  decH_close := hH
  recH := recH
  recH_header := hrecH
  decV f := decTape cnt d sch (List.ofFn f)
  decV_close := decTape_close ν ε hd sch
  recV _ _ _ pub := recTape dflt sch pub.events
  recV_real x w hd h s v pub hreal := by
    change (run M R sch (start 𝔖 kind x hd h) (init 𝔖 kind w) (s, v)).map Prod.fst = .done pub
      at hreal
    cases hr : run M R sch (start 𝔖 kind x hd h) (init 𝔖 kind w) (s, v) with
    | abort e => rw [hr] at hreal; cases hreal
    | done y =>
      rw [hr] at hreal
      obtain rfl : y.1 = pub := Result.done.inj hreal
      obtain ⟨evs, hq, hrec⟩ := run_done_events dflt sch hr
      rw [hq]
      exact hrec
  msg x w hd h s cs :=
    chunk M R cnt d sch (start 𝔖 kind x hd h) (init 𝔖 kind w) s cs cs.length
  shown _ _ _ pub i := evChunk kind cnt pub.events i
  msg_shown x w hd h s cs pub hreal i hi := by
    change (run M R sch (start 𝔖 kind x hd h) (init 𝔖 kind w)
      (s, decTape cnt d sch (List.ofFn cs))).map Prod.fst = .done pub at hreal
    cases hr : run M R sch (start 𝔖 kind x hd h) (init 𝔖 kind w)
        (s, decTape cnt d sch (List.ofFn cs)) with
    | abort e => rw [hr] at hreal; cases hreal
    | done y =>
      rw [hr] at hreal
      obtain rfl : y.1 = pub := Result.done.inj hreal
      obtain ⟨evs, hq, hch⟩ := chunk_of_run_done sch (List.ofFn cs) hr
      have hlen : ((List.ofFn cs).take i).length = i := by
        rw [List.length_take, List.length_ofFn]
        exact min_eq_left hi
      rw [hlen, chunk_take, hch, hq]
      rfl

/-- The messages that `prefixRounds` shows of a completed prefix are not flagged. -/
theorem prefixRounds_shown_halted (M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data)
    (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (ν : Laws 𝔖 HC) (sch : List L)
    (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)
    (dflt : (l : L) → (kind l).VCoin 𝔖) {nh : ℕ} (decH : (Fin nh → C) → HC) {εh : ℝ≥0∞}
    (hH : EventClose ((uniform (Fin nh → C)).map decH) ν.header εh) (recH : Stmt → Hd → HC)
    (hrecH : ∀ x hc, recH x (R.header x hc) = hc) (ε : Γ → ℝ≥0∞)
    (hd : ∀ c, EventClose ((uniform (Fin (cnt c) → C)).map (d c)) (ν.coin c) (ε c))
    (x : Stmt) (hd' : Hd) (h : Pins) (pub : Pub 𝔖 kind Stmt Hd Pins) (i : ℕ) :
    ((prefixRounds M R ν sch cnt d dflt decH hH recH hrecH ε hd).shown x hd' h pub i).halted =
      false :=
  evChunk_halted cnt pub.events i

end Prefix

/-! ## The laws of the decoded challenges -/

section BlockLaws

variable {𝔖 : Sorts Φ Γ} {HC : Type} {C : Type} [Fintype C] [Nonempty C]

/-- The laws of the coins that a verifier decodes from uniform challenges: the header coins
from `nh` challenges by `decH`, and a coin of code `c` from `cnt c` challenges by `d c`. These
are the laws of the coins of the hashed verifier in the random-oracle model. -/
noncomputable def blockLaws (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)
    {nh : ℕ} (decH : (Fin nh → C) → HC) : Laws 𝔖 HC where
  header := (uniform (Fin nh → C)).map decH
  coin c := (uniform (Fin (cnt c) → C)).map (d c)

/-- For the laws of the decoded challenges the codes are exact. -/
theorem blockLaws_coin_close (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)
    {nh : ℕ} (decH : (Fin nh → C) → HC) (c : Γ) :
    EventClose ((uniform (Fin (cnt c) → C)).map (d c)) ((blockLaws cnt d decH).coin c) 0 :=
  EventClose.refl _

/-- For the laws of the decoded challenges the header coins are exact. -/
theorem blockLaws_header_close (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)
    {nh : ℕ} (decH : (Fin nh → C) → HC) :
    EventClose ((uniform (Fin nh → C)).map decH) (blockLaws cnt d decH).header 0 :=
  EventClose.refl _

end BlockLaws

end PQZcash.Hinoki.ZK.Schedule

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## A stop of the game in rounds on a flag of the prefix -/

namespace Interactive

universe uPub uRest

section WithHalt

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]
  {G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data}
  {O : OpeningLayout B Hd Pub Data Pads Words Pins Rest} {τ : Tapes HC TP TV CS}
  {Satisfies : Stmt → Wit → Prop} {good : Hd → Pins → Pub → Bool} {n : ℕ} {C M Z : Type*}
  [Fintype C] [Nonempty C] {ε : ℝ≥0∞}

/-- A layout with one more public stop `halt'`. Its prover, its decoding and its test are those
of `Λ`, and the run also stops when `halt'` holds of the transcript. `h` says that a view that
passes belongs to a run on which `halt'` did not hold before a round. -/
def DecodedLayout.withHalt (Λ : DecodedLayout G O τ Satisfies good n C M Z ε)
    (halt' : Stmt → List (M × C) → Bool)
    (h : ∀ x w ω cs, Λ.goodR x ((Λ.prover x w).view ω cs) = true →
      ∀ i < cs.length, halt' x ((Λ.prover x w).rounds ω [] (cs.take i)) = false) :
    DecodedLayout G O τ Satisfies good n C M Z ε where
  prover := Λ.prover
  dec := Λ.dec
  dec_close := Λ.dec_close
  goodR := Λ.goodR
  halt x tr := Λ.halt x tr || halt' x tr
  coinsOf := Λ.coinsOf
  lift := Λ.lift
  hgood x w ω cs hg i hi := by
    rw [Λ.hgood x w ω cs hg i hi, h x w ω cs hg i hi]
    rfl
  hrec := Λ.hrec
  hid := Λ.hid

end WithHalt

end Interactive

namespace CompactS

open Fold Peel Level Disclosures LayoutS Interactive

section FlagHalt

variable {B : Type} [Field B] [DecidableEq B] {G : Geometry} {Hd C : Type*}
  [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*} [Inhabited Mp]
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} (Pr : PrefixRounds Γ τ nh np C Mp εh εv)
  {D : DataLayout S ι} {piv : Fin G.pins → S.PadIdx} {u : ι}
  {F : Frame B G Hd (Fin G.groups → C)}
  {good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool}

/-- The stop of the game in rounds on a flag of the messages of the prefix: it holds once a
message of the transcript is flagged. It reads the transcript only. -/
def flagHalt {Pins : Type*} (flag : Mp → Bool) (tr : List (RoundMsg Pins Mp B × C)) : Bool :=
  tr.any fun e => flag e.1.pre

/-- **A passing view has no flagged message.** Let the messages that the prefix shows of a
completed run be unflagged (`hshown`), and `default` too. Then on a run of `roundsProver`
whose view passes, `flagHalt` holds of no prefix of the transcript, the whole transcript
included. -/
theorem placementS_flagHalt (flag : Mp → Bool) (hdef : flag default = false)
    (hshown : ∀ x hd h pub i, flag (Pr.shown x hd h pub i) = false) (hF : F.InRounds)
    (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) (cs : List C)
    (hg : ((roundsProver Γ Pr D piv u F good x w).view ω cs).2.isSome = true) (i : ℕ) :
    flagHalt flag ((roundsProver Γ Pr D piv u F good x w).rounds ω [] (cs.take i)) = false := by
  have hlen : cs.length = nh + np + G.groups := by
    by_contra hne
    simp [Rounds.Prover.view, roundsProver, hne] at hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hg
  have hv' : stagedAttempt Γ Pr D piv u F good x w ω cs = some v := by
    simpa only [Rounds.Prover.view, roundsProver, hlen, ↓reduceIte] using hv
  obtain ⟨pub, -, hreal, -, -⟩ := doneView_placementS_eq_some hv'
  refine List.any_eq_false.mpr fun e he => ?_
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hj' : j < (cs.take i).length := by
    rwa [Rounds.Prover.length_rounds] at hj
  have hget := (roundsProver Γ Pr D piv u F good x w).getElem?_rounds ω [] (cs.take i) j
  rw [List.getElem?_eq_getElem hj, hje, List.getElem?_eq_getElem hj', Option.map_some,
    Option.some.injEq, List.nil_append, List.take_take] at hget
  have hjn : j < nh + np + G.groups := by
    rw [List.length_take] at hj'
    omega
  have hmin : min j i = j := by
    rw [List.length_take] at hj'
    omega
  rw [hmin] at hget
  have hmsg := msg_take_eq_liftMsg Pr hF (good := good) (piv := piv) (u := u) ω.1 ω.2 cs hlen
    hreal hjn
  rw [hget, Bool.not_eq_true]
  change flag ((roundsProver Γ Pr D piv u F good x w).msg ω (cs.take j)).pre = false
  rw [show ω = (ω.1, ω.2) from rfl, hmsg]
  simp only [liftMsg]
  split_ifs
  · exact hshown _ _ _ _ _
  · exact hdef

end FlagHalt

end CompactS

end PQZcash.Hinoki.ZK
