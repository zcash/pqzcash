module

public import PQZcash.Hinoki.Complete.PallasBatch
public import PQZcash.Hinoki.Soundness.BitSumcheck
public import PQZcash.Hinoki.Soundness.Join.Bitz

@[expose] public section

/-!
# Completeness of the fourth stage: the fp64 bit sumcheck

The fourth stage of the verifier (`Key.bitSumcheck`) reads 25 bridge columns, each masked by
bits of the committed message, samples 25 mixes, and follows a sumcheck over the witness bits
whose coefficients are sent with pads added; it then computes its terminal from what was sent.

The honest prover (`honestBitSumcheck`) announces the true columns of the bridge, masked
(`honestColumns`), and runs the honest sumcheck of the product of the bits' weights and of the
message's bits (`bitSumcheckOf`), adding the round pads to its coefficients. It passes each
round's proof of work with a nonce that it finds, and samples the challenges as the verifier
does.

## What is proved

* `recomposes_honest` and `batched_honest`: the pads of the honest columns hide the true
  columns, which recompose the Pallas claim and give the claim that the rounds take.
* `honestBitRounds_complete` and `honestBitExchange_complete`: the verifier's exchange accepts
  the honest columns and rounds, and the rounds without their pads end with the honest
  sumcheck's claim.
* `terminal_holds_honest`: the terminal of honest rounds holds of the message.
* `bitSumcheck_complete`: **completeness of the fourth stage**. From the claim of the masked
  Pallas reduction (`Bitz.Join.PallasClaim`), the stage accepts what the honest prover sends and
  leaves `Bitz.Join.BitSumcheckClaim`, unless the prover is stopped (`BitStuck`).

## What is not proved here

That the honest prover is not stopped: that a nonce passes each proof of work for the oracles,
and that no challenge meets its limit of samples. Both are about the oracles; the limit's chance
is bounded by `Composition.Limits.challengeLimit_prob_le`.
-/

namespace PQZcash.Hinoki.Complete
open CompPoly CompPoly.DelimitedCodec CompElliptic.Fields.Pasta PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.BitSumcheck (dot)
open Finset PQZcash.Hinoki.Bitz

local notation "Fp" => PallasBaseField


/-- A bit of the integer of some bits is the bit, below their number, and clear above. -/
theorem testBit_ofBits (q : ℕ → Bool) (n i : ℕ) :
    (ofBits q n).testBit i = (decide (i < n) && q i) := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    rw [ofBits_succ]
    have hlt := ofBits_lt q n
    by_cases hq : q n
    · simp only [hq, ↓reduceIte]
      rw [Nat.add_comm]
      rcases Nat.lt_trichotomy i n with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, ih]
        simp [h, Nat.lt_succ_of_lt h]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt]
        simp [hq]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : 2 ^ n + ofBits q n < 2 ^ (n + 1))
          (Nat.pow_le_pow_right (by norm_num) h))]
        simp [show ¬i < n + 1 by omega]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih]
      by_cases h : i = n
      · subst h
        simp [hq]
      · simp only [show (i < n + 1) ↔ (i < n) by omega]

/-- The integer of the low `n` bits of an integer is it modulo `2 ^ n`. -/
theorem ofBits_testBit (v n : ℕ) : ofBits (fun i => v.testBit i) n = v % 2 ^ n := by
  induction n with
  | zero => simp [ofBits, Nat.mod_one]
  | succ n ih =>
    rw [ofBits_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases v.testBit n <;> simp

/-- The integer of `n` bits depends on those `n` bits only. -/
theorem ofBits_congr {q q' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, q i = q' i) :
    ofBits q n = ofBits q' n := by
  unfold ofBits
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- Hiding an integer of `n` bits with a pad and taking the pad off again gives it back. -/
theorem unmasked_unmasked (bit : ℕ → Bool) (start : ℕ) {n v : ℕ} (hv : v < 2 ^ n) :
    unmasked bit start n (unmasked bit start n v) = v := by
  unfold unmasked
  rw [ofBits_congr (q' := fun i => v.testBit i) fun i hi => by
    rw [testBit_ofBits]
    simp [hi], ofBits_testBit, Nat.mod_eq_of_lt hv]

/-- **The sum over the vertices is the mixed sum of the true columns**, for slots that are among
the bits that the sumcheck counts: each bit that is counted and set, times the weight that the
verifier computes at its vertex, adds up to the true columns of the bridge, each times its mix.
The computation is the one of `Bitz.Bridge.mixedHolds_of_vertices`, which states its other
direction. -/
theorem sum_vertices_eq_columnSum (r : Relation) (words : Array Fp) (bit : ℕ → Bool)
    (mixes : List Fq2) (n : ℕ) (counted : ℕ → Prop) [DecidablePred counted]
    (hslots : Bridge.SlotsCounted r n counted) (hmixes : mixes.length = 25) :
    ∑ p ∈ range (2 ^ n),
        dot mixes
            ((BitWeights.weightColumns r words (BitWeights.vertex n p)).toList.map (·.toField))
          * (if counted p ∧ bit p = true then 1 else 0)
      = dot mixes ((List.range 25).map fun k => ((Bridge.columnSum r words bit k : ℕ) : Fq2)) := by
  have hterm : ∀ p ∈ range (2 ^ n),
      dot mixes ((BitWeights.weightColumns r words (BitWeights.vertex n p)).toList.map (·.toField))
          * (if counted p ∧ bit p = true then 1 else 0)
        = ∑ k ∈ range 25, mixes.getD k 0
          * ((if (decide (counted p) && bit p) = true then 1 else 0)
            * Bridge.columnAt (fun q => if q = p then 1 else 0) r words k) := fun p hp => by
    have hweights : Bridge.tableWeight (BitWeights.vertex n p) = fun q => if q = p then 1 else 0 :=
      funext fun q => Bridge.tableWeight_vertex (Finset.mem_range.mp hp) q
    have hbit : (if counted p ∧ bit p = true then (1 : Fq2) else 0)
        = if (decide (counted p) && bit p) = true then 1 else 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [Bridge.dot_eq_sum, hmixes, Finset.sum_mul, hbit]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Bridge.getD_toList_map_toField, Bridge.toField_weightColumns _ _ _ (Finset.mem_range.mp hk),
      hweights]
    ring
  refine ((Finset.sum_congr rfl hterm).trans ?_).trans (Bridge.dot_eq_sum _ _).symm
  rw [hmixes, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum, Bridge.sum_columnAt_single, Bridge.getD_map_range,
    ite_eq_left (Finset.mem_range.mp hk)]
  refine congrArg (fun c : ℕ => mixes.getD k 0 * (c : Fq2))
    (Bridge.columnSum_congr (fun i hi t ht => ?_) k)
  obtain ⟨hgrid, hcounted⟩ := hslots i hi t ht
  simp only [Finset.mem_range, hgrid, hcounted, decide_true, Bool.true_and]

/-- **The column that the honest prover announces**: the true column of the bridge
(`Bitz.Bridge.columnSum`), with its bits flipped by the column's pad in the committed message. -/
def honestColumn (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool)
    (k : ℕ) : ℕ :=
  unmasked bit (layout.columnStart + 64 * k) layout.columnBits (Bridge.columnSum r words bit k)

/-- The 25 columns that the honest prover announces, as integers of 8 bytes. -/
def honestColumns (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool) :
    Vector UInt64 25 :=
  Vector.ofFn fun k : Fin 25 => UInt64.ofNat (honestColumn r words layout bit k)

/-- An announced column has the bits of a column. -/
theorem honestColumn_lt (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (k : ℕ) : honestColumn r words layout bit k < 2 ^ layout.columnBits :=
  ofBits_lt _ _

/-- The announced columns are the honest columns, for columns of 63 bits at most. -/
theorem toNat_honestColumns (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (hle : layout.columnBits ≤ 63) :
    (honestColumns r words layout bit).toList.map (·.toNat)
      = (List.range 25).map (honestColumn r words layout bit) := by
  refine List.ext_getElem (by simp [honestColumns]) fun k h1 h2 => ?_
  have hk : k < 25 := by simpa using h2
  have hlt : honestColumn r words layout bit k < 2 ^ 64 :=
    lt_of_lt_of_le (honestColumn_lt r words layout bit k)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp [honestColumns, UInt64.toNat_ofNat_of_lt' hlt]

/-- **The pads of the honest columns hide the true columns.** -/
theorem hiddenColumn_honest (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (hle : layout.columnBits ≤ 63) (hbits : layout.columnBits = r.columnBits)
    {k : ℕ} (hk : k < 25) :
    Bridge.hiddenColumn layout bit ((honestColumns r words layout bit).toList.map (·.toNat)) k
      = Bridge.columnSum r words bit k := by
  rw [Bridge.hiddenColumn, toNat_honestColumns r words layout bit hle,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, honestColumn]
  exact unmasked_unmasked bit _ (by rw [hbits]; exact Bridge.columnSum_lt r words bit k)

/-- **The honest columns recompose the Pallas claim**, when the claim of the masked Pallas
reduction holds of the message: the true columns recombine to the weighted sum of the slots'
values (`Bitz.Bridge.sum_columnSum`). -/
theorem recomposes_honest {r : Relation} {words : Array Fp} {layout : BitzLayout}
    {bit : ℕ → Bool} {claim : Pallas.Claim} (hsplit : ∀ slot ∈ r.slots, slot.width ≤ 260)
    (hle : layout.columnBits ≤ 63) (hbits : layout.columnBits = r.columnBits)
    (hholds : Bridge.PallasHolds r layout bit words claim) :
    Bridge.Recomposes layout bit claim
      ((honestColumns r words layout bit).toList.map (·.toNat)) := by
  have hsum := congrArg (Nat.cast : ℕ → Fp) (Bridge.sum_columnSum r words bit hsplit)
  rw [Nat.cast_sum, Nat.cast_sum] at hsum
  unfold Bridge.Recomposes
  unfold Bridge.PallasHolds at hholds
  rw [← hholds]
  calc ∑ k ∈ range 25, (2 ^ 20 : Fp) ^ k * (Bridge.hiddenColumn layout bit
          ((honestColumns r words layout bit).toList.map (·.toNat)) k : Fp)
      = ∑ k ∈ range 25, (((2 ^ 20) ^ k * Bridge.columnSum r words bit k : ℕ) : Fp) :=
        Finset.sum_congr rfl fun k hk => by
          rw [hiddenColumn_honest r words layout bit hle hbits (Finset.mem_range.mp hk)]
          push_cast
          ring
    _ = _ := hsum
    _ = ∑ i ∈ range r.slots.size, words.getD i 0 * ((Bridge.slotValue bit (Bridge.slotAt r i) : ℕ) : Fp) :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, ZMod.natCast_zmod_val]

/-- **The claim that the rounds take holds of the honest columns**, for 25 mixes and slots that
are among the bits that the sumcheck counts (`BitSumcheck.Batched`). -/
theorem batched_honest (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool)
    (mixes : List Fq2)
    (hslots : Bridge.SlotsCounted r layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (hmixes : mixes.length = 25) (hle : layout.columnBits ≤ 63)
    (hbits : layout.columnBits = r.columnBits) :
    BitSumcheck.Batched r words layout bit (honestColumns r words layout bit).toList mixes := by
  unfold BitSumcheck.Batched
  rw [Join.clearColumns_eq, Vector.length_toList]
  rw [List.map_congr_left (g := fun k => ((Bridge.columnSum r words bit k : ℕ) : Fq2))
    fun k hk => by rw [hiddenColumn_honest r words layout bit hle hbits (List.mem_range.mp hk)]]
  rw [← sum_vertices_eq_columnSum r words bit mixes layout.grid.logBits _ hslots hmixes,
    Fin.sum_univ_eq_sum_range (fun p => BitSumcheck.bitWeight r words mixes layout.grid.logBits p
      * BitSumcheck.dataBit layout bit p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [BitSumcheck.bitWeight_eq_dot]
  simp only [BitSumcheck.dataBit, and_assoc]

/-- The proof of work of a round of the bit sumcheck passes after the transcript `t` on the
nonce. -/
def BitPasses (O : blake3.Tables) (t : Transcript) (nonce : UInt64) : Prop :=
  10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
    ((t.sample 32).runTables O).1 nonce))

open Classical in
/-- **The prover passes a round's proof of work**: it finds a nonce that passes after the
transcript, and absorbs it as the verifier does (`BitSumcheck.checkWork`). It stops if no nonce
passes. -/
noncomputable def honestBitWork (O : blake3.Tables) : BitSumcheck.Step UInt64 :=
  get >>= fun t =>
    if h : ∃ nonce : UInt64, BitPasses O t nonce then
      set (((t.sample 32).runTables O).2.absorb (encodeU64 (Classical.choose h).toNat)) >>=
        fun _ => Pure.pure (Classical.choose h)
    else Step.refuse

/-- **The honest prover of the rounds of the bit sumcheck**, for the coefficients `constant`
and `quadratic` of the challenges so far `pre`: each round absorbs its two coefficients, passes
its proof of work, and samples its challenge as the verifier does. The result is the rounds and
the challenges. -/
noncomputable def honestBitRounds (O : blake3.Tables) (attempts : ℕ)
    (constant quadratic : List Fq2 → Fq2) : List Fq2 → ℕ →
      BitSumcheck.Step (List BitRound × List Fq2)
  | _, 0 => Pure.pure ([], [])
  | pre, n + 1 =>
    BitSumcheck.absorbAll [encode (constant pre), encode (quadratic pre)] >>= fun _ =>
      honestBitWork O >>= fun nonce =>
        BitSumcheck.challenge attempts >>= fun x =>
          honestBitRounds O attempts constant quadratic (pre ++ [x]) n >>= fun ⟨rounds, point⟩ =>
            Pure.pure ({ constant := constant pre, quadratic := quadratic pre, nonce := nonce }
              :: rounds, x :: point)

/-- What the prover's proof of work leaves, when a nonce passes. -/
theorem result_honestBitWork (O : blake3.Tables) (t : Transcript)
    (h : ∃ nonce : UInt64, BitPasses O t nonce) :
    (honestBitWork O).result O t = .ok (Classical.choose h,
      ((t.sample 32).runTables O).2.absorb (encodeU64 (Classical.choose h).toNat)) := by
  unfold honestBitWork
  rw [Step.result_bind, Step.result_get]
  simp only [h, ↓reduceDIte]
  rw [Step.result_bind, Pallas.result_set]
  rfl

/-- The prover's proof of work stops, at the transcript as it is, if no nonce passes. -/
theorem result_honestBitWork_of_not (O : blake3.Tables) (t : Transcript)
    (h : ¬∃ nonce : UInt64, BitPasses O t nonce) :
    (honestBitWork O).result O t = .error t := by
  unfold honestBitWork
  rw [Step.result_bind, Step.result_get]
  simp only [h, ↓reduceDIte]
  rw [Step.result_refuse]

/-- The verifier's proof of work accepts a nonce that passes. -/
theorem result_checkWork (O : blake3.Tables) (t : Transcript) {nonce : UInt64}
    (h : BitPasses O t nonce) :
    (BitSumcheck.checkWork nonce).result O t
      = .ok ((), ((t.sample 32).runTables O).2.absorb (encodeU64 nonce.toNat)) := by
  have hcheck : (t.checkCircuitWork nonce).runTables O
      = some (((t.sample 32).runTables O).2.absorb (encodeU64 nonce.toNat)) := by
    show (if 10 ≤ Transcript.leadingZeros 4 (O .transcript (Transcript.circuitWorkQuery
      ((t.sample 32).runTables O).1 nonce)) then some _ else none) = _
    split
    · rfl
    · contradiction
  unfold BitSumcheck.checkWork
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, Pallas.result_lift, hcheck]
  rfl

/-- **Where an honest prover of the bit sumcheck can be stopped**: at a transcript after which no
nonce passes the proof of work, or where a challenge meets its limit of samples
(`BitSumcheck.challenge` refuses after `attempts` samples that are not elements). -/
def BitStuck (O : blake3.Tables) (attempts : ℕ) (s : Transcript) : Prop :=
  (¬∃ nonce : UInt64, BitPasses O s nonce)
    ∨ ∃ t : Transcript, (BitSumcheck.challenge attempts).result O t = .error s

/-- Absorbing messages leaves the transcript with them absorbed. -/
theorem result_absorbAll (O : blake3.Tables) (messages : List (List UInt8)) (t : Transcript) :
    (BitSumcheck.absorbAll messages).result O t = .ok ((), t.absorbAll messages) := rfl

/-- **The rounds of the bit sumcheck accept the honest prover's rounds.** For a sumcheck `S` of
a sum whose honest polynomials have the coefficients that the prover sends, less the pads
`pads`: the prover stops where an honest prover can be stopped, or its rounds are accepted by
the verifier's, with the same challenges and transcript, and the rounds without their pads end
with the sumcheck's claim at the challenges. -/
theorem honestBitRounds_complete (O : blake3.Tables) (attempts : ℕ)
    (constant quadratic : List Fq2 → Fq2) (S : PQZcash.Polynomial.Sumcheck Fq2 2)
    (pads : ℕ → Fq2) (hsum : S.IsSum)
    (hcoefficients : ∀ q : List Fq2, q.length < S.rounds →
      constant q - pads (2 * q.length) = (S.poly q).coeff 0
        ∧ quadratic q - pads (2 * q.length + 1) = (S.poly q).coeff 2) :
    ∀ (n : ℕ) (pre : List Fq2) (t : Transcript), pre.length + n ≤ S.rounds →
      (∃ (rounds : List BitRound) (point : List Fq2) (t' : Transcript),
        (honestBitRounds O attempts constant quadratic pre n).result O t = .ok ((rounds, point), t')
          ∧ (BitSumcheck.rounds attempts rounds).result O t = .ok (point, t')
          ∧ rounds.length = n ∧ point.length = n
          ∧ PQZcash.Polynomial.claimAfter PQZcash.Polynomial.quadraticRound (S.claim pre)
              (BitSumcheck.clearRounds rounds ((List.range' (2 * pre.length) (2 * n)).map pads))
              point
            = S.claim (pre ++ point))
        ∨ ∃ s, (honestBitRounds O attempts constant quadratic pre n).result O t = .error s
          ∧ BitStuck O attempts s := by
  intro n
  induction n with
  | zero =>
    intro pre t _
    refine .inl ⟨[], [], t, rfl, rfl, rfl, rfl, ?_⟩
    simp [BitSumcheck.clearRounds]
  | succ n ih =>
    intro pre t hlen
    have hlt : pre.length < S.rounds := by omega
    set t1 := t.absorbAll [encode (constant pre), encode (quadratic pre)] with ht1
    by_cases hwork : ∃ nonce : UInt64, BitPasses O t1 nonce
    swap
    · refine .inr ⟨t1, ?_, .inl hwork⟩
      show ((BitSumcheck.absorbAll _ >>= _) : BitSumcheck.Step _).result O t = _
      rw [Step.result_bind, result_absorbAll]
      dsimp only
      rw [Step.result_bind, result_honestBitWork_of_not O t1 hwork]
    set nonce := Classical.choose hwork
    set t2 := ((t1.sample 32).runTables O).2.absorb (encodeU64 nonce.toNat) with ht2
    have hrun : (honestBitRounds O attempts constant quadratic pre (n + 1)).result O t
        = ((BitSumcheck.challenge attempts >>= fun x =>
          honestBitRounds O attempts constant quadratic (pre ++ [x]) n >>= fun ⟨rounds, point⟩ =>
            Pure.pure ({ constant := constant pre, quadratic := quadratic pre, nonce := nonce }
              :: rounds, x :: point)) : BitSumcheck.Step _).result O t2 := by
      show ((BitSumcheck.absorbAll _ >>= _) : BitSumcheck.Step _).result O t = _
      rw [Step.result_bind, result_absorbAll]
      dsimp only
      rw [Step.result_bind, result_honestBitWork O t1 hwork]
    have hverify : ∀ (rounds : List BitRound),
        (BitSumcheck.rounds attempts
          ({ constant := constant pre, quadratic := quadratic pre, nonce := nonce } :: rounds)).result
            O t
          = ((BitSumcheck.challenge attempts >>= fun first =>
              BitSumcheck.rounds attempts rounds >>= fun point =>
                Pure.pure (first :: point)) : BitSumcheck.Step _).result O t2 := by
      intro rounds
      rw [BitSumcheck.rounds, Step.result_bind, result_absorbAll]
      dsimp only
      rw [Step.result_bind, result_checkWork O t1 (Classical.choose_spec hwork)]
    rcases hchallenge : (BitSumcheck.challenge attempts).result O t2 with s | ⟨x, t3⟩
    · refine .inr ⟨s, ?_, .inr ⟨t2, hchallenge⟩⟩
      rw [hrun, Step.result_bind, hchallenge]
    rcases ih (pre ++ [x]) t3 (by simp only [List.length_append, List.length_singleton]; omega)
      with ⟨rounds, point, t', hhonest, hrounds, hrl, hpl, hclaim⟩ | ⟨s, hs, hstuck⟩
    · refine .inl ⟨{ constant := constant pre, quadratic := quadratic pre, nonce := nonce } :: rounds,
        x :: point, t', ?_, ?_, ?_, by simp [hpl], ?_⟩
      · rw [hrun, Step.result_bind, hchallenge]
        dsimp only
        rw [Step.result_bind, hhonest]
        rfl
      · rw [hverify, Step.result_bind, hchallenge]
        dsimp only
        rw [Step.result_bind, hrounds]
        rfl
      · simp [hrl]
      · obtain ⟨hc0, hc2⟩ := hcoefficients pre hlt
        have hrange : List.range' (2 * pre.length) (2 * (n + 1))
            = 2 * pre.length :: (2 * pre.length + 1)
              :: List.range' (2 * (pre ++ [x]).length) (2 * n) := by
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range'_succ, List.range'_succ]
          simp only [List.length_append, List.length_singleton]
          congr 2
        rw [hrange, List.map_cons, List.map_cons, BitSumcheck.clearRounds, hc0, hc2,
          PQZcash.Polynomial.claimAfter, PQZcash.Polynomial.eval_quadraticRound, ← hsum pre hlt]
        dsimp only
        rw [eval_quadratic_honest _ (S.natDegree_poly pre hlt), S.eval_poly pre x hlt, hclaim,
          List.append_assoc, List.singleton_append]
    · refine .inr ⟨s, ?_, hstuck⟩
      rw [hrun, Step.result_bind, hchallenge]
      dsimp only
      rw [Step.result_bind, hs]

/-- The mixes are sampled, or a challenge meets its limit of samples. -/
theorem challenges_outcome (O : blake3.Tables) (attempts : ℕ) :
    ∀ (k : ℕ) (t : Transcript),
      (∃ (mixes : List Fq2) (t' : Transcript),
        (BitSumcheck.challenges attempts k).result O t = .ok (mixes, t') ∧ mixes.length = k)
        ∨ ∃ s, (BitSumcheck.challenges attempts k).result O t = .error s
          ∧ BitStuck O attempts s := by
  intro k
  induction k with
  | zero => intro t; exact .inl ⟨[], t, rfl, rfl⟩
  | succ k ih =>
    intro t
    rcases hfirst : (BitSumcheck.challenge attempts).result O t with s | ⟨x, t1⟩
    · refine .inr ⟨s, ?_, .inr ⟨t, hfirst⟩⟩
      rw [BitSumcheck.challenges, Step.result_bind, hfirst]
    rcases ih t1 with ⟨mixes, t', hrest, hlen⟩ | ⟨s, hs, hstuck⟩
    · refine .inl ⟨x :: mixes, t', ?_, by simp [hlen]⟩
      rw [BitSumcheck.challenges, Step.result_bind, hfirst]
      dsimp only
      rw [Step.result_bind, hrest]
      rfl
    · refine .inr ⟨s, ?_, hstuck⟩
      rw [BitSumcheck.challenges, Step.result_bind, hfirst]
      dsimp only
      rw [Step.result_bind, hs]

/-- **What the honest prover of the fourth stage ends with**: the mixes of the columns, the
rounds that it sent, and the challenges of the rounds. -/
structure BitSent where
  /-- The mixes of the columns. -/
  mixes : List Fq2
  /-- The rounds that the prover sent. -/
  rounds : List BitRound
  /-- The challenges of the rounds. -/
  point : List Fq2

/-- **The honest prover of what goes through the transcript** (`BitSumcheck.exchange`): the
columns, the mixes, and the honest rounds for the mixes. -/
noncomputable def honestBitExchange (O : blake3.Tables) (attempts : ℕ)
    (columns : Vector UInt64 25) (constant quadratic : List Fq2 → List Fq2 → Fq2)
    (logBits : ℕ) : BitSumcheck.Step BitSent :=
  BitSumcheck.absorbAll (columns.toList.map encode) >>= fun _ =>
    BitSumcheck.challenges attempts 25 >>= fun mixes =>
      honestBitRounds O attempts (constant mixes) (quadratic mixes) [] logBits >>=
        fun ⟨rounds, point⟩ => Pure.pure { mixes := mixes, rounds := rounds, point := point }

/-- **The verifier's exchange accepts the honest prover's**, for columns below the bound: the
prover stops where an honest prover can be stopped, or the exchange accepts the columns and the
rounds that it sent, with its mixes and challenges, and the rounds without their pads end with
the sumcheck's claim at the challenges. -/
theorem honestBitExchange_complete (O : blake3.Tables) (attempts columnBits logBits : ℕ)
    (columns : Vector UInt64 25) (constant quadratic : List Fq2 → List Fq2 → Fq2)
    (S : List Fq2 → PQZcash.Polynomial.Sumcheck Fq2 2) (pads : ℕ → Fq2)
    (hsum : ∀ mixes, (S mixes).IsSum) (hrounds : ∀ mixes, (S mixes).rounds = logBits)
    (hcoefficients : ∀ (mixes q : List Fq2), q.length < (S mixes).rounds →
      constant mixes q - pads (2 * q.length) = ((S mixes).poly q).coeff 0
        ∧ quadratic mixes q - pads (2 * q.length + 1) = ((S mixes).poly q).coeff 2)
    (hcolumns : ∀ column ∈ columns.toList, column.toNat < 2 ^ columnBits) (t : Transcript) :
    (∃ (mixes : List Fq2) (rounds : List BitRound) (point : List Fq2) (t' : Transcript),
      (honestBitExchange O attempts columns constant quadratic logBits).result O t
          = .ok ({ mixes := mixes, rounds := rounds, point := point }, t')
        ∧ (BitSumcheck.exchange attempts columnBits logBits
            { columns := columns, rounds := rounds }).result O t
          = .ok ({ mixes := mixes, point := point }, t')
        ∧ mixes.length = 25 ∧ point.length = logBits ∧ rounds.length = logBits
        ∧ PQZcash.Polynomial.claimAfter PQZcash.Polynomial.quadraticRound ((S mixes).claim [])
            (BitSumcheck.clearRounds rounds ((List.range (2 * logBits)).map pads)) point
          = (S mixes).claim point)
      ∨ ∃ s, (honestBitExchange O attempts columns constant quadratic logBits).result O t
          = .error s ∧ BitStuck O attempts s := by
  set t1 := t.absorbAll (columns.toList.map encode) with ht1
  have hany : columns.toList.any (fun column => 2 ^ columnBits ≤ column.toNat) = false := by
    rw [List.any_eq_false]
    intro c hc
    have := hcolumns c hc
    simp only [decide_eq_true_eq]
    omega
  rcases challenges_outcome O attempts 25 t1 with ⟨mixes, t2, hmixes, hlen⟩ | ⟨s, hs, hstuck⟩
  swap
  · refine .inr ⟨s, ?_, hstuck⟩
    unfold honestBitExchange
    rw [Step.result_bind, result_absorbAll]
    dsimp only
    rw [Step.result_bind, hs]
  rcases honestBitRounds_complete O attempts (constant mixes) (quadratic mixes) (S mixes) pads
      (hsum mixes) (hcoefficients mixes) logBits [] t2 (by rw [hrounds]; simp)
    with ⟨rounds, point, t', hhonest, hverify, hrl, hpl, hclaim⟩ | ⟨s, hs, hstuck⟩
  · refine .inl ⟨mixes, rounds, point, t', ?_, ?_, hlen, hpl, hrl, ?_⟩
    · unfold honestBitExchange
      rw [Step.result_bind, result_absorbAll]
      dsimp only
      rw [Step.result_bind, hmixes]
      dsimp only
      rw [Step.result_bind, hhonest]
      rfl
    · unfold BitSumcheck.exchange
      simp only [hany, Bool.false_eq_true, ↓reduceIte]
      rw [Step.result_bind, result_absorbAll]
      dsimp only
      rw [Step.result_bind, hmixes]
      dsimp only
      simp only [hrl, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [Step.result_bind, hverify]
      rfl
    · simpa [List.range_eq_range'] using hclaim
  · refine .inr ⟨s, ?_, hstuck⟩
    unfold honestBitExchange
    rw [Step.result_bind, result_absorbAll]
    dsimp only
    rw [Step.result_bind, hmixes]
    dsimp only
    rw [Step.result_bind, hs]

open PQZcash.Polynomial in
/-- **The honest sumcheck of the stage**, for the mixes: of the product of the extensions of the
bits' weights and of the message's bits. -/
noncomputable def bitSumcheckOf (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (mixes : List Fq2) : Sumcheck Fq2 2 :=
  Sumcheck.ofMvPolynomial
    (PQZcash.Polynomial.extension (BitSumcheck.weightTable r words mixes layout.grid.logBits)
      * PQZcash.Polynomial.extension (BitSumcheck.dataTable layout bit))
    (degreeOf_extension_mul_le _ _)

/-- The constant coefficient that the honest prover sends: the honest polynomial's, plus its
pad. -/
noncomputable def honestConstant (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (mixes q : List Fq2) : Fq2 :=
  ((bitSumcheckOf r words layout bit mixes).poly q).coeff 0
    + BitSumcheck.roundPad layout bit (2 * q.length)

/-- The quadratic coefficient that the honest prover sends: the honest polynomial's, plus its
pad. -/
noncomputable def honestQuadratic (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (mixes q : List Fq2) : Fq2 :=
  ((bitSumcheckOf r words layout bit mixes).poly q).coeff 2
    + BitSumcheck.roundPad layout bit (2 * q.length + 1)

/-- **The honest prover of the fourth stage**, for the slots' weights and the committed message. -/
noncomputable def honestBitSumcheck (O : blake3.Tables) (key : Key) (words : Array Fp)
    (layout : BitzLayout) (bit : ℕ → Bool) : BitSumcheck.Step BitSent :=
  honestBitExchange O BitSumcheck.sampleAttempts (honestColumns key.relation words layout bit)
    (honestConstant key.relation words layout bit) (honestQuadratic key.relation words layout bit)
    key.logBits

/-- **The terminal of honest rounds holds of the message**: if the claim that the rounds take
holds, and the rounds without their pads end with the honest sumcheck's claim, the terminal
holds (`BitSumcheck.Terminal.Holds`). -/
theorem terminal_holds_honest (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (columns : Vector UInt64 25) (rounds : List BitRound)
    (mixes point : List Fq2) (hpoint : point.length = layout.grid.logBits)
    (hrounds : rounds.length = layout.grid.logBits)
    (hbatched : BitSumcheck.Batched r words layout bit columns.toList mixes)
    (hclaim : PQZcash.Polynomial.claimAfter PQZcash.Polynomial.quadraticRound
        ((bitSumcheckOf r words layout bit mixes).claim [])
        (BitSumcheck.clearRounds rounds (BitSumcheck.roundPads layout bit)) point
      = (bitSumcheckOf r words layout bit mixes).claim point) :
    (BitSumcheck.terminal r words { columns := columns, rounds := rounds }
      { mixes := mixes, point := point }).Holds layout bit columns.toList := by
  have hclear : (bitSumcheckOf r words layout bit mixes).claim []
      = dot mixes (BitSumcheck.clearColumns layout bit columns.toList) := by
    rw [hbatched]
    show PQZcash.Polynomial.partialSum _ _ [] = _
    rw [PQZcash.Polynomial.partialSum_nil, PQZcash.Polynomial.sum_extension_mul]
    exact Finset.sum_congr rfl fun p _ => by
      rw [BitSumcheck.weightTable, BitSumcheck.dataTable, Vector.get_ofFn, Vector.get_ofFn]
  have hlast : (bitSumcheckOf r words layout bit mixes).claim point
      = MvPolynomial.eval (fun j : Fin layout.grid.logBits => point.getD j 0)
          (PQZcash.Polynomial.extension (BitSumcheck.weightTable r words mixes layout.grid.logBits))
        * MvPolynomial.eval (fun j : Fin layout.grid.logBits => point.getD j 0)
          (PQZcash.Polynomial.extension (BitSumcheck.dataTable layout bit)) := by
    show PQZcash.Polynomial.partialSum _ _ point = _
    rw [PQZcash.Polynomial.partialSum_eq_eval _ _ hpoint, map_mul]
  have hstep := BitSumcheck.claimAfter_clearRounds
    (dot mixes (BitSumcheck.columnValues columns.toList))
    (dot mixes (BitSumcheck.clearColumns layout bit columns.toList)) rounds
    (BitSumcheck.roundPads layout bit) point (by rw [hrounds, hpoint])
    (by simp [BitSumcheck.roundPads, hrounds])
  rw [← hclear, hclaim, hlast] at hstep
  unfold BitSumcheck.Terminal.Holds BitSumcheck.terminal
  simp only
  rw [BitSumcheck.weightAt_eq_extension r words mixes point hpoint, BitSumcheck.dot_bridgeWeights,
    BitSumcheck.dot_sub _ _ _ (by simp [BitSumcheck.clearColumns, BitSumcheck.columnValues])]
  linear_combination -hstep - point.prod * hclear

/-- The part of the proof that the honest prover sends to the bit sumcheck. -/
def honestBits (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool)
    (rounds : List BitRound) : BitSumcheckProof where
  columns := honestColumns r words layout bit
  rounds := rounds

/-- **Completeness of the fourth stage.** For a key with a layout of the BitZ reduction and
slots among the bits that the sumcheck counts (the conditions of
`Composition.pallasClaim_or_wrong`): if the claim of the masked Pallas reduction holds of the
committed message (`Bitz.Join.PallasClaim`), then either the honest prover stops where an
honest prover can be stopped (`BitStuck`: no nonce passes a proof of work, or a challenge meets
its limit of samples), or the bit sumcheck accepts the columns and the rounds that it sends, and
what it leaves holds of the message (`Bitz.Join.BitSumcheckClaim`). -/
theorem bitSumcheck_complete (O : blake3.Tables) (key : Key) (layout : BitzLayout)
    (bit : ℕ → Bool) (pallas : Pallas.Output) (proof : Proof)
    (hlayout : key.bitz? = some layout)
    (hslots : Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (hpallas : Join.PallasClaim key.relation layout pallas bit) :
    (∃ (mixes : List Fq2) (rounds : List BitRound) (point : List Fq2) (t' : Transcript)
        (out : BitSumcheck.Output),
      (honestBitSumcheck O key pallas.batch.words layout bit).result O pallas.transcript
          = .ok ({ mixes := mixes, rounds := rounds, point := point }, t')
        ∧ (key.bitSumcheck pallas.batch.words
            { proof with bits := honestBits key.relation pallas.batch.words layout bit rounds }
            pallas.transcript).runTables O = .ok out
        ∧ Join.BitSumcheckClaim layout pallas.claim out.terminal
          (honestColumns key.relation pallas.batch.words layout bit).toList bit)
      ∨ ∃ s, (honestBitSumcheck O key pallas.batch.words layout bit).result O pallas.transcript
          = .error s ∧ BitStuck O BitSumcheck.sampleAttempts s := by
  have KL := Bridge.keyLayout_of_bitz? hlayout
  set r := key.relation
  set words := pallas.batch.words
  have hcolumns : ∀ column ∈ (honestColumns r words layout bit).toList,
      column.toNat < 2 ^ r.columnBits := by
    intro column hcolumn
    have hmem : column.toNat ∈ (honestColumns r words layout bit).toList.map (·.toNat) :=
      List.mem_map_of_mem hcolumn
    rw [toNat_honestColumns r words layout bit KL.columnBits_le, List.mem_map] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    rw [← hk, ← KL.columnBits_eq]
    exact honestColumn_lt r words layout bit k
  rcases honestBitExchange_complete O BitSumcheck.sampleAttempts r.columnBits key.logBits
      (honestColumns r words layout bit) (honestConstant r words layout bit)
      (honestQuadratic r words layout bit) (bitSumcheckOf r words layout bit)
      (BitSumcheck.roundPad layout bit)
      (fun mixes => PQZcash.Polynomial.Sumcheck.isSum_ofMvPolynomial _ _)
      (fun mixes => KL.logBits_eq)
      (fun mixes q _ => ⟨by rw [honestConstant]; ring, by rw [honestQuadratic]; ring⟩)
      hcolumns pallas.transcript
    with ⟨mixes, rounds, point, t', hhonest, hexchange, hmixes, hpoint, hrounds, hclaim⟩
      | hstuck
  · refine .inl ⟨mixes, rounds, point, t',
      { terminal := BitSumcheck.terminal r words (honestBits r words layout bit rounds)
          { mixes := mixes, point := point }
        transcript := t' }, hhonest, ?_, ?_, ?_⟩
    · rw [Key.bitSumcheck, Key.runTables_bitSumcheckWithin]
      erw [hexchange]
      rfl
    · rw [← KL.logBits_eq] at hpoint hrounds hclaim
      exact terminal_holds_honest r words layout bit _ rounds mixes point hpoint hrounds
        (batched_honest r words layout bit mixes hslots hmixes KL.columnBits_le KL.columnBits_eq)
        hclaim
    · exact recomposes_honest (fun slot hslot => KL.width_le hslot) KL.columnBits_le
        KL.columnBits_eq ((Join.holds_iff_pallasHolds _ _ _ _).mp hpallas)
  · exact .inr hstuck

end PQZcash.Hinoki.Complete
