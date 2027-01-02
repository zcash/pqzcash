module

public import PQZcash.Hinoki.ZK.RecoveryRom

@[expose] public section

/-!
# The two evaluations at the point, in the rounds of the step list

At a profile with the layers of the product trees checked at one point
(`Profile.pointTrees`), the rounds of the step list (`Decoder.rounds`, `RecoveryRom.lean`) send
one message in another form than the record of its step: `Decoder.sendMap` multiplies the
first two values of the chunk of the round `Decoder.evalsRound` by the weight of the last node
at the point of the tape. This file says which values these are.

## What is proved

* `Schedule.log_of_labels`: a log whose labels have two consecutive labels `l₀`, `l₁` has a
  record for each at that place.
* `schedule_point`: with the flag, the step list is `A ++ gkrPoint :: gkrEvals :: B`, and
  neither `A` nor `B` has the step `gkrPoint`.
* `treePoint_of_point`: the point of such a log (`treePoint`, which the replay reads) is the
  coin of its record of `gkrPoint`.
* `Decoder.shown_evals`: for a log with the labels of the step list and a decoder that reads
  the point from at least one challenge, the chunk of the round `Decoder.evalsRound` under
  `Decoder.sendMap`, at the tape of the log, starts with the two values of the record of
  `gkrEvals`, each times the weight of the last node at `treePoint` of the log. So the two
  values that `Decoder.rounds` sends there, and that a simulated view shows, are the weight
  times the record, with the point that the replay of the log uses.

## What is not proved

* That the weight times the record is the pair of evaluations that the Rust sends. For a run
  of the prover of the model the record is `Interpolated.normal` plus the pad
  (`ClaimChain.StepOk`), and the weight times it is the value at the point of the
  interpolation through all the factors (`Interpolated.weight_mul_normal_add`, past the point
  rule, where the weight is not zero: `weight_last_ne_zero_of_pointRule`), which is what
  `finish` of `pcs/gkr/transcript_masks.rs` sends, by reading it. No trace of the Rust with
  the flag is compared.
* Anything for a decoder that reads the point from no challenge (`E.cnt (.f128 1) = 0`):
  there `Decoder.evalsRound` is not after a challenge of the point, and `Decoder.sendMap`
  may multiply other values. The statements of the games hold for such a decoder too, since
  the map is public; the reading of their messages does not.
* That a log has the labels of the step list. It is so for a completed run and for a
  completed simulation (`Schedule.reach_labels`, `Schedule.simulate_done`).
-/

namespace PQZcash.Hinoki.ZK

namespace Schedule

section Labels

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ}

/-- **A log whose labels have the consecutive labels `l₀`, `l₁` has a record for each at that
place.** -/
theorem log_of_labels {evs : List (Ev 𝔖 kind)} {A B : List L} {l₀ l₁ : L}
    (h : evs.map Sigma.fst = A ++ l₀ :: l₁ :: B) :
    ∃ (pre : List (Ev 𝔖 kind)) (r₀ : (kind l₀).Record 𝔖) (r₁ : (kind l₁).Record 𝔖)
      (rest : List (Ev 𝔖 kind)),
      evs = pre ++ ⟨l₀, r₀⟩ :: ⟨l₁, r₁⟩ :: rest ∧ pre.map Sigma.fst = A ∧
        rest.map Sigma.fst = B := by
  obtain ⟨pre, tl, rfl, hpre, htl⟩ := List.map_eq_append_iff.mp h
  obtain ⟨e₀, tl', rfl, h₀, htl'⟩ := List.map_eq_cons_iff.mp htl
  obtain ⟨e₁, rest, rfl, h₁, hrest⟩ := List.map_eq_cons_iff.mp htl'
  obtain ⟨l, r⟩ := e₀
  obtain ⟨l', r'⟩ := e₁
  cases h₀
  cases h₁
  exact ⟨pre, r, r', rest, rfl, hpre, hrest⟩

end Labels

end Schedule

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures

/-- The steps of the gate groups have no step `gkrPoint`. -/
theorem not_mem_terminalSteps : ∀ (ds : List ℕ) (g : ℕ), Label.gkrPoint ∉ terminalSteps g ds
  | [], _ => by simp [terminalSteps]
  | d :: ds, g => by
    simp [terminalSteps, groupSteps, not_mem_terminalSteps ds (g + 1)]

/-- **With the layers checked at one point, the step list has the point and the two
evaluations once**: it is `A ++ gkrPoint :: gkrEvals :: B`, and neither `A` nor `B` has the
step `gkrPoint`. -/
theorem schedule_point {p : Profile} (hpt : p.pointTrees = true) :
    ∃ A B : List Label, schedule p = A ++ .gkrPoint :: .gkrEvals :: B ∧
      Label.gkrPoint ∉ A ∧ Label.gkrPoint ∉ B := by
  refine ⟨.slack :: (pallasSteps p ++ bridgeSteps p ++
      ([.folds, .pallasQuotient, .fingerprintQuotients, .coordinateQuotients] ++
        (List.range (p.rowsLog + 1)).flatMap (layerSteps p))),
    .gkrFinishPoint :: ringSwitchSteps p, ?_, ?_, ?_⟩
  · simp [schedule, reductionSteps, treeClose, hpt]
  · simp [pallasSteps, bridgeSteps, layerSteps, not_mem_terminalSteps, hpt]
  · simp [ringSwitchSteps]

section Point

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {p : Profile}

/-- A record of another step than `gkrPoint` gives no point. -/
theorem pointOf_eq_none {e : Event p Fp Fq2} (h : e.1 ≠ .gkrPoint) : pointOf e = none := by
  obtain ⟨l, r⟩ := e
  cases l <;> first | rfl | exact absurd rfl h

/-- **The point of a log with one record of `gkrPoint` is the coin of that record.** -/
theorem treePoint_of_point (pre rest : List (Event p Fp Fq2))
    (r₀ : (kind p .gkrPoint).Record (sorts Fp Fq2)) (hpre : ∀ e ∈ pre, e.1 ≠ .gkrPoint)
    (hrest : ∀ e ∈ rest, e.1 ≠ .gkrPoint) :
    treePoint (pre ++ ⟨.gkrPoint, r₀⟩ :: rest) = (r₀ : Fin 1 → F128) 0 := by
  have h₁ : pre.filterMap pointOf = [] :=
    List.filterMap_eq_nil_iff.mpr fun e he => pointOf_eq_none (hpre e he)
  have h₂ : rest.filterMap pointOf = [] :=
    List.filterMap_eq_nil_iff.mpr fun e he => pointOf_eq_none (hrest e he)
  have h₀ : pointOf (⟨.gkrPoint, r₀⟩ : Event p Fp Fq2) = some ((r₀ : Fin 1 → F128) 0) := rfl
  rw [treePoint, List.filterMap_append, h₁, List.nil_append, List.filterMap_cons_some h₀, h₂]
  rfl

/-- `scaleTwo` on a chunk that starts with two elements of `F128`. -/
theorem scaleTwo_vals (c a b : F128) {m : Chunk (sorts Fp Fq2)} {t : List (Val (sorts Fp Fq2))}
    (h : m.vals = .el .f128 a :: .el .f128 b :: t) :
    (scaleTwo c m).vals = .el .f128 (c * a) :: .el .f128 (c * b) :: t := by
  simp only [scaleTwo, h]

variable {Stmt HC Hd : Type} {G : Geometry} {C : Type}
  {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C)

/-- **The two values that the rounds send after the point are the record of `gkrEvals` times
the weight of the last node at the point of the log.** Let the layers be checked at one point,
let the decoder read the point from at least one challenge, and let a log have the labels of
the step list. Then the chunk of the round `Decoder.evalsRound` under `Decoder.sendMap`, at
the tape read from the log, starts with the two values of the record of `gkrEvals` in the
log, each times the weight of the last node at `treePoint` of the log. -/
theorem Decoder.shown_evals (hpt : p.pointTrees = true) (hcnt : 0 < E.cnt (.f128 1))
    {evs : List (Event p Fp Fq2)} (hevs : evs.map Sigma.fst = schedule p) :
    ∃ (rec : (kind p .gkrEvals).Record (sorts Fp Fq2)) (tail : List (Val (sorts Fp Fq2))),
      (⟨.gkrEvals, rec⟩ : Event p Fp Fq2) ∈ evs ∧
        (E.sendMap E.evalsRound (recTape E.dflt (schedule p) evs)
            (evChunk (kind p) E.cnt evs E.evalsRound)).vals =
          .el .f128 (Interpolated.weight (Interpolated.low p.treeNodes) (treePoint evs)
              (Fin.last (p.rowsLog + 1)) * (rec.1 : Fin 2 → F128) 0) ::
            .el .f128 (Interpolated.weight (Interpolated.low p.treeNodes) (treePoint evs)
              (Fin.last (p.rowsLog + 1)) * (rec.1 : Fin 2 → F128) 1) :: tail := by
  obtain ⟨A, B, hs, hA, hB⟩ := schedule_point hpt
  obtain ⟨pre, r₀, r₁, rest, rfl, hpre, hrest⟩ := log_of_labels (hevs.trans hs)
  have hpre' : ∀ e ∈ pre, e.1 ≠ Label.gkrPoint := fun e he h =>
    hA (hpre ▸ List.mem_map.mpr ⟨e, he, h⟩)
  have hrest' : ∀ e ∈ (⟨.gkrEvals, r₁⟩ :: rest : List (Event p Fp Fq2)),
      e.1 ≠ Label.gkrPoint := by
    intro e he h
    rcases List.mem_cons.mp he with rfl | he
    · cases h
    · exact hB (hrest ▸ List.mem_map.mpr ⟨e, he, h⟩)
  have hρ : E.pointAt (recTape E.dflt (schedule p)
      (pre ++ ⟨.gkrPoint, r₀⟩ :: ⟨.gkrEvals, r₁⟩ :: rest)) =
      treePoint (pre ++ ⟨.gkrPoint, r₀⟩ :: ⟨.gkrEvals, r₁⟩ :: rest) := by
    rw [treePoint_of_point pre _ r₀ hpre' hrest']
    unfold Decoder.pointAt
    rw [tapeAt_recTape E.dflt r₀ _ pre hpre' hevs]
    rfl
  obtain ⟨tail, ht⟩ := evChunk_roundsTo (kind := kind p) (cnt := E.cnt) (c := .f128 1) rfl hcnt
    r₀ r₁ rest pre hpre'
  rw [hevs] at ht
  refine ⟨r₁, tail, by simp, ?_⟩
  unfold Decoder.sendMap
  split
  next =>
    rw [hρ]
    exact scaleTwo_vals _ _ _ ht
  next h => exact absurd ⟨hpt, rfl⟩ h

end Point

end Recovery

end PQZcash.Hinoki.ZK
