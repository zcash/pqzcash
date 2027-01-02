module

public import PQZcash.Hinoki.ZK.PositionsLoop
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# The law of the positions that the loop draws

The Rust draws the opened positions of a level by a loop: it squeezes a position until the
squeezes hold `q` distinct positions, and opens these (`pcs/beep/mod.rs:687-693`). This file
is about the law of that set when every squeeze is a uniform position.

`posStop q` is the stop rule of the loop on the positions drawn so far. `loopSet q l` is the set of
the positions of the tape `l` up to the stop, and `none` if the tape ends before the stop: the tape
has a fixed length, the cap of the loop.

## Results

* `loopSet_card`: the set has `q` positions.
* `loopSet_map`: a permutation of the positions permutes the set.
* `loopLaw_apply_eq`: for a uniform tape, two sets of `q` positions have the same probability.
* `loopLaw_apply_mul_choose`: for a set `A` of `q` positions, the probability of `A` times the
  number of sets of `q` positions is the probability that the loop stops before the cap.

So the set that the loop draws, given that it stops before the cap, is a uniform set of `q`
positions: the model law `GoodProb.posLaw`. Without a cap, as in the Rust, the loop stops with
probability one. With the cap `K` the distance to the model law is the probability that `K`
uniform positions hold fewer than `q` distinct ones. That bound is not proved here.

The counting obstruction to an exactly uniform set of positions is for a decoder that reads a
fixed number of blocks. It does not apply here: the loop reads a number of blocks that depends
on the blocks.
-/

namespace PQZcash.Hinoki.ZK.PositionsLoop

open PQZcash.Oracle
open scoped ENNReal

variable {α : Type} [DecidableEq α]

/-- The stop rule of the loop: the squeezes hold `q` distinct positions. -/
def posStop (q : ℕ) (l : List α) : Bool := decide (q ≤ l.toFinset.card)

/-- The set of the positions that the loop draws from the tape `l`: the positions up to the
stop. It is `none` if the tape ends before the stop. -/
def loopSet (q : ℕ) (l : List α) : Option (Finset α) :=
  if q ≤ (cutTape (posStop q) l).toFinset.card then some (cutTape (posStop q) l).toFinset
  else none

/-- The stop rule of a stage that ends with the loop, on the blocks of the stage: the `f`
squeezes before the loop are done, and the positions `pos` of the blocks after them hold `q`
distinct positions. This is a rule `d₂` or `d₃` of `PositionsLoop.lean`. -/
def stageStop {B : Type} (f q : ℕ) (pos : B → α) (bs : List B) : Bool :=
  decide (f ≤ bs.length) && posStop q ((bs.drop f).map pos)

/-- A list of which no proper prefix holds `q` distinct positions holds at most `q`. -/
theorem card_toFinset_le_of_running (q : ℕ) (c : List α)
    (hrun : ∀ i < c.length, posStop q (c.take i) = false) : c.toFinset.card ≤ q := by
  rcases List.eq_nil_or_concat c with rfl | ⟨c', x, rfl⟩
  · simp
  · rw [List.concat_eq_append] at hrun ⊢
    have h := hrun c'.length (by simp)
    rw [List.take_left' rfl, posStop, decide_eq_false_iff_not, not_le] at h
    rw [List.toFinset_append]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ([x] : List α).toFinset.card = 1 := by simp
    omega

/-- **The loop draws exactly `q` positions.** -/
theorem loopSet_card {q : ℕ} {l : List α} {A : Finset α} (h : loopSet q l = some A) :
    A.card = q := by
  unfold loopSet at h
  split_ifs at h with hq
  obtain rfl := Option.some.inj h
  obtain ⟨t, ht⟩ := cutTape_prefix (posStop q) l
  have hle := card_toFinset_le_of_running q (cutTape (posStop q) l) fun i hi => by
    have := cutTape_running (posStop q) l hi
    rwa [← ht, List.take_append_of_le_length hi.le] at this
  omega

section Map

variable {β : Type} [DecidableEq β]

/-- The distinct entries of a mapped list are the image of its distinct entries. Moves the stop rule
and the drawn set along a renaming of the positions in `posStop_map` and `loopSet_map`. -/
theorem toFinset_map (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext b
  simp

/-- An injective renaming of the positions does not change the stop rule. -/
theorem posStop_map (q : ℕ) (f : α → β) (hf : Function.Injective f) (l : List α) :
    posStop q (l.map f) = posStop q l := by
  rw [posStop, posStop, toFinset_map, Finset.card_image_of_injective _ hf]

/-- A chain on a renamed tape consumes the renamed blocks. -/
theorem cutTape_map {B B' : Type} (f : B → B') (d : List B → Bool) (d' : List B' → Bool)
    (h : ∀ l, d' (l.map f) = d l) (l : List B) :
    cutTape d' (l.map f) = (cutTape d l).map f := by
  have hc := List.prefix_iff_eq_take.mp (cutTape_prefix d l)
  have hm : ∀ i, (l.map f).take i = (l.take i).map f := fun i => (List.map_take).symm
  rw [hc, ← hm]
  refine cutTape_eq_take d' _ (by rw [List.length_map]; exact cutTape_length_le d l)
    (fun i hi => ?_) ?_
  · rw [hm, h]
    exact cutTape_running d l hi
  · rcases cutTape_eq_or d l with e | e
    · right
      rw [List.length_map]
      exact congrArg List.length e
    · left
      rw [hm, h, ← hc]
      exact e

/-- **A renaming of the positions renames the set that the loop draws.** -/
theorem loopSet_map (q : ℕ) (f : α → β) (hf : Function.Injective f) (l : List α) :
    loopSet q (l.map f) = (loopSet q l).map (Finset.image f) := by
  unfold loopSet
  rw [cutTape_map f (posStop q) (posStop q) (posStop_map q f hf), toFinset_map,
    Finset.card_image_of_injective _ hf]
  split_ifs <;> rfl

end Map

/-- The probability of the image of a point under an injective function. -/
theorem map_apply_of_injective {γ δ : Type*} (p : PMF γ) (g : γ → δ)
    (hg : Function.Injective g) (a : γ) : (p.map g) (g a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    simp [hg.eq_iff, Ne.symm hb]

/-- Two sets of the same size are exchanged by a permutation. -/
theorem exists_perm_image_eq [Fintype α] {A A' : Finset α} (h : A.card = A'.card) :
    ∃ σ : Equiv.Perm α, A.image σ = A' := by
  have e : {x // x ∈ A} ≃ {x // x ∈ A'} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h])
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · rw [Finset.card_image_of_injective _ (Equiv.injective _), h]

section Law

variable [Fintype α] [Nonempty α]

/-- The law of the set that the loop draws from a uniform tape of `K` positions. -/
noncomputable def loopLaw (q K : ℕ) : PMF (Option (Finset α)) :=
  (uniform (Fin K → α)).map fun b => loopSet q (List.ofFn b)

/-- The law of the loop does not change when the positions are permuted. -/
theorem loopLaw_map_perm (q K : ℕ) (σ : Equiv.Perm α) :
    (loopLaw (α := α) q K).map (Option.map (Finset.image σ)) = loopLaw q K := by
  have h₁ : (uniform (Fin K → α)).map (Equiv.piCongrRight fun _ : Fin K => σ) =
      uniform (Fin K → α) := map_uniform_equiv _
  rw [loopLaw, PMF.map_comp]
  conv_rhs => rw [← h₁, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun b => ?_)
  change (loopSet q (List.ofFn b)).map (Finset.image σ) =
    loopSet q (List.ofFn fun i => σ (b i))
  rw [← loopSet_map q σ σ.injective, List.map_ofFn]
  rfl

/-- **Two sets of `q` positions have the same probability.** -/
theorem loopLaw_apply_eq (q K : ℕ) {A A' : Finset α} (h : A.card = A'.card) :
    loopLaw q K (some A) = loopLaw q K (some A') := by
  obtain ⟨σ, rfl⟩ := exists_perm_image_eq h
  have hinj : Function.Injective (Option.map (Finset.image σ)) :=
    Option.map_injective (Finset.image_injective σ.injective)
  have := map_apply_of_injective (loopLaw (α := α) q K) _ hinj (some A)
  rw [loopLaw_map_perm] at this
  exact this.symm

/-- A set that the loop draws with positive probability has `q` positions. -/
theorem loopLaw_apply_eq_zero (q K : ℕ) {A : Finset α} (h : A.card ≠ q) :
    loopLaw q K (some A) = 0 := by
  rw [PMF.apply_eq_zero_iff, loopLaw, PMF.support_map]
  rintro ⟨b, -, hb⟩
  exact h (loopSet_card hb)

/-- **The loop draws a uniform set of `q` positions when it stops before the cap.** For a set
`A` of `q` positions, the probability that the loop draws `A`, times the number of sets of `q`
positions, is the probability that the loop stops within the `K` squeezes of the tape. -/
theorem loopLaw_apply_mul_choose (q K : ℕ) {A : Finset α} (h : A.card = q) :
    loopLaw q K (some A) * (Fintype.card α).choose q = 1 - loopLaw (α := α) q K none := by
  have hsum : loopLaw (α := α) q K none + ∑ B : Finset α, loopLaw q K (some B) = 1 := by
    rw [← Fintype.sum_option (f := fun o => loopLaw (α := α) q K o)]
    exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  have hB : ∑ B : Finset α, loopLaw q K (some B) =
      loopLaw q K (some A) * (Fintype.card α).choose q := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.powersetCard q Finset.univ))
      fun B _ hB => loopLaw_apply_eq_zero q K fun hc => hB (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hc⟩)]
    rw [Finset.sum_congr rfl fun B hB => loopLaw_apply_eq q K
      ((Finset.mem_powersetCard.mp hB).2.trans h.symm), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [hB] at hsum
  rw [add_comm] at hsum
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top hsum

end Law

end PQZcash.Hinoki.ZK.PositionsLoop
