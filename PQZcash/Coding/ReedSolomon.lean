module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PQZcash.Coding.Johnson

@[expose] public section

/-!
# Reed–Solomon codes

Two different words of a Reed–Solomon code of dimension `k` agree at fewer than `k` positions,
and so do two different words of the code interleaved over any number of lanes. With the Johnson
bound of `PQZcash/Coding/Johnson.lean`, this bounds the lists of both.

## The codes

* `reedSolomon x k` is the code of dimension `k` at the points `x`, one for each position: its
  words are the values at the points of the polynomials of degree less than `k`
  (`evaluation`).
* `interleaved C Λ` is a code `C` interleaved over the lanes `Λ`: a symbol of a word holds one
  symbol for each lane, and each lane of the word is a word of `C`.
* `encode b x` is the encoder of an evaluation code: a message is the coefficients of a
  polynomial in a family `b` of polynomials, and its codeword is the values of that polynomial
  at the points.

## What is proved

* Two different polynomials of degree less than `k` agree at fewer than `k` distinct points
  (`agreement_evaluation_lt`), so the code has the overlap `k - 1` (`overlap_reedSolomon`).
* Interleaving keeps the overlap (`Overlap.interleaved`), as two different words differ in one
  lane. So the Johnson bound applies to the interleaved Reed–Solomon code with the overlap of
  the code itself.
* A family of independent polynomials of degree less than `k`, at distinct points of which
  there are `k` or more, encodes injectively (`encode_injective`), and its codewords are words
  of the Reed–Solomon code (`encode_mem_reedSolomon`). With `k` polynomials the family is a
  basis of the polynomials of degree less than `k`, and its codewords are all of the code
  (`range_encode_eq`).
* Polynomials whose degrees are their indices are such a basis
  (`linearIndependent_of_degree_eq`).

No decoder is here, and no bound beyond the Johnson bound.
-/

namespace PQZcash.Coding

open Finset Polynomial

variable {F : Type*} [Field F] {ι : Type*}

/-! ## The code -/

/-- The word of a polynomial at the points `x`: its value at the point of each position. -/
def evaluation (x : ι → F) (p : F[X]) : ι → F := fun i => p.eval (x i)

/-- **The Reed–Solomon code** of dimension `k` at the points `x`: the words of the polynomials
of degree less than `k`. -/
def reedSolomon (x : ι → F) (k : ℕ) : Set (ι → F) := evaluation x '' {p | p.degree < k}

section Overlap

variable [Fintype ι] [DecidableEq F]

/-- **Two different polynomials of degree less than `k` agree at fewer than `k` of the points**,
if no two positions have the same point: a position where they agree gives a root of their
difference. -/
theorem agreement_evaluation_lt {x : ι → F} (hx : Function.Injective x) {k : ℕ} {p q : F[X]}
    (hp : p.degree < k) (hq : q.degree < k) (hne : p ≠ q) :
    agreement (evaluation x p) (evaluation x q) < k := by
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdegree : (p - q).natDegree < k :=
    (natDegree_lt_iff_degree_lt hsub).mpr ((degree_sub_le p q).trans_lt (max_lt hp hq))
  have hroots : ∀ i ∈ ({i | evaluation x p i = evaluation x q i} : Finset ι),
      x i ∈ (p - q).roots.toFinset := by
    intro i hi
    rw [mem_filter] at hi
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
    exact hi.2
  calc agreement (evaluation x p) (evaluation x q)
      ≤ #(p - q).roots.toFinset := card_le_card_of_injOn x hroots hx.injOn
    _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ < k := hdegree

/-- **The overlap of a Reed–Solomon code.** Two different words of the code of dimension `k` at
distinct points agree at no more than `k - 1` positions. -/
theorem overlap_reedSolomon {x : ι → F} (hx : Function.Injective x) (k : ℕ) :
    Overlap (reedSolomon x k) (k - 1) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  have h := agreement_evaluation_lt hx hp hq fun heq => hne (by rw [heq])
  omega

end Overlap

/-- A polynomial of degree less than `k` is determined by its values at `k` or more distinct
points. -/
theorem evaluation_injOn [Fintype ι] {x : ι → F} (hx : Function.Injective x) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : Set.InjOn (evaluation x) {p | p.degree < k} := by
  classical
  intro p hp q hq heq
  by_contra hne
  have h := agreement_evaluation_lt hx hp hq hne
  rw [heq, agreement_eq_card_iff.mpr rfl] at h
  omega

/-! ## The interleaved code -/

section Interleaved

variable [Fintype ι] {α Λ : Type*} [DecidableEq α] [DecidableEq (Λ → α)]

/-- **A code interleaved over the lanes `Λ`**: a symbol of a word holds a symbol for each lane,
and each lane of the word is a word of `C`. -/
def interleaved (C : Set (ι → α)) (Λ : Type*) : Set (ι → Λ → α) :=
  {w | ∀ l : Λ, (fun i => w i l) ∈ C}

/-- **Interleaving keeps the overlap.** Two different words of the interleaved code differ in
one lane, and agree only where that lane's words do. -/
theorem Overlap.interleaved {C : Set (ι → α)} {a : ℕ} (hC : Overlap C a) :
    Overlap (interleaved C Λ) a := by
  refine hC.of_map fun u hu v hv hne => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hi
  exact ⟨fun symbol => symbol l, hu l, hv l, fun heq => hl (congrFun heq i)⟩

end Interleaved

/-! ## Evaluation codes -/

section Encode

variable {κ : Type*} [Fintype κ]

/-- The polynomial that has the coefficients `m` in the family `b` of polynomials. -/
noncomputable def combination (b : κ → F[X]) (m : κ → F) : F[X] := ∑ j, m j • b j

/-- **The encoder of an evaluation code**: the codeword of a message is the word of the
polynomial that has the message for its coefficients in the family `b`. -/
noncomputable def encode (b : κ → F[X]) (x : ι → F) (m : κ → F) : ι → F :=
  evaluation x (combination b m)

/-- A symbol of a codeword is the sum of the message with the values of the family at the
position's point. -/
theorem encode_apply (b : κ → F[X]) (x : ι → F) (m : κ → F) (i : ι) :
    encode b x m i = ∑ j, m j * (b j).eval (x i) := by
  rw [encode, evaluation, combination, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by rw [eval_smul, smul_eq_mul]

/-- A combination of polynomials of degree less than `k` has degree less than `k`. -/
theorem degree_combination_lt {b : κ → F[X]} {k : ℕ} (hb : ∀ j, (b j).degree < k)
    (m : κ → F) : (combination b m).degree < k := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr ?_)
  exact fun j _ => (degree_smul_le _ _).trans_lt (hb j)

/-- A codeword of an evaluation code whose family has degree less than `k` is a word of the
Reed–Solomon code of dimension `k`. -/
theorem encode_mem_reedSolomon {b : κ → F[X]} {k : ℕ} (hb : ∀ j, (b j).degree < k)
    (x : ι → F) (m : κ → F) : encode b x m ∈ reedSolomon x k :=
  ⟨combination b m, degree_combination_lt hb m, rfl⟩

/-- Independent polynomials have a combination for each message, and no two messages share
one. -/
theorem combination_injective {b : κ → F[X]} (hb : LinearIndependent F b) :
    Function.Injective (combination b) :=
  fun m m' h => funext (Fintype.linearIndependent_iffₛ.mp hb m m' h)

/-- **The encoder is injective**, for a family of independent polynomials of degree less than
`k` at distinct points of which there are `k` or more. -/
theorem encode_injective [Fintype ι] {b : κ → F[X]} {k : ℕ}
    (hind : LinearIndependent F b) (hb : ∀ j, (b j).degree < k) {x : ι → F}
    (hx : Function.Injective x)
    (hk : k ≤ Fintype.card ι) : Function.Injective (encode b x) :=
  fun m m' h => combination_injective hind
    (evaluation_injOn hx hk (degree_combination_lt hb m) (degree_combination_lt hb m') h)

/-- **The code of a basis is the Reed–Solomon code.** With `k` independent polynomials of degree
less than `k`, which are a basis of the polynomials of degree less than `k`, the codewords are
all the words of the Reed–Solomon code of dimension `k`. -/
theorem range_encode_eq {b : κ → F[X]} {k : ℕ} (hind : LinearIndependent F b)
    (hb : ∀ j, (b j).degree < k) (hcard : Fintype.card κ = k) (x : ι → F) :
    Set.range (encode b x) = reedSolomon x k := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (encode_mem_reedSolomon hb x)) ?_
  rintro _ ⟨p, hp, rfl⟩
  -- The family is independent in the space of the polynomials of degree less than `k`, which
  -- has dimension `k`, so it spans that space.
  let family : κ → degreeLT F k := fun j => ⟨b j, mem_degreeLT.mpr (hb j)⟩
  have hfamily : LinearIndependent F family :=
    LinearIndependent.of_comp (degreeLT F k).subtype hind
  have hfinite : FiniteDimensional F (degreeLT F k) := (degreeLTEquiv F k).symm.finiteDimensional
  have hrank : Fintype.card κ = Module.finrank F (degreeLT F k) := by
    rw [hcard, (degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  have hspan := hfamily.span_eq_top_of_card_eq_finrank' hrank
  have hmem : (⟨p, mem_degreeLT.mpr hp⟩ : degreeLT F k) ∈ Submodule.span F (Set.range family) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  refine ⟨m, ?_⟩
  have hp' : combination b m = p := by
    have h := congrArg (degreeLT F k).subtype hm
    simpa [combination, family] using h
  rw [encode, hp']

/-- **Polynomials whose degrees are their indices are independent.** There are `k` of them, of
degree less than `k`, so they are a basis of the polynomials of degree less than `k`. -/
theorem linearIndependent_of_degree_eq {k : ℕ} {b : Fin k → F[X]}
    (h : ∀ j : Fin k, (b j).degree = (j : ℕ)) : LinearIndependent F b := by
  -- Mathlib has the independence for a sequence with a polynomial of every degree: the
  -- family, and the powers of `X` from `k` on.
  let sequence : Polynomial.Sequence F :=
    { elems' := fun i => if hi : i < k then b ⟨i, hi⟩ else X ^ i
      degree_eq' := fun i => by
        by_cases hi : i < k
        · simp only [hi, ↓reduceDIte]
          exact h ⟨i, hi⟩
        · simp [hi] }
  have hcomp : b = (sequence : ℕ → F[X]) ∘ Fin.val := by
    funext j
    show b j = if hi : (j : ℕ) < k then b ⟨j, hi⟩ else X ^ (j : ℕ)
    simp [j.isLt]
  rw [hcomp]
  exact sequence.linearIndependent.comp _ Fin.val_injective

end Encode

end PQZcash.Coding
