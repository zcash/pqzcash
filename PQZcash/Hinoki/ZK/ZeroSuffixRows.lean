module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import PQZcash.Hinoki.ZK.LevelComap
public import PQZcash.Hinoki.ZK.PruneGood
public import PQZcash.Hinoki.ZK.ZeroSuffix

@[expose] public section

/-!
# The disclosures of the message, read on the words extended by zeros

Under the zero-suffix layout the Rust's message has `2 ^ n` words: the occupied prefix of
`16 * 2 ^ lanes₁ * finalWords` words, then zeros (`KeyOpening.lean`). The geometry of the whole
message, `G.withFinal f` with `f = 2 ^ (n - 4 - lanes₁)`, has the lanes, DEEP counts and queries
of the prefix model `G` and `f` final words. At 8 lanes of level 1 the blocks have 128 words and
`f = 2 ^ (n - 7)`; at 16 lanes they have 256 and `f = 2 ^ (n - 8)`. This file shows that what
an opening of the whole message discloses, read on the words of the model extended by zeros
(`extendMsg`, which is `extendWords`), is what the model discloses, with `f - finalWords` final
rows more that are zero.

## The coins

The coins of the message are functionals of final vectors of `f` entries. The coins of the model
are read off them by reading every such functional on vectors extended by zeros
(`Coins.restrict`); the challenges, scalars and directions are kept. The novel basis does not see
the zero suffix (`typeVal_comp_extendFinal`): a tensor point of the novel basis on the message, read
this way, is the model's tensor point at the same challenges. The extended weights of the query
need only agree with the model's on extended words (`hℓ`). The zero extension of the model's
weights does (`comp_truncWords_comp_extendMsg`).

## Results

* `laterRows_comp_extendMsg`: the later disclosures of the message, read on extended words,
  are those of the model at `κ.restrict`, with `f - finalWords` zero rows after the final message.
  The pins are those of the model (`J_comp_extendMsg`).
* `covers_extendMsg_iff`: the pads cover the data in the message extended by zeros, against
  the pins and the later disclosures of the message, exactly when they cover them in the model.
* `coversSPruned_extendMsg`: the public predicate `GoodSPruned` at the coins of the model gives
  coverage in the message.

## What remains a reading

That the Rust's prover's message is the zero extension of the model's words, with the data and
the pads in the prefix where `KeyOpening.dataOf` puts them (`compact_mask.rs`). That the
Rust's extended weights are the model's on the prefix: they sit at the data and the home slots
only (`extend_weights`, `compact_mask.rs:81-95`). That
the Rust's opening of the message has the geometry `G.withFinal f`: the lanes, DEEP counts and
queries of `G`. The Rust sends the first `finalWords` of the `f` final words; the model of the
message discloses all `f`, which on extended words adds zero rows only.
-/

namespace PQZcash.Hinoki.ZK

open LinearMap Module Submodule

namespace Disclosures

open Level

/-- The geometry of the whole message of `G` with `f` final words: the lanes, DEEP counts,
queries and binding points of `G`, and `f` final words. With `f = 2 ^ (n - 4 - lanes₁)` its
words are the `2 ^ n` words of the Rust's message, `MsgWords B G f`. Reducible, so that the words of
`G.withFinal f` are `MsgWords B G f` for rewriting. -/
abbrev Geometry.withFinal (G : Geometry) (f : ℕ) : Geometry :=
  { G with finalWords := f }

/-! ## Lists of rows -/

/-- Listing `f` entries, of which entry `i` is `r i` below `m` and `z` from `m` on, lists the
`m` entries of `r` and then `f - m` copies of `z`. The final rows of the message, read on
extended words, are of this form. -/
theorem map_finRange_dite {α : Type*} {m f : ℕ} (h : m ≤ f) (r : Fin m → α) (z : α) :
    (List.finRange f).map (fun i : Fin f => if hi : (i : ℕ) < m then r ⟨i, hi⟩ else z) =
      (List.finRange m).map r ++ List.replicate (f - m) z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_add, Nat.add_sub_cancel_left,
    ← List.ofFn_const]
  congr 1
  · refine congrArg List.ofFn (funext fun i => ?_)
    simp [i.2]
  · refine congrArg List.ofFn (funext fun j => ?_)
    simp

section Ring

variable {B : Type*} [CommRing B]

/-- Entry `i` of a vector extended by zeros is entry `i` of the vector below `m`, and zero from
`m` on. The final rows of the message, read on extended words. -/
theorem proj_comp_extendFinal {m f : ℕ} (i : Fin f) :
    (LinearMap.proj i : (Fin f → B) →ₗ[B] B) ∘ₗ extendFinal (m := m) =
      if h : (i : ℕ) < m then LinearMap.proj ⟨i, h⟩ else 0 := by
  split_ifs with h <;> exact LinearMap.ext fun u => by simp [extendFinal, h]

/-- The extension by zeros of the messages of level 1: every final vector of the table is
extended by zeros. The words of level 0 are extended by it lane by lane (`extendMsg`). -/
def extendMid (G : Geometry) (f : ℕ) : Mid B G →ₗ[B] Mid B (G.withFinal f) :=
  LinearMap.compLeft extendFinal _

/-- The extension by zeros of the words of the model to the words of the message, typed into the
words of `G.withFinal f`: the messages of level 1 are extended lane by lane. It is `extendWords`
(`extendMsg_eq_extendWords`). -/
def extendMsg (G : Geometry) (f : ℕ) : Words B G →ₗ[B] Words B (G.withFinal f) :=
  LinearMap.compLeft (extendMid G f) _

/-- `extendMsg` is the extension by zeros `extendWords` of `ZeroSuffix.lean`, so the facts proved
there (`mem_range_extendWords_iff`, `fold_extendWords`) hold for it. -/
theorem extendMsg_eq_extendWords {G : Geometry} {f : ℕ} :
    (extendMsg G f : Words B G →ₗ[B] Words B (G.withFinal f)) = extendWords G f :=
  rfl

/-- The first `m` entries of a vector of `f` entries. Left inverse of `extendFinal`. -/
def truncFinal {m f : ℕ} (h : m ≤ f) : (Fin f → B) →ₗ[B] (Fin m → B) :=
  LinearMap.funLeft B B (Fin.castLE h)

/-- The occupied prefix of the message: the first `finalWords` entries of each final vector. -/
def truncWords {G : Geometry} {f : ℕ} (h : G.finalWords ≤ f) :
    Words B (G.withFinal f) →ₗ[B] Words B G :=
  LinearMap.compLeft (LinearMap.compLeft (truncFinal h) _) _

/-- **The zero extension of the weights reads the model's weights on extended words.** A functional
`ℓ'` of the words of the model, extended to the message by reading the occupied prefix only, is `ℓ'`
again on extended words. It is zero on the zero suffix: this is how the Rust's extended weights,
which sit at the data and the home slots only, extend the model's. -/
theorem comp_truncWords_comp_extendMsg {G : Geometry} {f : ℕ} (h : G.finalWords ≤ f)
    (ℓ' : Dual B (Words B G)) : (ℓ' ∘ₗ truncWords h) ∘ₗ extendMsg G f = ℓ' := by
  refine LinearMap.ext fun w =>
    congrArg ℓ' (funext fun lam => funext fun lam' => funext fun i => ?_)
  simp [truncWords, truncFinal, extendMsg, extendMid, extendFinal, i.2]

end Ring

section Field

variable {B : Type*} [Field B] {G : Geometry} {f : ℕ}

/-- An opened lane of a message of level 1, read on extended messages, is the lane opened by the
column read on extended vectors. -/
theorem openColumn_comp_extendMid (ρ : Dual B (Final B (G.withFinal f)))
    (lam : Fin G.lanes₁ → Fin 2) :
    openColumn ρ lam ∘ₗ extendMid G f = openColumn (ρ ∘ₗ extendFinal) lam :=
  openColumn_comp _ _ _

/-- The coins of the model, read off the coins `κ` of the message: every functional of final
vectors is read on vectors extended by zeros; the challenges, scalars and directions are those
of `κ`. -/
def Coins.restrict (κ : Coins B (G.withFinal f)) : Coins B G where
  pinScale := κ.pinScale
  pinCoeff := κ.pinCoeff
  pinDir := κ.pinDir
  pinMid i := ((κ.pinMid i).1, (κ.pinMid i).2 ∘ₗ extendFinal)
  x₀ := κ.x₀
  scale₀ := κ.scale₀
  coeff₀ := κ.coeff₀
  dir₀ := κ.dir₀
  mid₀ k m := ((κ.mid₀ k m).1, (κ.mid₀ k m).2 ∘ₗ extendFinal)
  switchScale := κ.switchScale
  switchCoeff := κ.switchCoeff
  switchPin i := ((κ.switchPin i).1, (κ.switchPin i).2 ∘ₗ extendFinal)
  columnCoeff := κ.columnCoeff
  column₀ a := ((κ.column₀ a).1, (κ.column₀ a).2 ∘ₗ extendFinal)
  level₁ := κ.level₁.comap extendFinal
  column₁ a := κ.column₁ a ∘ₗ extendFinal

variable (κ : Coins B (G.withFinal f))

/-- A tensor point on the messages of level 1 of the message, read on extended messages, is the
point whose functional of the final values is read on extended vectors. -/
theorem evalPt_comp_extendMid (p : Point B (Final B (G.withFinal f)) G.lanes₁) :
    evalPt p ∘ₗ extendMid G f = evalPt ((p.1, p.2 ∘ₗ extendFinal) : Point B (Final B G) G.lanes₁) :=
  evalPt_comp extendFinal p

/-- The coins of level 0 of the model are those of the message, read on extended messages of
level 1. -/
theorem level₀_restrict : level₀ κ.restrict = (level₀ κ).comap (extendMid G f) := by
  simp only [level₀, Coins.restrict, Level.Coins.comap]
  congr 1
  funext k m
  exact (evalPt_comp_extendMid (κ.mid₀ k m)).symm

/-- A pin of the message, read on extended words, is the pin of the model. -/
theorem pinRow_comp_extendMsg (i : Fin G.pins) :
    pinRow κ i ∘ₗ extendMsg G f = pinRow κ.restrict i := by
  rw [extendMsg, pinRow, tens_comp, evalPt_comp_extendMid]
  rfl

/-- **The pins of the message, read on extended words, are the pins of the model.** -/
theorem J_comp_extendMsg : J κ ∘ₗ extendMsg G f = J κ.restrict :=
  LinearMap.ext fun w => funext fun i => LinearMap.congr_fun (pinRow_comp_extendMsg κ i) w

/-- The folds of level 0 commute with the extension: the message of level 1 of extended words
is the extended message of level 1. -/
theorem fold₀_comp_extendMsg :
    fold₀ κ ∘ₗ extendMsg G f = extendMid G f ∘ₗ fold₀ κ.restrict :=
  LinearMap.ext fun w => foldN_compLeft κ.x₀ (extendMid G f) w

/-- The folds of level 1 commute with the extension: the final message of an extended message
of level 1 is the extended final message. -/
theorem fold₁_comp_extendMid : fold₁ κ ∘ₗ extendMid G f = extendFinal ∘ₗ fold₁ κ.restrict :=
  LinearMap.ext fun u => foldN_compLeft κ.level₁.x extendFinal u

variable {ℓ'' : Dual B (Words B (G.withFinal f))} {ℓ' : Dual B (Words B G)}

/-- The weights before the first round, read on extended words, are those of the model, when
the extended weights of the query read on extended words are the model's (`hℓ`). -/
theorem weight₀_comp_extendMsg (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') :
    weight₀ κ ℓ'' ∘ₗ extendMsg G f = weight₀ κ.restrict ℓ' := by
  subst hℓ
  refine LinearMap.ext fun w => ?_
  simp only [weight₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    ← pinRow_comp_extendMsg κ, LinearMap.comp_apply]
  rfl

/-- The weights before the first round of level 1, read on extended messages of level 1, are
those of the model. -/
theorem weight₁_comp_extendMid (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') :
    weight₁ κ ℓ'' ∘ₗ extendMid G f = weight₁ κ.restrict ℓ' := by
  have hend : endWeight (level₀ κ.restrict) (weight₀ κ.restrict ℓ') =
      endWeight (level₀ κ) (weight₀ κ ℓ'') ∘ₗ extendMid G f := by
    rw [level₀_restrict, ← weight₀_comp_extendMsg κ hℓ]
    exact endWeight_comap _ _ _
  refine LinearMap.ext fun u => ?_
  have hs : ∀ i, evalPt (κ.restrict.switchPin i) = evalPt (κ.switchPin i) ∘ₗ extendMid G f :=
    fun i => (evalPt_comp_extendMid (κ.switchPin i)).symm
  have hr : ∀ a, evalPt (κ.restrict.column₀ a) = evalPt (κ.column₀ a) ∘ₗ extendMid G f :=
    fun a => (evalPt_comp_extendMid (κ.column₀ a)).symm
  simp only [weight₁, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, hend, hs, hr]
  rfl

/-! ## The six parts of the later disclosures -/

/-- The rounds of level 0 of the message, read on extended words, are those of the model. -/
theorem foldRows₀_comp_extendMsg (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') :
    (foldRows (level₀ κ) (weight₀ κ ℓ'')).map (· ∘ₗ extendMsg G f) =
      foldRows (level₀ κ.restrict) (weight₀ κ.restrict ℓ') := by
  rw [level₀_restrict, ← weight₀_comp_extendMsg κ hℓ]
  exact foldRows_comap _ _ _

/-- The values at the binding points of the switch, read on extended words, are the model's. -/
theorem switchRows_comp_extendMsg :
    (switchRows κ).map (· ∘ₗ extendMsg G f) = switchRows κ.restrict := by
  simp only [switchRows, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  exact LinearMap.ext fun w =>
    (congrArg (evalPt (κ.switchPin i)) (LinearMap.congr_fun (fold₀_comp_extendMsg κ) w)).trans
      (LinearMap.congr_fun (evalPt_comp_extendMid (κ.switchPin i)) _)

/-- The opened columns of level 0, read on extended words, are the model's. -/
theorem openColumns₀_comp_extendMsg :
    (openColumns₀ κ).map (· ∘ₗ extendMsg G f) = openColumns₀ κ.restrict := by
  simp only [openColumns₀, List.map_flatMap, List.map_map]
  congr 1
  funext a
  refine List.map_congr_left fun lam _ => ?_
  simp only [Function.comp_apply, extendMsg, openColumn_comp, evalPt_comp_extendMid]
  rfl

/-- The rounds of level 1 of the message, read on extended words, are those of the model. -/
theorem foldRows₁_comp_extendMsg (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') :
    ((foldRows κ.level₁ (weight₁ κ ℓ'')).map (· ∘ₗ fold₀ κ)).map (· ∘ₗ extendMsg G f) =
      (foldRows κ.restrict.level₁ (weight₁ κ.restrict ℓ')).map (· ∘ₗ fold₀ κ.restrict) := by
  have h1 : (foldRows κ.level₁ (weight₁ κ ℓ'')).map (· ∘ₗ extendMid G f) =
      foldRows κ.restrict.level₁ (weight₁ κ.restrict ℓ') := by
    rw [← weight₁_comp_extendMid κ hℓ]
    exact foldRows_comap _ _ _
  rw [← h1, List.map_map, List.map_map]
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply, LinearMap.comp_assoc, fold₀_comp_extendMsg]

/-- **The final rows of the message, read on extended words**, are the final rows of the model,
then `f - finalWords` zero rows: the final message of extended words is the model's followed by
zeros (`fold_extendWords`). -/
theorem finalRows_comp_extendMsg (hf : G.finalWords ≤ f) :
    (finalRows κ).map (· ∘ₗ extendMsg G f) =
      finalRows κ.restrict ++ List.replicate (f - G.finalWords) 0 := by
  have hrow : ∀ i : Fin f,
      ((LinearMap.proj i : Final B (G.withFinal f) →ₗ[B] B) ∘ₗ fold₁ κ ∘ₗ fold₀ κ) ∘ₗ
          extendMsg G f =
        if h : (i : ℕ) < G.finalWords then
          (LinearMap.proj (⟨i, h⟩ : Fin G.finalWords) : Final B G →ₗ[B] B) ∘ₗ
            fold₁ κ.restrict ∘ₗ fold₀ κ.restrict
        else 0 := by
    intro i
    have e1 : ((LinearMap.proj i : Final B (G.withFinal f) →ₗ[B] B) ∘ₗ fold₁ κ ∘ₗ fold₀ κ) ∘ₗ
        extendMsg G f = ((LinearMap.proj i : (Fin f → B) →ₗ[B] B) ∘ₗ extendFinal) ∘ₗ
          fold₁ κ.restrict ∘ₗ fold₀ κ.restrict :=
      LinearMap.ext fun w =>
        congrArg (fun u : Fin f → B => u i) (fold_extendWords G f κ.x₀ κ.level₁.x w)
    rw [e1, proj_comp_extendFinal]
    split_ifs <;> simp
  rw [finalRows, List.map_map]
  refine (List.map_congr_left fun i _ => hrow i).trans ?_
  exact map_finRange_dite hf
    (fun j => (LinearMap.proj j : Final B G →ₗ[B] B) ∘ₗ fold₁ κ.restrict ∘ₗ fold₀ κ.restrict) 0

/-- The opened columns of level 1, read on extended words, are the model's. The omitted lane is the
same: it depends on the fold challenges only. -/
theorem openColumns₁_comp_extendMsg :
    (openColumns₁ κ).map (· ∘ₗ extendMsg G f) = openColumns₁ κ.restrict := by
  simp only [openColumns₁, List.map_flatMap, List.map_map]
  congr 1
  funext a
  refine List.map_congr_left fun lam _ => ?_
  exact LinearMap.ext fun w =>
    (congrArg (openColumn (κ.column₁ a) lam) (LinearMap.congr_fun (fold₀_comp_extendMsg κ) w)).trans
      (LinearMap.congr_fun (openColumn_comp_extendMid (κ.column₁ a) lam) _)

/-- **The later disclosures of the message, read on extended words, are the model's, with zero
final rows.** For the coins `κ` of the message and extended weights `ℓ''` that read as the
model's `ℓ'` on extended words, every later disclosure of the message, read on the words of the
model extended by zeros, is the disclosure of the model at `κ.restrict` in the same place, and the
`f - finalWords` final rows after the model's are zero. -/
theorem laterRows_comp_extendMsg (hf : G.finalWords ≤ f) (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') :
    (laterRows κ ℓ'').map (· ∘ₗ extendMsg G f) =
      foldRows (level₀ κ.restrict) (weight₀ κ.restrict ℓ') ++ switchRows κ.restrict ++
        openColumns₀ κ.restrict ++
        (foldRows κ.restrict.level₁ (weight₁ κ.restrict ℓ')).map (· ∘ₗ fold₀ κ.restrict) ++
        (finalRows κ.restrict ++ List.replicate (f - G.finalWords) 0) ++
          openColumns₁ κ.restrict := by
  rw [laterRows]
  simp only [List.map_append]
  rw [foldRows₀_comp_extendMsg κ hℓ, switchRows_comp_extendMsg, openColumns₀_comp_extendMsg,
    foldRows₁_comp_extendMsg κ hℓ, finalRows_comp_extendMsg κ hf, openColumns₁_comp_extendMsg]

/-! ## Coverage -/

/-- The later disclosures vanish on a word exactly when each row does. -/
theorem Lmap_eq_zero_iff {G : Geometry} (κ : Coins B G) (ℓ' : Dual B (Words B G))
    (w : Words B G) : Lmap κ ℓ' w = 0 ↔ ∀ φ ∈ laterRows κ ℓ', φ w = 0 := by
  constructor
  · intro h φ hφ
    obtain ⟨i, rfl⟩ := List.get_of_mem hφ
    have e : (i.cast (length_laterRows κ ℓ')).cast (length_laterRows κ ℓ').symm = i := Fin.ext rfl
    have h0 := congrFun h (i.cast (length_laterRows κ ℓ'))
    change (laterRows κ ℓ').get ((i.cast (length_laterRows κ ℓ')).cast
      (length_laterRows κ ℓ').symm) w = 0 at h0
    rwa [e] at h0
  · intro h
    funext i
    exact h _ (List.get_mem _ _)

/-- The later disclosures of the message vanish on an extended word exactly when those of the
model vanish on the word: the extra rows are zero. -/
theorem Lmap_extendMsg_eq_zero_iff (hf : G.finalWords ≤ f)
    (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') (w : Words B G) :
    Lmap κ ℓ'' (extendMsg G f w) = 0 ↔ Lmap κ.restrict ℓ' w = 0 := by
  have h1 : (∀ φ ∈ laterRows κ ℓ'', φ (extendMsg G f w) = 0) ↔
      ∀ ψ ∈ (laterRows κ ℓ'').map (· ∘ₗ extendMsg G f), ψ w = 0 := by
    simp only [List.forall_mem_map, LinearMap.comp_apply]
  rw [Lmap_eq_zero_iff, Lmap_eq_zero_iff, h1, laterRows_comp_extendMsg κ hf hℓ]
  constructor
  · intro h φ hφ
    apply h
    simp only [laterRows, List.mem_append] at hφ ⊢
    tauto
  · intro h ψ hψ
    simp only [List.mem_append, List.mem_replicate] at hψ
    rcases hψ with ((((hψ | hψ) | hψ) | hψ) | (hψ | ⟨_, rfl⟩)) | hψ
    all_goals first
      | rfl
      | exact h ψ (by simp only [laterRows, List.mem_append]; tauto)

/-- **Coverage in the message is coverage in the model.** Let the data and the pads sit in the
words of the model, and reach the message through the extension by zeros. Against the pins and
the later disclosures of the message at the coins `κ`, the pads cover the data exactly when they
cover them against those of the model at `κ.restrict`. `hℓ`: the extended weights of the query
read as the model's on extended words. -/
theorem covers_extendMsg_iff {Data Pads : Type*} [AddCommGroup Data] [Module B Data]
    [AddCommGroup Pads] [Module B Pads] {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words B G}
    {P : Pads →ₗ[B] Words B G} (hf : G.finalWords ≤ f) (hℓ : ℓ'' ∘ₗ extendMsg G f = ℓ') :
    Covers ℓ (extendMsg G f ∘ₗ E) (extendMsg G f ∘ₗ P) ((J κ).prod (Lmap κ ℓ'')) ↔
      Covers ℓ E P ((J κ.restrict).prod (Lmap κ.restrict ℓ')) := by
  have hker : ∀ w, ((J κ).prod (Lmap κ ℓ'') ∘ₗ extendMsg G f) w = 0 ↔
      (J κ.restrict).prod (Lmap κ.restrict ℓ') w = 0 := by
    intro w
    change (J κ (extendMsg G f w), Lmap κ ℓ'' (extendMsg G f w)) = 0 ↔
      (J κ.restrict w, Lmap κ.restrict ℓ' w) = 0
    rw [Prod.mk_eq_zero, Prod.mk_eq_zero, Lmap_extendMsg_eq_zero_iff κ hf hℓ,
      ← LinearMap.comp_apply (J κ), J_comp_extendMsg]
  rw [covers_comp_iff]
  exact ⟨fun h => h.of_ker_le fun w _ hw => (hker w).1 hw,
    fun h => h.of_ker_le fun w _ hw => (hker w).2 hw⟩

/-- **Coverage of the message from the public predicate of the model.** If `GoodSPruned` holds
for the placement `S`, the coins of the model `κ.restrict` and the extended weights of `ℓ`, then
in the message extended by zeros the pads cover the data against the pins and the later
disclosures of the message at `κ`. `hℓ`: the extended weights `ℓ''` of the message read as
`D.extend ℓ` on extended words; `comp_truncWords_comp_extendMsg` gives such weights. -/
theorem coversSPruned_extendMsg [CharP B 2] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : LayoutS.Placement G} (D : LayoutS.DataLayout S ι) (ℓ : Dual B (ι → B))
    (hf : G.finalWords ≤ f) (hℓ : ℓ'' ∘ₗ extendMsg G f = D.extend ℓ)
    (h : Prune.GoodSPruned S κ.restrict (D.extend ℓ)) :
    Covers ℓ (extendMsg G f ∘ₗ D.E) (extendMsg G f ∘ₗ LayoutS.P S)
      ((J κ).prod (Lmap κ ℓ'')) :=
  (covers_extendMsg_iff κ hf hℓ).2 (Prune.coversSPruned D κ.restrict ℓ h)

end Field

end Disclosures

end PQZcash.Hinoki.ZK
