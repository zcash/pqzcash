module

public import PQZcash.Hinoki.ZK.KeyOpening
public import PQZcash.Hinoki.ZK.NovelCoins

@[expose] public section

/-!
# The zero suffix: coverage on the message extended by zeros

Under the zero-suffix layout the Rust's message has `2 ^ n` words, of which the first
`16 * 2 ^ lanes₁ * finalWords` are occupied and the rest are zero (`KeyOpening.lean`): blocks of
128 words at 8 lanes of level 1 and of 256 at 16 lanes. The openings of
`KeyOpening.lean` model the occupied prefix only. This file relates the words of the model to
the words of the message through the extension by zeros `extendWords`, and shows what the prefix
model needs from the zero suffix (`notes/s-trailing-zero.md`, section 2.5).

## Results

* `covers_comp_iff`: coverage through a linear map `ι` of the words is coverage of the
  observations composed with `ι`. With `ι = extendWords`: the pads cover the data in the message
  extended by zeros, for observations `A` of the message, exactly when they cover them in the
  model for `A ∘ ι`. The zero suffix is in neither the range of the data nor that of the pads, so it
  needs no cover.
* `covers_comp_of_ker`: if every observation of the message, read on extended words, vanishes
  where the model's observations vanish, coverage in the model gives coverage in the message.
* `mem_range_extendWords_iff`: a message is the extension of words of the model exactly when it is
  zero on the zero suffix. The Rust's prover refuses any other message (`pcs/beep/mod.rs:981-988`).
* `fold_extendWords`: folding commutes with the extension, so the final message of the
  extended words is the model's final message followed by zeros. Its first `finalWords` words
  are what the Rust sends (`pcs/beep/mod.rs:989-991`).
* `typeVal_comp_extendFinal`: for the novel basis, the functional of the final values of a
  tensor point on the whole final domain, read on extended vectors, is the functional of the
  model on `finalWords` coordinates.
* `finalWords_le_domain`: at each production key the occupied blocks fit in the final domain
  `2 ^ (n - 7)`, so `extendWords` maps the model of the key into its message.

## The disclosures

`ZeroSuffixRows.lean` proves that the observations of the message, read on extended words, are
the observations `J` and `Lmap` of `Disclosures.lean` for the model, at the coins read off the
message's, with zero final rows after the model's (`Disclosures.laterRows_comp_extendMsg`). It
uses `fold_extendWords` and the naturality of the maps of a level (`LevelComap.lean`).
`ZeroSuffixHiding.lean` proves hiding of one attempt on the message from the public predicate of
the model. The per-key results of `KeyOpeningHiding.lean`, `KeyOpeningRomPlain.lean` and
`KeyProfilesRom.lean` are stated on the prefix model and not restated on the message.

## What remains a reading

That the Rust's prover commits to the zero extension of the model's words, with the data and the
pads where the model puts them (`compact_mask.rs`), and opens it with the lanes, DEEP counts and
queries of the model. Common `a71b2fe4` implements fixed placement
(`notes/fixed-placement.md`).
-/

namespace PQZcash.Hinoki.ZK

open LinearMap Module Submodule

/-! ## Coverage through a map of the words -/

section Covers

variable {B Data Pads Words' Words Obs Obs' : Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words'] [Module B Words'] [AddCommGroup Words] [Module B Words]
  [AddCommGroup Obs] [Module B Obs] [AddCommGroup Obs'] [Module B Obs']
  {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words'} {P : Pads →ₗ[B] Words'}

/-- **Coverage through a map of the words.** If the data and the pads reach the words through
`ι`, coverage for the observations `A` is coverage before `ι` for `A ∘ ι`. With `ι` the extension
by zeros, words outside the range of `ι` play no part. -/
theorem covers_comp_iff (ι : Words' →ₗ[B] Words) (A : Words →ₗ[B] Obs) :
    Covers ℓ (ι ∘ₗ E) (ι ∘ₗ P) A ↔ Covers ℓ E P (A ∘ₗ ι) :=
  Iff.rfl

/-- Coverage before `ι` for observations `A'` gives coverage after `ι` for observations `A`
that, read through `ι`, vanish wherever `A'` does. This is how coverage in the prefix model
passes to the message extended by zeros. -/
theorem covers_comp_of_ker (ι : Words' →ₗ[B] Words) {A : Words →ₗ[B] Obs}
    {A' : Words' →ₗ[B] Obs'} (h : Covers ℓ E P A') (hker : ∀ w, A' w = 0 → A (ι w) = 0) :
    Covers ℓ (ι ∘ₗ E) (ι ∘ₗ P) A :=
  (covers_comp_iff ι A).2 (h.of_ker_le fun w _ hw => hker w hw)

end Covers

namespace Disclosures

open Level

/-! ## The extension by zeros -/

section Extend

variable {B : Type*} [CommRing B]

/-- The extension of a vector of `m` entries by zeros to `f` entries: entry `i` is the entry `i`
of the vector below `m` and `0` from `m` on. On final vectors it maps the model's final message
to the Rust's final polynomial, whose words from `finalWords` on are zero. -/
def extendFinal {m f : ℕ} : (Fin m → B) →ₗ[B] (Fin f → B) where
  toFun u i := if hi : (i : ℕ) < m then u ⟨i, hi⟩ else 0
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The words of the message of a key whose model is `G`: the tables of `G` on the lane bits of
both levels, of final vectors of `f` entries. With `f = 2 ^ (n - 4 - lanes₁)`, which is
`2 ^ (n - 7)` at 8 lanes of level 1 and `2 ^ (n - 8)` at 16, these are the `2 ^ n` words of the
Rust's message, of which the words of `G` are the prefix. -/
abbrev MsgWords (B : Type*) (G : Geometry) (f : ℕ) := Tab G.lanes₀ (Tab G.lanes₁ (Fin f → B))

/-- The extension by zeros from the words of `G` to those of the message with `f` final words:
every final vector of the table is extended by zeros. With `G.finalWords ≤ f` this is the
inclusion of the occupied prefix into the message. -/
def extendWords (G : Geometry) (f : ℕ) : Words B G →ₗ[B] MsgWords B G f :=
  LinearMap.compLeft (LinearMap.compLeft extendFinal _) _

/-- An entry of the extended words: the entry of the model below `finalWords`, and `0` from
`finalWords` on. Definitional; stated to rewrite with. -/
theorem extendWords_apply {G : Geometry} {f : ℕ} (w : Words B G) (lam : Fin G.lanes₀ → Fin 2)
    (lam' : Fin G.lanes₁ → Fin 2) (i : Fin f) :
    extendWords G f w lam lam' i = if hi : (i : ℕ) < G.finalWords then w lam lam' ⟨i, hi⟩ else 0 :=
  rfl

/-- The extension by zeros loses nothing when `G.finalWords ≤ f`: the model's words are read
back from the first `finalWords` entries of each final vector. -/
theorem extendWords_injective {G : Geometry} {f : ℕ} (h : G.finalWords ≤ f) :
    Function.Injective (extendWords (B := B) G f) := by
  intro v v' hv
  funext lam lam' i
  have := congrFun (congrFun (congrFun hv lam) lam') ⟨i, lt_of_lt_of_le i.2 h⟩
  simpa [extendWords_apply] using this

/-- **A message is the extension of the model's words exactly when it is zero on the zero suffix**:
every entry of every final vector from `finalWords` on is zero. The Rust's prover refuses a
message whose words after the occupied prefix are not zero. -/
theorem mem_range_extendWords_iff {G : Geometry} {f : ℕ} (h : G.finalWords ≤ f)
    (w : MsgWords B G f) :
    w ∈ range (extendWords G f) ↔ ∀ lam lam' (i : Fin f), G.finalWords ≤ i → w lam lam' i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ lam lam' i hi
    simp [extendWords_apply, not_lt.2 hi]
  · intro hw
    refine ⟨fun lam lam' i => w lam lam' ⟨i, lt_of_lt_of_le i.2 h⟩, ?_⟩
    funext lam lam' i
    rw [extendWords_apply]
    split_ifs with hi
    · rfl
    · exact (hw _ _ _ (not_lt.1 hi)).symm

/-- Folding commutes with a linear map applied entry by entry: `foldN` is a combination of the
entries. The step of `fold_extendWords`. -/
theorem foldN_compLeft {M M' : Type*} [AddCommGroup M] [Module B M] [AddCommGroup M']
    [Module B M'] {k : ℕ} (x : Fin k → B) (ψ : M →ₗ[B] M') (v : (Fin k → Fin 2) → M) :
    Fold.foldN x (LinearMap.compLeft ψ _ v) = ψ (Fold.foldN x v) := by
  simp [Fold.foldN_apply, map_sum, map_smul]

/-- **The final message of the extended words is the model's final message followed by
zeros.** Folding the lanes of both levels commutes with `extendWords`, so the Rust's final
polynomial, read on the first `finalWords` words, is the final message of the model. -/
theorem fold_extendWords (G : Geometry) (f : ℕ) (x₀ : Fin G.lanes₀ → B)
    (x₁ : Fin G.lanes₁ → B) (w : Words B G) :
    Fold.foldN x₁ (Fold.foldN x₀ (extendWords G f w)) =
      extendFinal (f := f) (Fold.foldN x₁ (Fold.foldN x₀ w)) := by
  exact (congrArg (Fold.foldN x₁) (foldN_compLeft x₀ (LinearMap.compLeft extendFinal _) w)).trans
    (foldN_compLeft x₁ extendFinal _)

end Extend

/-! ## The novel basis on the extended final vectors -/

section Novel

variable {B : Type*} [Field B] (β : ℕ → B)

/-- **The final functional of the novel basis does not see the zero suffix.** The functional
`typeVal β k f y` of a tensor point on `f` final words, read on a vector extended by zeros from
`m ≤ f` words, is `typeVal β k m y`: the basis polynomial `X_(2^k i)` of each entry does not
depend on the length of the message. -/
theorem typeVal_comp_extendFinal {m f : ℕ} (h : m ≤ f) (k : ℕ) (y : B) :
    NovelCoins.typeVal β k f y ∘ₗ extendFinal = NovelCoins.typeVal β k m y := by
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.comp_apply, NovelCoins.typeVal, LinearMap.coe_mk, AddHom.coe_mk,
    extendFinal]
  have hsub : (Finset.univ.map (Fin.castLEEmb h)) ⊆ (Finset.univ : Finset (Fin f)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hm : ¬ (i : ℕ) < m := fun hlt =>
      hi (Finset.mem_map.2 ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hm]

end Novel

/-! ## The keys of `KeyOpening.lean` -/

/-- **The occupied blocks of each key of `KeyOpening.lean` fit in its final domain**: 266, 294
and 430 of `2 ^ 9` at the three keys of `2 ^ 16` words, 566 of `2 ^ 10` at IronwoodJoinSplit with
five inputs, and 53 of `2 ^ 6` at the key switch. So `extendWords G (2 ^ (n - 7))` maps the model
of each of these keys into its message of `2 ^ n` words. The keys with blocks of 256 words
(`KeyOpeningWide.lean`) are not among them; their final domain is `2 ^ (n - 8)`, and
`keySwitchValidity_finalWords_le_domain` has the fact at the key switch validity. -/
theorem finalWords_le_domain :
    Geometry.joinSplit2.finalWords ≤ 2 ^ (16 - 7) ∧
      Geometry.orchardRecovery.finalWords ≤ 2 ^ (16 - 7) ∧
      Geometry.saplingRecovery.finalWords ≤ 2 ^ (16 - 7) ∧
      Geometry.joinSplit5.finalWords ≤ 2 ^ (17 - 7) ∧
      Geometry.keySwitch.finalWords ≤ 2 ^ (13 - 7) := by
  decide

end Disclosures

end PQZcash.Hinoki.ZK
