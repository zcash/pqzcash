module

public import PQZcash.Hinoki.ZK.Blake2sTranscript
public import PQZcash.Hinoki.ZK.ROM
public import PQZcash.Hinoki.ZK.Trees

@[expose] public section

/-!
# The root of a tree over fresh leaf digests is hard to guess

A Fiat–Shamir simulator programs the transcript oracle at inputs that contain the commitment
root. That fails if the observer asked such an input before the proof existed. This file bounds
the chance, for the Merkle tree `merkleLevels` of `Trees.lean` over uniform leaf digests, which is
the tree of the delayed commitment.

## The setting

The observer's first phase leaves a cache `L`. Then `2 ^ h` leaf digests are drawn uniformly and
`merkleLevels` hashes them up with the node oracle, on the same cache. `treeRoot` reads the root.

## What is proved

* `leafInputs_bad_prob_le`: uniform salts give distinct salted inputs outside a fixed cache, up to
  `(m * c + C(m, 2)) / |Salt|` for `m` leaves and `c` cached entries of the leaf oracle. It is the
  first two cases of `delayedTail_bad_prob_le`, without an observer.
* `merkleRoot_guess_le`: the root equals any fixed digest with probability at most
  `rootGuess h c = 1 / 2 ^ 256 + rootGuessNum h c / 2 ^ 512`, where `c` counts the node-oracle
  entries of `L`. `rootGuess_le` gives the closed form `1 / 2 ^ 256 + 2 ^ h * (c + 2 ^ h) / 2 ^ 512`.
* `sampleQuery_root_injective`: a sample query of a transcript that absorbed the root determines
  the root. This is what "contains the root" means below.

## The two terms of `rootGuess`

* `1 / 2 ^ 256`: the root is a fresh answer of the node oracle, or for `h = 0` the one leaf digest.
* `rootGuessNum h c / 2 ^ 512`: some node input was in the cache already, so that its answer is
  not fresh. A node input is a pair of uniform digests. At the level with `2 ^ k` pairs, each pair
  is counted against each cached entry, and against each earlier pair of its level. The cache
  grows by `2 ^ k` entries for the next level.

## Contains the root

An input contains the root when the input determines it: the map from the root to the input is
injective. No decoder of transcript bytes is needed. For Hinoki's transcripts this follows from
`Transcript.sampleQuery_inj`.

## What is not here

A transcript input that holds an earlier challenge instead of the root is handled in
`FiatShamir.lean`. The tree has exactly `2 ^ h` leaves, as in `Trees.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Uniform salts against a fixed cache -/

section Salts

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  {ℓ : ι} {Salt Row : Type} [Fintype Salt] [Nonempty Salt] {m : ℕ}

/-- **Uniform salts give distinct fresh leaf inputs.** For a fixed cache `L` with at most `c`
entries of the leaf oracle, two salted columns coincide or one is in `L` with probability at most
`(m * c + C(m, 2)) / |Salt|`. This is `delayedTail_bad_prob_le` for an observer that does
nothing. -/
theorem leafInputs_bad_prob_le (enc : Salt → Row → spec.domain ℓ)
    (henc : ∀ row, Function.Injective fun a => enc a row) (rows : Fin m → Row) {L : spec.Log}
    {c : ℕ} (hL : L.count ℓ ≤ c) :
    (uniform (Fin m → Salt)).toOuterMeasure
        {s | ¬(Function.Injective (leafInputs enc rows s) ∧
          ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ L.keys)} ≤
      ((m * c + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  have h := delayedTail_bad_prob_le (β := Unit) (Aux' := Unit) enc henc
    (post := fun _ _ => (MultiOracleComp.pure () : MultiOracleComp spec Unit))
    (q₃ := fun _ => 0) (fun _ _ => .pure _ _) rows (fun _ => Classical.arbitrary _) ∅ () hL
  refine le_trans ?_ (h.trans_eq (by simp))
  rw [← expect_indicator, ← expect_indicator, expect_bind]
  refine expect_mono fun s _ => ?_
  rw [expect_map]
  by_cases hs : s ∈ {s | ¬(Function.Injective (leafInputs enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ L.keys)}
  · rw [Set.indicator_of_mem hs]
    refine one_le_expect fun res _ => ?_
    rw [Set.indicator_of_mem]
    exact bad_of_start enc hs ∅ [] res
  · rw [Set.indicator_of_notMem hs]
    exact zero_le

/-- One entry of a uniform tuple is in a fixed set `K` with probability at most `|K| / |Salt|`. -/
theorem uniform_coord_prob_le (j : Fin m) (K : Set Salt) :
    (uniform (Fin m → Salt)).toOuterMeasure {s | s j ∈ K} ≤ K.ncard / Fintype.card Salt := by
  have h := coord_prob_le j (fun _ : Fin m → Salt => PMF.pure ()) (fun _ _ => K) K.ncard
    (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl)
  refine le_trans (le_of_eq ?_) h
  rw [← expect_indicator, ← expect_indicator, expect_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [expect_map, expect_pure]
  rfl

end Salts

/-! ## Pairs of neighbours

A level of `2 ^ (h + 1)` digests is hashed as `2 ^ h` pairs. A uniform level is a uniform tuple of
pairs, so the pairs play the part of the salts in `leafInputs_bad_prob_le`. -/

/-- A tuple of `2 ^ (h + 1)` values as `2 ^ h` pairs of neighbours: pair `j` holds the values at
`2 * j` and `2 * j + 1`. -/
def pairEquiv (α : Type) (h : ℕ) : (Fin (2 ^ (h + 1)) → α) ≃ (Fin (2 ^ h) → α × α) where
  toFun d j := (d ⟨2 * j, by have := j.isLt; omega⟩, d ⟨2 * j + 1, by have := j.isLt; omega⟩)
  invFun s i :=
    if i.val % 2 = 0 then (s ⟨i / 2, by have := i.isLt; omega⟩).1
    else (s ⟨i / 2, by have := i.isLt; omega⟩).2
  left_inv d := by
    funext i
    by_cases hi : i.val % 2 = 0
    · simp only [hi, ↓reduceIte]
      exact congrArg d (Fin.ext (by dsimp only; omega))
    · simp only [hi, ↓reduceIte]
      exact congrArg d (Fin.ext (by dsimp only; omega))
  right_inv s := by
    funext j
    have h0 : (2 * j.val) % 2 = 0 := by omega
    have h1 : ¬(2 * j.val + 1) % 2 = 0 := by omega
    have e0 : (⟨2 * j.val / 2, by have := j.isLt; omega⟩ : Fin (2 ^ h)) = j :=
      Fin.ext (by dsimp only; omega)
    have e1 : (⟨(2 * j.val + 1) / 2, by have := j.isLt; omega⟩ : Fin (2 ^ h)) = j :=
      Fin.ext (by dsimp only; omega)
    simp only [h0, h1, ↓reduceIte, e0, e1]

/-- What `Merkle.Parent.hash` hashes for a pair of children: the two digests. -/
def nodeBytes (p : Digest × Digest) (_ : Unit) : blake2s.domain .merkleNode :=
  p.1.toList ++ p.2.toList

/-- The two digests of a node input are determined by it, because a digest has a fixed length. -/
theorem nodeBytes_injective (u : Unit) : Function.Injective fun p => nodeBytes p u := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  exact Prod.ext (Vector.toList_inj.mp h₁) (Vector.toList_inj.mp h₂)

/-- The number of pairs of digests. -/
theorem card_digest_pair : (Fintype.card (Digest × Digest) : ℝ≥0∞) = 2 ^ 512 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_digest, ← pow_add]

/-! ## The root -/

/-- The root of a tree given by its levels, leaves first: the one digest of the last level. -/
def treeRoot (levels : List (List Digest)) : Digest :=
  (levels.getLast?.bind List.head?).getD default

/-- The numerator of the second term of `rootGuess`. A tree of height `h + 1` on a cache with `c`
node entries hashes `2 ^ h` pairs: each is counted against the `c` entries and against the earlier
pairs. The tree above them starts from a cache with `2 ^ h` more entries. -/
def rootGuessNum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, c => 2 ^ h * c + (2 ^ h).choose 2 + rootGuessNum h (c + 2 ^ h)

/-- The bound on the probability that the root of a tree of height `h` over uniform leaf digests
equals a fixed digest, on a cache with `c` entries of the node oracle. The module docstring says
what the two terms count. -/
noncomputable def rootGuess (h c : ℕ) : ℝ≥0∞ := 1 / 2 ^ 256 + (rootGuessNum h c : ℝ≥0∞) / 2 ^ 512

/-- A closed form above `rootGuessNum`. -/
theorem rootGuessNum_le (h c : ℕ) : rootGuessNum h c ≤ 2 ^ h * (c + 2 ^ h) := by
  induction h generalizing c with
  | zero => simp [rootGuessNum]
  | succ h ih =>
    have hchoose : (2 ^ h).choose 2 ≤ 2 ^ h * 2 ^ h := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h₁ := ih (c + 2 ^ h)
    have h₂ : 2 ^ h * (c + 2 ^ h + 2 ^ h) = 2 ^ h * c + 2 ^ h * 2 ^ h + 2 ^ h * 2 ^ h := by ring
    have h₃ : 2 ^ (h + 1) * (c + 2 ^ (h + 1)) = 2 * (2 ^ h * c) + 4 * (2 ^ h * 2 ^ h) := by ring
    rw [rootGuessNum, h₃]
    omega

/-- **A closed form above `rootGuess`.** At height `h` with `c` cached node entries the bound is
at most `1 / 2 ^ 256 + 2 ^ h * (c + 2 ^ h) / 2 ^ 512`. -/
theorem rootGuess_le (h c : ℕ) :
    rootGuess h c ≤ 1 / 2 ^ 256 + ((2 ^ h * (c + 2 ^ h) : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  rw [rootGuess]
  gcongr
  exact rootGuessNum_le h c

/-- More cached entries give a larger bound. -/
theorem rootGuessNum_mono (h : ℕ) {c c' : ℕ} (hc : c ≤ c') :
    rootGuessNum h c ≤ rootGuessNum h c' := by
  induction h generalizing c c' with
  | zero => exact le_rfl
  | succ h ih =>
    rw [rootGuessNum, rootGuessNum]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)
      (ih (Nat.add_le_add_right hc _))

/-- The levels that `merkleLevels` returns are never empty. -/
theorem merkleLevels_ne_nil (h : ℕ) (d : Fin (2 ^ h) → Digest) (L : blake2s.Log)
    {y : List (List Digest) × blake2s.Log} (hy : y ∈ ((merkleLevels h d).runRandom L).support) :
    y.1 ≠ [] := by
  cases h with
  | zero =>
    rw [merkleLevels] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact List.cons_ne_nil _ _
  | succ h =>
    rw [merkleLevels, runRandom_bind] at hy
    obtain ⟨z, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    rw [runRandom_bind] at hy
    obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact List.cons_ne_nil _ _

/-- The root of a tree does not change when a level is added below. -/
theorem treeRoot_cons (level : List Digest) {levels : List (List Digest)} (h : levels ≠ []) :
    treeRoot (level :: levels) = treeRoot levels := by
  cases levels with
  | nil => exact absurd rfl h
  | cons a rest => rw [treeRoot, treeRoot, List.getLast?_cons_cons]

/-- **The root over uniform leaf digests is hard to guess.** Draw `2 ^ h` leaf digests uniformly
and hash them up with `merkleLevels` on a cache with at most `c` entries of the node oracle. Then
the root equals a fixed digest `r₀` with probability at most `rootGuess h c`.

The cache `L d` may depend on the digests through its answers, but not through its inputs
(`hkeys`). The induction needs this: after one level the cache holds the answers of that level,
which are the digests of the next. Stepped through in the body. -/
theorem merkleRoot_guess_le (h : ℕ) (L : (Fin (2 ^ h) → Digest) → blake2s.Log) (c : ℕ)
    (hkeys : ∀ d d', (L d).keys = (L d').keys) (hc : ∀ d, (L d).count .merkleNode ≤ c)
    (r₀ : Digest) :
    ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
        (merkleLevels h d).runRandom (L d)).toOuterMeasure {y | treeRoot y.1 = r₀} ≤
      rootGuess h c := by
  induction h generalizing c with
  | zero =>
    -- One leaf: the root is that digest, which is uniform.
    have hroot (d : Fin (2 ^ 0) → Digest) : treeRoot [List.ofFn d] = d 0 := rfl
    rw [← expect_indicator, expect_bind]
    calc _ = (uniform (Fin (2 ^ 0) → Digest)).toOuterMeasure {d | d 0 ∈ ({r₀} : Set Digest)} := by
          rw [← expect_indicator]
          refine congrArg _ (funext fun d => ?_)
          rw [merkleLevels, runRandom, expect_pure]
          simp only [Set.indicator, Set.mem_ofPred_eq, hroot d, Set.mem_singleton_iff]
      _ ≤ (({r₀} : Set Digest).ncard : ℝ≥0∞) / Fintype.card Digest := uniform_coord_prob_le _ _
      _ ≤ rootGuess 0 c := by
          rw [Set.ncard_singleton, card_digest, rootGuess, Nat.cast_one]
          exact le_self_add
  | succ h ih =>
    -- The pairs of the lowest level, as salted inputs of the node oracle with a trivial row.
    let pairs (d : Fin (2 ^ (h + 1)) → Digest) : Fin (2 ^ h) → blake2s.domain .merkleNode :=
      leafInputs (spec := blake2s) (ℓ := .merkleNode) nodeBytes (fun _ => ()) (pairEquiv Digest h d)
    -- A good tuple has distinct pairs that are new to the cache.
    let Good : Set (Fin (2 ^ (h + 1)) → Digest) := {d | Function.Injective (pairs d) ∧
      ∀ j, (⟨.merkleNode, pairs d j⟩ : blake2s.Query) ∉ (L d).keys}
    -- A tuple is rarely not good.
    have hbad : (uniform (Fin (2 ^ (h + 1)) → Digest)).toOuterMeasure Goodᶜ ≤
        ((2 ^ h * c + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
      have hpre : Goodᶜ = pairEquiv Digest h ⁻¹' {s | ¬(Function.Injective
          (leafInputs (spec := blake2s) (ℓ := .merkleNode) nodeBytes (fun _ => ()) s) ∧
          ∀ j, (⟨.merkleNode, leafInputs (spec := blake2s) (ℓ := .merkleNode) nodeBytes
            (fun _ => ()) s j⟩ : blake2s.Query) ∉ (L default).keys)} := by
        ext d
        simp only [Good, pairs, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage,
          hkeys d default]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, map_uniform_equiv, ← card_digest_pair]
      exact leafInputs_bad_prob_le nodeBytes nodeBytes_injective _ (hc default)
    -- On a good tuple the pairs get fresh uniform answers, and the tree above them is one of
    -- height `h` on a cache with `2 ^ h` more entries.
    have hgood (d : Fin (2 ^ (h + 1)) → Digest) (hd : d ∈ Good) :
        expect ((merkleLevels (h + 1) d).runRandom (L d))
          ({y | treeRoot y.1 = r₀}.indicator fun _ => 1) ≤ rootGuess h (c + 2 ^ h) := by
      let L' (up : Fin (2 ^ h) → Digest) : blake2s.Log :=
        entriesAt (spec := blake2s) .merkleNode (List.finRange (2 ^ h)).reverse (pairs d) up ++ L d
      have hih := ih L' (c + 2 ^ h)
        (fun up up' => by
          simp only [L', List.keys_append]
          exact congrArg (· ++ _)
            ((keys_entriesAt (spec := blake2s) .merkleNode _ (pairs d) up).trans
              (keys_entriesAt (spec := blake2s) .merkleNode _ (pairs d) up').symm))
        (fun up => by
          have h₁ : OracleSpec.Log.count (L' up) .merkleNode =
              OracleSpec.Log.count (entriesAt (spec := blake2s) .merkleNode
                (List.finRange (2 ^ h)).reverse (pairs d) up) .merkleNode +
              OracleSpec.Log.count (L d) .merkleNode := by
            simp [L', OracleSpec.Log.count, List.countP_append]
          have h₂ : OracleSpec.Log.count (entriesAt (spec := blake2s) .merkleNode
              (List.finRange (2 ^ h)).reverse (pairs d) up) .merkleNode ≤ 2 ^ h := by
            refine (List.countP_le_length (p := _)).trans (le_of_eq ?_)
            simp [entriesAt]
          have := hc d
          omega)
      rw [← expect_indicator, expect_bind] at hih
      refine le_trans ?_ hih
      rw [merkleLevels]
      change expect
        ((askAll (spec := blake2s) .merkleNode (2 ^ h) (pairs d) >>= _).runRandom _) _ ≤ _
      rw [runRandom_bind, runRandom_askAll _ _ _ _ hd.1 fun j =>
        List.dlookup_eq_none.mpr (hd.2 j), PMF.bind_map, expect_bind]
      refine expect_mono fun up _ => ?_
      rw [Function.comp_apply, runRandom_bind, expect_bind]
      refine expect_mono fun z hz => ?_
      rw [runRandom, expect_pure]
      refine indicator_one_le_indicator_one fun hroot => ?_
      rwa [Set.mem_ofPred_eq, treeRoot_cons _ (merkleLevels_ne_nil _ _ _ hz)] at hroot
    rw [← expect_indicator, expect_bind]
    calc _ ≤ expect (uniform (Fin (2 ^ (h + 1)) → Digest)) fun d =>
          Goodᶜ.indicator (fun _ => 1) d + rootGuess h (c + 2 ^ h) := by
          refine expect_mono fun d _ => ?_
          by_cases hd : d ∈ Good
          · exact (hgood d hd).trans le_add_self
          · rw [Set.indicator_of_mem (Set.mem_compl hd)]
            exact (expect_le_one fun y _ => indicator_one_le_one _ y).trans le_self_add
      _ = (uniform (Fin (2 ^ (h + 1)) → Digest)).toOuterMeasure Goodᶜ +
          rootGuess h (c + 2 ^ h) := by rw [expect_add, expect_indicator, expect_const]
      _ ≤ ((2 ^ h * c + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 + rootGuess h (c + 2 ^ h) :=
          add_le_add hbad le_rfl
      _ = rootGuess (h + 1) c := by
          rw [rootGuess, rootGuess, rootGuessNum]
          simp only [div_eq_mul_inv]
          push_cast
          ring

/-! ## Transcript inputs that contain the root -/

/-- **A sample query determines an absorbed root.** If every transcript `t r` is valid and has the
root `r` as its absorbed message number `k`, the query that samples `n` bytes from `t r` determines
`r`. So such a query contains the root. -/
theorem sampleQuery_root_injective (t : Digest → Transcript) (n k : ℕ) (hn : n < 2 ^ 64)
    (hvalid : ∀ r, (t r).Valid)
    (hroot : ∀ r, (t r).history[k]? = some (Transcript.Entry.absorbed r.toList)) :
    Function.Injective fun r => (t r).sampleQuery n := by
  intro r r' h
  obtain ⟨ht, -⟩ := Transcript.sampleQuery_inj (hvalid r) (hvalid r') hn hn h
  have hr := hroot r
  rw [ht, hroot r'] at hr
  exact (Vector.toList_inj.mp (Transcript.Entry.absorbed.inj (Option.some.inj hr))).symm

end PQZcash.Hinoki.ZK
