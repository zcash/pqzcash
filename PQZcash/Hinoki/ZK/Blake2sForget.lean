module

public import PQZcash.Hinoki.ZK.Blake2sFormat
public import PQZcash.Hinoki.ZK.FiatShamirHalt

@[expose] public section

/-!
# The retry theorem over BLAKE2s, for one tree

`blake2s_fiatShamir_halt_forget_error_bound` is `fiatShamir_halt_forget_error_bound` of
`FiatShamirHalt.lean` for the BLAKE2s format of `Blake2sFormat.lean`, with every hypothesis on the
format proved and the error in closed form (`blake2sForgetBound`). A failed attempt may stop after
any round. The scope is that of `FiatShamirForget.lean`: one statement, one tree, a classical
oracle, no proof of work.

## What is new here

The forget form needs one fact about the tree that the earlier instances did not: the inputs
that a discarded attempt adds to the node oracle are hard to find. `merkleNode_guess_le` proves
it for `merkleLevels` by the induction of `merkleRoot_guess_le`: a fixed input of the node oracle
is a new input of a tree of height `h` over uniform leaf digests with probability at most
`nodeGuess h c = (2 ^ h - 1 + rootGuessNum h c) / 2 ^ 512`, on a cache with `c` node entries.
`merkleLevels_treeGuess` sums it over the node entries of the other cache, which gives the
hypothesis `TreeGuess`. The transcript inputs of a discarded attempt are covered by the root:
`blake2sNext_root_injective` and `merkleLevels_root_guess_le`.

## The bound

With `ρ = rootGuess h (q₁ node + (c - 1) * (2 ^ h - 1))`, `hit = ρ + (n - 1) / 2 ^ 256`,
`m = 2 ^ h` and
`prog = c * ((q₁ transcript + (c - 1) * n) * hit
  + (m * (q₁ leaf + (c - 1) * m) + C(m, 2)) / 2 ^ 256)`,
`blake2sForgetBound h n c q₁ q₃ εint` is the sum of

* `c * εint`: the interactive simulator of the views that pass;
* `(c * m * (q₁ leaf + q₃ leaf) + C(c * m, 2)) / 2 ^ 256`: the hiding of the leaves;
* `2 * prog`: the failure of the programmed loop, twice;
* `c * (q₁ transcript * hit + (m * q₁ leaf + C(m, 2)) / 2 ^ 256)`: the failure of the
  forgetting loop;
* `c * ((q₁ node + (2 ^ h - 1) + q₃ node) * nodeGuess h (q₁ node + (c - 1) * (2 ^ h - 1))
    + (q₁ transcript + n + q₃ transcript) * (n * ρ))`: the entries of the discarded attempts.

`FiatShamirForget.lean`, `§ The bound`, says why each term is there.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## A node input of a tree over fresh digests -/

/-- The bound on the probability that a fixed input of the node oracle is a new input of a tree
of height `h` over uniform leaf digests, on a cache with `c` entries of the node oracle. The tree
has `2 ^ h - 1` node inputs, each a pair of uniform digests, unless an input below it was in the
cache already, which `rootGuessNum` counts. -/
noncomputable def nodeGuess (h c : ℕ) : ℝ≥0∞ :=
  ((2 ^ h - 1 + rootGuessNum h c : ℕ) : ℝ≥0∞) / 2 ^ 512

/-- More cached entries give a larger bound. -/
theorem nodeGuess_mono (h : ℕ) {c c' : ℕ} (hc : c ≤ c') : nodeGuess h c ≤ nodeGuess h c' := by
  rw [nodeGuess, nodeGuess]
  gcongr
  exact rootGuessNum_mono h hc

/-- A closed form above `nodeGuess`: at most `2 ^ h * (1 + c + 2 ^ h) / 2 ^ 512`. -/
theorem nodeGuess_le (h c : ℕ) :
    nodeGuess h c ≤ ((2 ^ h * (1 + c + 2 ^ h) : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  rw [nodeGuess]
  gcongr
  have h₁ := rootGuessNum_le h c
  have h₂ : 2 ^ h * (1 + c + 2 ^ h) = 2 ^ h + 2 ^ h * (c + 2 ^ h) := by ring
  exact (Nat.add_le_add (Nat.sub_le _ _) h₁).trans_eq h₂.symm

/-- One of `2 ^ h` uniform pairs of digests is a fixed node input with probability at most
`2 ^ h / 2 ^ 512`. -/
theorem pairs_hit_prob_le (h : ℕ) (t : blake2s.domain .merkleNode) :
    (uniform (Fin (2 ^ h) → Digest × Digest)).toOuterMeasure
        {s | ∃ j, nodeBytes (s j) () = t} ≤ ((2 ^ h : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  have hsub : {s : Fin (2 ^ h) → Digest × Digest | ∃ j, nodeBytes (s j) () = t} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin (2 ^ h))),
        {s | s j ∈ ({p | nodeBytes p () = t} : Set (Digest × Digest))} := by
    rintro s ⟨j, hj⟩
    exact Set.mem_biUnion (Finset.mem_univ j) hj
  have hcard : (({p | nodeBytes p () = t} : Set (Digest × Digest)).ncard : ℝ≥0∞) ≤ 1 := by
    have hle : ({p | nodeBytes p () = t} : Set (Digest × Digest)).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb =>
        nodeBytes_injective () ((show nodeBytes a () = t from ha).trans
          (show nodeBytes b () = t from hb).symm)
    exact_mod_cast hle
  calc _ ≤ ∑ j : Fin (2 ^ h), (uniform (Fin (2 ^ h) → Digest × Digest)).toOuterMeasure
          {s | s j ∈ ({p | nodeBytes p () = t} : Set (Digest × Digest))} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j : Fin (2 ^ h), (1 : ℝ≥0∞) / 2 ^ 512 := by
        refine Finset.sum_le_sum fun j _ => (uniform_coord_prob_le j _).trans ?_
        rw [card_digest_pair]
        gcongr
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- **A node input of a tree over uniform leaf digests is hard to find.** Draw `2 ^ h` leaf
digests uniformly and hash them up with `merkleLevels` on a cache with at most `c` entries of the
node oracle. Then a fixed input `t` of the node oracle is an input that the tree added to the
cache with probability at most `nodeGuess h c`.

As in `merkleRoot_guess_le`, the cache `L d` may depend on the digests through its answers but
not through its inputs, which the induction needs. Stepped through in the body. -/
theorem merkleNode_guess_le (h : ℕ) (L : (Fin (2 ^ h) → Digest) → blake2s.Log) (c : ℕ)
    (hkeys : ∀ d d', (L d).keys = (L d').keys) (hc : ∀ d, (L d).count .merkleNode ≤ c)
    (t : blake2s.domain .merkleNode) :
    ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
        (merkleLevels h d).runRandom (L d)).toOuterMeasure
        {y | (⟨.merkleNode, t⟩ : blake2s.Query) ∈ y.2.keys ∧
          (⟨.merkleNode, t⟩ : blake2s.Query) ∉ (L default).keys} ≤ nodeGuess h c := by
  induction h generalizing c with
  | zero =>
    -- One leaf: the tree asks nothing.
    refine le_of_eq_of_le ?_ zero_le
    rw [← expect_indicator, expect_bind]
    refine expect_eq_zero fun d _ => ?_
    rw [merkleLevels, runRandom, expect_pure]
    refine Set.indicator_of_notMem (fun hmem => hmem.2 ?_) _
    rw [← hkeys d default]
    exact hmem.1
  | succ h ih =>
    -- The pairs of the lowest level, as salted inputs of the node oracle with a trivial column.
    let pairs (d : Fin (2 ^ (h + 1)) → Digest) : Fin (2 ^ h) → blake2s.domain .merkleNode :=
      leafInputs (spec := blake2s) (ℓ := .merkleNode) nodeBytes (fun _ => ()) (pairEquiv Digest h d)
    -- A good tuple has distinct pairs that are new to the cache.
    let Good : Set (Fin (2 ^ (h + 1)) → Digest) := {d | Function.Injective (pairs d) ∧
      ∀ j, (⟨.merkleNode, pairs d j⟩ : blake2s.Query) ∉ (L d).keys}
    -- A tuple with the input `t` among its pairs.
    let Hit : Set (Fin (2 ^ (h + 1)) → Digest) := {d | ∃ j, pairs d j = t}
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
    have hhit : (uniform (Fin (2 ^ (h + 1)) → Digest)).toOuterMeasure Hit ≤
        ((2 ^ h : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
      have hpre : Hit = pairEquiv Digest h ⁻¹' {s | ∃ j, nodeBytes (s j) () = t} := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, map_uniform_equiv]
      exact pairs_hit_prob_le h t
    -- On a good tuple the pairs get fresh uniform answers, and the tree above them is one of
    -- height `h` on a cache with `2 ^ h` more entries. The input `t` is new only if it is a
    -- pair or a new input of that tree.
    have hgood (d : Fin (2 ^ (h + 1)) → Digest) (hd : d ∈ Good) :
        expect ((merkleLevels (h + 1) d).runRandom (L d))
          ({y | (⟨.merkleNode, t⟩ : blake2s.Query) ∈ y.2.keys ∧
            (⟨.merkleNode, t⟩ : blake2s.Query) ∉ (L default).keys}.indicator fun _ => 1) ≤
          Hit.indicator (fun _ => 1) d + nodeGuess h (c + 2 ^ h) := by
      by_cases hdt : d ∈ Hit
      · rw [Set.indicator_of_mem hdt]
        exact (expect_le_one fun y _ => indicator_one_le_one _ y).trans le_self_add
      rw [Set.indicator_of_notMem hdt, zero_add]
      let L' (up : Fin (2 ^ h) → Digest) : blake2s.Log :=
        entriesAt (spec := blake2s) .merkleNode (List.finRange (2 ^ h)).reverse (pairs d) up ++ L d
      have hkeys' : ∀ up up', (L' up).keys = (L' up').keys := fun up up' => by
        simp only [L', List.keys_append]
        exact congrArg (· ++ _)
          ((keys_entriesAt (spec := blake2s) .merkleNode _ (pairs d) up).trans
            (keys_entriesAt (spec := blake2s) .merkleNode _ (pairs d) up').symm)
      have hih := ih L' (c + 2 ^ h) hkeys'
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
      refine expect_mono fun z _ => ?_
      rw [runRandom, expect_pure]
      refine indicator_one_le_indicator_one fun hmem => ⟨hmem.1, fun hin => ?_⟩
      -- `t` is not a pair and not in the cache before the tree.
      have hin' : (⟨.merkleNode, t⟩ : blake2s.Query) ∈ (L' up).keys := by
        rw [hkeys' up default]
        exact hin
      simp only [L', List.keys_append, List.mem_append] at hin'
      rcases hin' with hin' | hin'
      · obtain ⟨j, -, hj⟩ := (mem_keys_entriesAt (spec := blake2s)).mp hin'
        exact hdt ⟨j, eq_of_heq (Sigma.mk.inj hj).2⟩
      · exact hmem.2 (hkeys d default ▸ hin')
    rw [← expect_indicator, expect_bind]
    calc _ ≤ expect (uniform (Fin (2 ^ (h + 1)) → Digest)) fun d =>
          Goodᶜ.indicator (fun _ => 1) d + (Hit.indicator (fun _ => 1) d +
            nodeGuess h (c + 2 ^ h)) := by
          refine expect_mono fun d _ => ?_
          by_cases hd : d ∈ Good
          · exact (hgood d hd).trans le_add_self
          · rw [Set.indicator_of_mem (Set.mem_compl hd)]
            exact (expect_le_one fun y _ => indicator_one_le_one _ y).trans le_self_add
      _ = (uniform (Fin (2 ^ (h + 1)) → Digest)).toOuterMeasure Goodᶜ +
          ((uniform (Fin (2 ^ (h + 1)) → Digest)).toOuterMeasure Hit +
            nodeGuess h (c + 2 ^ h)) := by
          rw [expect_add, expect_add, expect_indicator, expect_indicator, expect_const]
      _ ≤ ((2 ^ h * c + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          (((2 ^ h : ℕ) : ℝ≥0∞) / 2 ^ 512 + nodeGuess h (c + 2 ^ h)) :=
          add_le_add hbad (add_le_add hhit le_rfl)
      _ = nodeGuess (h + 1) c := by
          rw [nodeGuess, nodeGuess, ← ENNReal.add_div, ← ENNReal.add_div, ← Nat.cast_add,
            ← Nat.cast_add]
          congr 2
          have h₁ := Nat.one_le_two_pow (n := h)
          rw [rootGuessNum, pow_succ]
          omega

/-- The hypothesis on the tree holds for the Merkle tree of BLAKE2s. With the tree
`merkleLevels h`, a fixed cache `K` holds a new input of the tree over fresh digests with
probability at most `nodeGuess h (qL node)` for each entry of the node oracle in `K`. The tree
adds entries to the node oracle only. -/
theorem merkleLevels_treeGuess (ctx : Context) (h : ℕ)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest)
    (qL qK : Blake2sOracle → ℕ) :
    TreeGuess (blake2sFormat ctx h paths) qL qK
      (qK .merkleNode * nodeGuess h (qL .merkleNode)) := by
  intro L K hL hK
  change ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
    (merkleLevels h d).runRandom L).toOuterMeasure _ ≤ _
  have hstep : ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
      (merkleLevels h d).runRandom L).toOuterMeasure
        {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} ≤
      ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
        (merkleLevels h d).runRandom L).toOuterMeasure
        {z | ∃ t, (⟨.merkleNode, t⟩ : blake2s.Query) ∈ K.keys ∧
          ((⟨.merkleNode, t⟩ : blake2s.Query) ∈ z.2.keys ∧
            (⟨.merkleNode, t⟩ : blake2s.Query) ∉ L.keys)} := by
    refine PMF.toOuterMeasure_mono _ ?_
    rintro z ⟨⟨⟨i, t⟩, hz, hL', hK'⟩, hsupp⟩
    obtain ⟨d, -, hsupp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
    obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support (merkleLevels_queryBound h d) hsupp
    rw [hnew, List.keys_append, List.mem_append] at hz
    have hznew : (⟨i, t⟩ : blake2s.Query) ∈ new.keys := hz.resolve_right hL'
    have hi : i = Blake2sOracle.merkleNode := by
      by_contra hne
      have h₁ := count_pos_of_mem_keys hznew
      have h₂ := hcount i
      rw [Function.update_of_ne hne] at h₂
      omega
    subst hi
    exact ⟨t, hK', by rw [hnew, List.keys_append, List.mem_append]; exact Or.inl hznew, hL'⟩
  refine hstep.trans ((log_hit_prob_le _ Blake2sOracle.merkleNode
    (fun (z : List (List Digest) × blake2s.Log) t =>
      (⟨.merkleNode, t⟩ : blake2s.Query) ∈ z.2.keys ∧ (⟨.merkleNode, t⟩ : blake2s.Query) ∉ L.keys)
    (nodeGuess h (L.count .merkleNode))
    (fun t => merkleNode_guess_le h (fun _ => L) _ (fun _ _ => rfl) (fun _ => le_rfl) t)
    K).trans ?_)
  gcongr
  · exact hK _
  · exact nodeGuess_mono h (hL _)

/-! ## The theorem for BLAKE2s -/

/-- The error of the forget form over BLAKE2s, in closed form. `h` is the height of the tree,
`n` the number of rounds, `c` the cap on the attempts, and `q₁`, `q₃` the budgets of the observer
before and after the proof. `§ The bound` of the module docstring names the five terms. Inside,
`ρ` bounds a guess of the root, `hit` a guess of one transcript input of a proof, and `prog` the
failure of the loop of programmed attempts. -/
noncomputable def blake2sForgetBound (h n c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (εint : ℝ≥0∞) :
    ℝ≥0∞ :=
  let ρ := rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1))
  let hit := ρ + (n - 1 : ℕ) * (1 / 2 ^ 256)
  let prog := c * ((q₁ .transcript + (c - 1) * n : ℕ) * hit +
    ((2 ^ h * (q₁ .merkleLeaf + (c - 1) * 2 ^ h) + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256)
  c * εint +
    ((((c * 2 ^ h * (q₁ .merkleLeaf + q₃ .merkleLeaf) +
        (c * 2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 + prog) +
      (prog +
        c * (q₁ .transcript * hit +
          ((2 ^ h * q₁ .merkleLeaf + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        c * ((q₁ .merkleNode + (2 ^ h - 1) + q₃ .merkleNode : ℕ) *
            nodeGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)) +
          (q₁ .transcript + n + q₃ .transcript : ℕ) * (n * ρ))))

section Instance

variable {h : ℕ} {Ω Aux β : Type}

/-- The budget of the node oracle before an attempt: the first phase and the trees of the
attempts before it. -/
theorem blake2s_retryBudget_node (h n c : ℕ) (q₁ : Blake2sOracle → ℕ) :
    retryBudget (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
      Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n c q₁ .merkleNode =
      q₁ .merkleNode + (c - 1) * (2 ^ h - 1) := by
  simp [retryBudget, fsFootprint]

/-- The root of the tree of an attempt is hard to guess on a cache within the budget of the
loop. -/
theorem blake2s_root_guess_retry (h n c : ℕ) (q₁ : Blake2sOracle → ℕ) (L : blake2s.Log)
    (hL : ∀ j, L.count j ≤
      retryBudget (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
        Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n c q₁ j) (r₀ : Digest) :
    ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
      (merkleLevels h d).runRandom L).toOuterMeasure {z | treeRoot z.1 = r₀} ≤
      rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)) :=
  blake2s_retryBudget_node h n c q₁ ▸ merkleLevels_root_guess_le h _ L hL r₀

/-- The entries of a discarded attempt over BLAKE2s are hard to find. The hypothesis
`DiscardGuess` for `blake2sFormat` and `blake2sProver`, for an attempt that stops after any number
`s` of rounds: a hit at a new node of the tree (`merkleLevels_treeGuess`), or at a transcript
input, each of which determines the root (`blake2sNext_root_injective`). -/
theorem blake2s_discardGuess (ctx : Context)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest)
    (rows : Ω → Fin (2 ^ h) → List F128) (msg : Ω → List Block → List UInt8)
    (opened : Ω → List Block → Finset (Fin (2 ^ h)))
    (hmsg : ∀ ω bs, (msg ω bs).length < 2 ^ 64) (n c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (ω : Ω)
    (bs : Fin n → blake2s.range Blake2sOracle.transcript) (s : ℕ) :
    DiscardGuess (blake2sFormat ctx h paths) s
      ((blake2sProver ctx h paths rows msg opened).view ω (List.ofFn bs))
      (retryBudget (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
        Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n c q₁)
      (fun j => q₁ j + fsFootprint
        (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
        Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n j + q₃ j)
      ((q₁ .merkleNode + (2 ^ h - 1) + q₃ .merkleNode : ℕ) *
          nodeGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)) +
        (q₁ .transcript + n + q₃ .transcript : ℕ) *
          (n * rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)))) := by
  have eNode : q₁ .merkleNode + fsFootprint
      (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
      Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n .merkleNode +
      q₃ .merkleNode = q₁ .merkleNode + (2 ^ h - 1) + q₃ .merkleNode := by
    simp [fsFootprint]
  have eTape : q₁ .transcript + fsFootprint
      (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
      Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n .transcript +
      q₃ .transcript = q₁ .transcript + n + q₃ .transcript := by
    simp [fsFootprint]
  have hd := discardGuess_of_root (blake2sProver ctx h paths rows msg opened)
    (merkleLevels_treeGuess ctx h paths
      (retryBudget (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
        Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n c q₁)
      (fun j => q₁ j + fsFootprint
        (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h - 1))
        Blake2sOracle.transcript Blake2sOracle.merkleLeaf (2 ^ h) n j + q₃ j))
    (blake2s_root_guess_retry h n c q₁)
    (fun ω bs => blake2sNext_root_injective ctx (hmsg ω) bs) ω (List.ofFn bs) s
  rw [List.length_ofFn] at hd
  simpa only [eNode, eTape, blake2s_retryBudget_node] using hd

/-- The error of the abstract theorem at the BLAKE2s format is at most `blake2sForgetBound`. -/
theorem blake2sForgetBound_ge (h n c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (εint : ℝ≥0∞) :
    c * εint +
      ((((c * 2 ^ h * (q₁ .merkleLeaf + q₃ .merkleLeaf) +
          (c * 2 ^ h).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Digest +
          c * ((q₁ .transcript + (c - 1) * n : ℕ) *
              ∑ i : Fin n, (if (i : ℕ) = 0 then
                rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1))
                else 1 / Fintype.card Block) +
            ((2 ^ h * (q₁ .merkleLeaf + (c - 1) * 2 ^ h) + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) /
              Fintype.card Digest)) +
        (c * ((q₁ .transcript + (c - 1) * n : ℕ) *
              ∑ i : Fin n, (if (i : ℕ) = 0 then
                rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1))
                else 1 / Fintype.card Block) +
            ((2 ^ h * (q₁ .merkleLeaf + (c - 1) * 2 ^ h) + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) /
              Fintype.card Digest) +
          c * (q₁ .transcript *
              ∑ i : Fin n, (if (i : ℕ) = 0 then
                rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1))
                else 1 / Fintype.card Block) +
            ((2 ^ h * q₁ .merkleLeaf + (2 ^ h).choose 2 : ℕ) : ℝ≥0∞) /
              Fintype.card Digest) +
          c * ((q₁ .merkleNode + (2 ^ h - 1) + q₃ .merkleNode : ℕ) *
              nodeGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)) +
            (q₁ .transcript + n + q₃ .transcript : ℕ) *
              (n * rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)))))) ≤
      blake2sForgetBound h n c q₁ q₃ εint := by
  rw [card_digest]
  have hsum := sum_chain_le n (rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1)))
    (1 / Fintype.card Block)
  rw [card_block] at hsum
  simp only [blake2sForgetBound]
  gcongr

/-- **The same over BLAKE2s for a prover that stops early.**
`fiatShamir_halt_forget_error_bound` for `blake2sFormat` and `blake2sProver`, with the same error
`blake2sForgetBound` and the same simulator. `hgood` says that a view that passes `good` belongs
to a run that did not stop. -/
theorem blake2s_fiatShamir_halt_forget_error_bound (ctx : Context)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest)
    (rows : Ω → Fin (2 ^ h) → List F128) (msg : Ω → List Block → List UInt8)
    (opened : Ω → List Block → Finset (Fin (2 ^ h)))
    (hmsg : ∀ ω bs, (msg ω bs).length < 2 ^ 64) (n c : ℕ) (μ : PMF Ω)
    (sim : PMF (Option (Blake2sView h))) (good : Blake2sView h → Bool)
    (halt : Ω → List (blake2s.range Blake2sOracle.transcript) → Bool)
    (hgood : ∀ ω bs, good ((blake2sProver ctx h paths rows msg opened).view ω bs) = true →
      ∀ i < bs.length, halt ω (bs.take i) = false)
    {εint : ℝ≥0∞}
    (hint : EventClose ((interactiveView (blake2sProver ctx h paths rows msg opened) n μ).map
      (forgetView good)) sim εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsHaltRealGame (blake2sProver ctx h paths rows msg opened) n c μ good halt pre post)
      (fsForgetSimGame (blake2sFormat ctx h paths) c sim pre post)
      (blake2sForgetBound h n c q₁ q₃ εint) := by
  have key := fiatShamir_halt_forget_error_bound (blake2sProver ctx h paths rows msg opened) n c μ
    sim good halt hgood hint (fun row => saltedLeafBytes_injective row) (by decide)
    (merkleLevels_queryBound h) (by simp) (by simp)
    (fun ω r bs => by
      rw [(blake2sProver ctx h paths rows msg opened).inputs_view]
      exact nodup_chainInputs (blake2sNext_length ctx (hmsg ω) r) [] bs)
    (δ := fun i => if (i : ℕ) = 0 then rootGuess h (q₁ .merkleNode + (c - 1) * (2 ^ h - 1))
      else 1 / Fintype.card Block)
    (fun i => inputGuess_chain (blake2sProver ctx h paths rows msg opened) n
      (blake2s_root_guess_retry h n c q₁)
      (fun ω => blake2sNext_root_injective ctx (hmsg ω) [])
      (fun ω r bs => blake2sNext_block_injective ctx (hmsg ω) r bs) i)
    (blake2s_discardGuess ctx paths rows msg opened hmsg n c q₁ q₃) hpre hpost
  exact key.mono (blake2sForgetBound_ge h n c q₁ q₃ εint)

end Instance

end PQZcash.Hinoki.ZK
