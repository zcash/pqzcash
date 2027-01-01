module

public import PQZcash.Hinoki.Soundness.BinaryGates.Equality
public import PQZcash.Hinoki.Soundness.Beep.Binding
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Fold
public import PQZcash.Hinoki.Soundness.Beep.Search

@[expose] public section

/-!
# The switch between the levels of the BEEP opening, round by round

After its folds a level holds a claim about a message of one lane, and the word that the
level's commitment folds to. The opening then switches to the next commitment (the BEEP paper's
Construction 4.5, step 2): the prover commits to the folded message, the verifier samples
points that bind it, queries rows of the first commitment, and batches the claim with the
evaluations at the points and the values of the queried rows. At the last level there is no
next commitment: the prover sends the message itself, and the queries are checked against it.
This file has the lemma of each of these rounds.

## The rounds

* **The batch between the levels** (`Setting.join_step`): if the state after the batch is alive
  for the next word, then a message of the next word's list has the claim, the evaluations at
  the binding points, and the values that the queried rows fold to, or the batch is in
  `Beep.batchSet` of that list.
* **The points that bind the next message** (`Setting.pinSet`): the lists of points at which
  two different messages of the next word's list have the same evaluations. Outside it at most
  one message of the list has given evaluations (`Setting.subsingleton_of_notMem_pinSet`). The
  set has at most `L² (2 ^ log - 1) ^ m / 2` lists of `m` points, with the zero evader's error
  (`Valid.encard_pinSet_le`).
* **The queries** (`Setting.queries_step`): a message whose value at each queried position is
  the symbol of the folded word there is near the folded word, or every query is in the set
  `Setting.farSet`: the positions at which the codeword of a message that is not near the word
  agrees with it, which are fewer than the threshold asks for (`Setting.card_farSet_le`).
* `dot_eqTable` says what a queried row folds to: the symbol of the folded word.

## What is proved, and what is not

Proved: the three lemmas, and the bounds on the three sets. Nothing here is about chance: how
the positions are sampled, and how likely it is that all of them are in a set of fewer than
the threshold's positions, belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open RingSwitch (Gates.eqAt Gates.foldAll Gates.fold Gates.sum_eqAt_mul Gates.getD_eqTable)

/-! ## Two messages of a list -/

/-- **Few challenges fail to tell two messages of a list apart.** If two different messages of
a list of at most `L` are told apart by all but `c` challenges, then all but `L² c / 2`
challenges tell every two messages of the list apart. -/
theorem encard_collisions_le {list : Set (List F128)} {L c : ℕ} (hlist : list.encard ≤ L)
    (same : List F128 → List F128 → Set (List F128)) (hsymm : ∀ w w', same w w' = same w' w)
    (hsame : ∀ w ∈ list, ∀ w' ∈ list, w ≠ w' → (same w w').encard ≤ c) :
    {z | ∃ w ∈ list, ∃ w' ∈ list, w ≠ w' ∧ z ∈ same w w'}.encard
      ≤ ((L ^ 2 * c / 2 : ℕ) : ℕ∞) := by
  classical
  have hfinite : list.Finite := Set.finite_of_encard_le_coe hlist
  have hcard : hfinite.toFinset.card ≤ L := by
    rw [hfinite.encard_eq_coe_toFinset_card] at hlist
    exact_mod_cast hlist
  set pairs := hfinite.toFinset.powersetCard 2 with hpairs
  set piece : Finset (List F128) → Set (List F128) := fun pair =>
    {z | ∃ w ∈ pair, ∃ w' ∈ pair, w ≠ w' ∧ z ∈ same w w'} with hpiece
  have hsub : {z | ∃ w ∈ list, ∃ w' ∈ list, w ≠ w' ∧ z ∈ same w w'}
      ⊆ ⋃ pair ∈ pairs, piece pair := by
    rintro z ⟨w, hw, w', hw', hne, hz⟩
    refine Set.mem_iUnion₂.mpr ⟨{w, w'}, ?_, w, by simp, w', by simp, hne, hz⟩
    rw [hpairs, Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair hne⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hfinite.mem_toFinset.mpr hw
    · rw [Finset.mem_singleton.mp hx]
      exact hfinite.mem_toFinset.mpr hw'
  have hsmall : ∀ pair ∈ pairs, (piece pair).encard ≤ c := by
    intro pair hmem
    obtain ⟨hlisted, htwo⟩ := Finset.mem_powersetCard.mp hmem
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp htwo
    have hx : x ∈ list := hfinite.mem_toFinset.mp (hlisted (by simp))
    have hy : y ∈ list := hfinite.mem_toFinset.mp (hlisted (by simp))
    refine (Set.encard_le_encard ?_).trans (hsame x hx y hy hxy)
    rintro z ⟨w, hw, w', hw', hne, hz⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases Finset.mem_insert.mp hw' with rfl | hw'
      · exact absurd rfl hne
      · rwa [Finset.mem_singleton.mp hw'] at hz
    · rw [Finset.mem_singleton.mp hw] at hz hne
      rcases Finset.mem_insert.mp hw' with rfl | hw'
      · rwa [hsymm] at hz
      · exact absurd (Finset.mem_singleton.mp hw').symm hne
  have hchoose : pairs.card ≤ L.choose 2 := by
    rw [hpairs, Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 hcard
  have hhalf : L.choose 2 * 2 ≤ L ^ 2 := by
    rw [Nat.choose_two_right]
    calc L * (L - 1) / 2 * 2 ≤ L * (L - 1) := Nat.div_mul_le_self _ _
      _ ≤ L * L := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = L ^ 2 := (sq L).symm
  have hcount : pairs.card * c ≤ L ^ 2 * c / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc pairs.card * c * 2 ≤ L.choose 2 * c * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = L.choose 2 * 2 * c := by ring
      _ ≤ L ^ 2 * c := Nat.mul_le_mul_right _ hhalf
  calc {z | ∃ w ∈ list, ∃ w' ∈ list, w ≠ w' ∧ z ∈ same w w'}.encard
      ≤ (⋃ pair ∈ pairs, piece pair).encard := Set.encard_le_encard hsub
    _ ≤ ∑ pair ∈ pairs, (piece pair).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ pairs.card • ((c : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ hsmall
    _ = ((pairs.card * c : ℕ) : ℕ∞) := by rw [nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ((L ^ 2 * c / 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hcount

namespace Setting

variable (s : Setting)

/-! ## The points that bind a message -/

/-- **The set of the points that bind a message**: the lists of `m` points at which two
different messages of a word's list have the same sums with the rows of the points. `row` gives
the weights of a point. -/
def pinSet (K : ℕ) (u : s.Word) (row : F128 → List F128) (m : ℕ) : Set (List F128) :=
  {z | z.length = m ∧ ∃ w ∈ s.list K u, ∃ w' ∈ s.list K u, w ≠ w'
    ∧ (z.map row).map (dot (· * ·) · w) = (z.map row).map (dot (· * ·) · w')}

/-- **Outside the set of the binding points, the evaluations pin one message of the list.** -/
theorem subsingleton_of_notMem_pinSet {K : ℕ} {u : s.Word} {row : F128 → List F128}
    {z : List F128} (hz : z ∉ s.pinSet K u row z.length) (claims : List F128) :
    {w | w ∈ s.list K u ∧ (z.map row).map (dot (· * ·) · w) = claims}.Subsingleton := by
  intro w hw w' hw'
  by_contra hne
  exact hz ⟨rfl, w, hw.1, w', hw'.1, hne, hw.2.trans hw'.2.symm⟩

variable {s}

/-- **The set of the binding points is small.** With the weights of a zero evader on the
messages of the list, it has at most `L² (2 ^ log - 1) ^ m / 2` lists of `m` points, with `L`
the level's list bound. That is the paper's `κ'₁`. -/
theorem Valid.encard_pinSet_le (h : s.Valid) {K log : ℕ} (u : s.Word)
    {row : F128 → List F128} (hevader : ZeroEvader row log)
    (hK : 2 ^ s.rank * K = 2 ^ log) (m : ℕ) :
    (s.pinSet K u row m).encard ≤ ((s.bound ^ 2 * (2 ^ log - 1) ^ m / 2 : ℕ) : ℕ∞) := by
  set same : List F128 → List F128 → Set (List F128) := fun w w' =>
    {z | z.length = m ∧ (z.map row).map (dot (· * ·) · w) = (z.map row).map (dot (· * ·) · w')}
    with hsame
  have hsub : s.pinSet K u row m
      ⊆ {z | ∃ w ∈ s.list K u, ∃ w' ∈ s.list K u, w ≠ w' ∧ z ∈ same w w'} := by
    rintro z ⟨hlength, w, hw, w', hw', hne, heq⟩
    exact ⟨w, hw, w', hw', hne, hlength, heq⟩
  refine (Set.encard_le_encard hsub).trans
    (encard_collisions_le (h.encard_list_le K u) same
      (fun w w' => Set.ext fun z => and_congr_right fun _ => eq_comm) ?_)
  intro w hw w' hw' hne
  have hlength : w.length = w'.length := hw.1.trans hw'.1.symm
  have hdifference : (List.zipWith (· - ·) w w').length = 2 ^ log := by
    rw [List.length_zipWith, ← hlength, Nat.min_self, hw.1, hK]
  refine (Set.encard_le_encard ?_).trans
    (encard_samples_le hevader hdifference (exists_ne_zero_of_ne hlength hne) m)
  rintro z ⟨hz, heq⟩
  refine ⟨hz, fun y hy => ?_⟩
  rw [List.map_map, List.map_map] at heq
  have hy' := List.map_inj_left.mp heq y hy
  simp only [Function.comp_apply] at hy'
  rw [dot_zipWith_sub _ hlength, hy', sub_self]

variable (s)

/-! ## The queries -/

/-- **The positions at which the codeword of a message has the symbol of a word**, with one
lane. -/
noncomputable def agreeing (u : s.Word) (w : List F128) : Finset ℕ :=
  open Classical in
  Finset.image (fun x : Fin s.code.positions => x.val)
    (Finset.univ.filter fun x : Fin s.code.positions => s.enc 1 w x 0 = u x 0)

/-- A message that is not near a word agrees with it at fewer positions than the threshold asks
for. -/
theorem card_agreeing_lt {u : s.Word} {w : List F128} (hlength : w.length = 2 ^ s.rank)
    (hfar : ¬s.Near 1 u w) : (s.agreeing u w).card < s.agreement := by
  classical
  by_contra hnot
  rw [not_lt] at hnot
  refine hfar ⟨by rw [hlength, Nat.mul_one],
    Finset.univ.filter fun x : Fin s.code.positions => s.enc 1 w x 0 = u x 0,
    hnot.trans Finset.card_image_le, fun x hx l hl => ?_⟩
  rw [Nat.lt_one_iff.mp hl]
  exact (Finset.mem_filter.mp hx).2

/-- **The set of a level's queries**, for a word of one lane and messages that are candidates
for it: if a candidate is not near the word, the positions at which its codeword has the
word's symbol. The candidate is the first that a search through the messages of `2 ^ rank`
words meets (`Beep.findMessage`), so that a test that is computed can make the same choice. It
is used where there is one candidate at most. -/
noncomputable def farSet (u : s.Word) (candidates : Set (List F128)) : Finset ℕ :=
  open Classical in
  match findMessage (fun w => decide (w ∈ candidates ∧ ¬s.Near 1 u w)) (2 ^ s.rank) with
  | some w => s.agreeing u w
  | none => ∅

/-- **The set of a level's queries has fewer positions than the threshold asks for.** -/
theorem card_farSet_le (u : s.Word) (candidates : Set (List F128)) :
    (s.farSet u candidates).card ≤ s.agreement := by
  classical
  unfold farSet
  split
  · rename_i w hw
    obtain ⟨hlength, hfar⟩ := findMessage_spec hw
    exact (s.card_agreeing_lt hlength (of_decide_eq_true hfar).2).le
  · simp

/-- **The queries of a level.** For a word of one lane and one candidate at most: a candidate
whose codeword has the word's symbol at every queried position is near the word, or every
queried position is in the set of the queries. -/
theorem queries_step {u : s.Word} {candidates : Set (List F128)}
    (hone : candidates.Subsingleton) {w : List F128} (hw : w ∈ candidates)
    (hlength : w.length = 2 ^ s.rank) {positions : List ℕ}
    (hpositions : ∀ x ∈ positions, ∃ hx : x < s.code.positions,
      s.enc 1 w ⟨x, hx⟩ 0 = u ⟨x, hx⟩ 0) :
    s.Near 1 u w ∨ ∀ x ∈ positions, x ∈ s.farSet u candidates := by
  classical
  by_cases hnear : s.Near 1 u w
  · exact Or.inl hnear
  · refine Or.inr fun x hx => ?_
    obtain ⟨hlt, hsymbol⟩ := hpositions x hx
    unfold farSet
    split
    · rename_i w' hw'
      have hchosen : w' = w := hone (of_decide_eq_true (findMessage_spec hw').2).1 hw
      rw [hchosen, agreeing, Finset.mem_image]
      exact ⟨⟨x, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymbol⟩, rfl⟩
    · rename_i hnone
      have h := isSome_findMessage (f := fun w => decide (w ∈ candidates ∧ ¬s.Near 1 u w))
        hlength (decide_eq_true ⟨hw, hnear⟩)
      rw [hnone] at h
      cases h

/-! ## What a queried row folds to -/

end Setting

/-- The fold of the lanes of a symbol is the fold of a table at its lowest variable. -/
theorem foldLanes_eq_fold (α : F128) (f : ℕ → F128) :
    Setting.foldLanes α f = Gates.fold α f := by
  funext l
  simp only [Setting.foldLanes, Gates.fold, interpolate]
  ring

/-- **A row folds to the symbol of the folded word.** The sum of a row with the weights of a
Boolean cube at the challenges of the folds, which is what the verifier takes for the value of
a queried row, is the first lane of the row's symbol after the folds. -/
theorem dot_eqTable (challenges row : List F128) :
    dot (· * ·) row (Bitz.eqTable (· * ·) challenges).toList
      = (challenges.foldl (fun f α => Setting.foldLanes α f) fun l => row.getD l 0) 0 := by
  have hfold : (challenges.foldl (fun f α => Setting.foldLanes α f) fun l => row.getD l 0)
      = Gates.foldAll challenges fun l => row.getD l 0 := by
    rw [Gates.foldAll]
    congr 1
    funext f α
    exact foldLanes_eq_fold α f
  rw [hfold, ← Gates.sum_eqAt_mul,
    Johnson.dot_eq_sum_range _ _ (2 ^ challenges.length)
      ((min_le_right _ _).trans
        (le_of_eq (by rw [Array.length_toList, RingSwitch.size_eqTable])))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Gates.getD_eqTable, _root_.mul_comm]
  congr 1
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

namespace Setting

variable (s : Setting)

/-! ## The batch between the levels -/

/-- The rows of the batch between the levels: the weights of the binding points, and then the
weights of the queried positions. -/
def joinRows (basis : NovelBasis) (log : ℕ) (pinPoints : List F128) (positions : List ℕ) :
    List (List F128) :=
  pinPoints.map (basis.weights (· * ·) log)
    ++ positions.map fun position => basis.weights (· * ·) log (fieldOfNat position)

/-- A sum of products with a list in two parts is the sum over the first part plus the sum over
the second. -/
theorem dot_append_right (gamma first second : List F128) (h : first.length ≤ gamma.length) :
    dot (· * ·) gamma (first ++ second)
      = dot (· * ·) (gamma.take first.length) first
        + dot (· * ·) (gamma.drop first.length) second := by
  conv_lhs => rw [← List.take_append_drop first.length gamma]
  exact dot_append (by rw [List.length_take, Nat.min_eq_left h]) _ _

/-- **The batch between the levels.** If the state after the batch is alive for a word, then
*either* a message of the word's list has the claim before the batch for its sum with the
weights before it, the evaluations that the prover sent at the binding points, and the values
of the queried rows at their positions, *or* the batch is in the set of the word's list. -/
theorem join_step {K : ℕ} {u : s.Word} {basis : NovelBasis} {log : ℕ}
    {weights gamma pinPoints pinClaims queries : List F128} {claim : F128}
    {positions : List ℕ}
    (hgamma : gamma.length = 1 + pinPoints.length + positions.length)
    (hclaims : pinClaims.length = pinPoints.length)
    (hpins : ∀ z ∈ pinPoints, (basis.weights (· * ·) log z).length = weights.length)
    (hpositions : ∀ position ∈ positions,
      (basis.weights (· * ·) log (fieldOfNat position)).length = weights.length)
    (halive : s.Alive K u (joinWeights (· * ·) basis log weights gamma pinPoints positions)
      (joinClaim (· * ·) claim gamma pinClaims queries)) :
    (∃ w ∈ s.list K u, dot (· * ·) weights w = claim
        ∧ (pinPoints.map (basis.weights (· * ·) log)).map (dot (· * ·) · w) = pinClaims
        ∧ (positions.map fun position =>
            basis.weights (· * ·) log (fieldOfNat position)).map (dot (· * ·) · w) = queries)
      ∨ gamma ∈ batchSet (s.list K u) weights claim (joinRows basis log pinPoints positions)
        (pinClaims ++ queries) := by
  obtain ⟨w, hw, hdot⟩ := halive
  by_cases hset : gamma ∈ batchSet (s.list K u) weights claim
      (joinRows basis log pinPoints positions) (pinClaims ++ queries)
  · exact Or.inr hset
  refine Or.inl ⟨w, hw, ?_⟩
  have hrows : ∀ row ∈ joinRows basis log pinPoints positions,
      row.length = weights.length := by
    intro row hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hrow
      exact hpins z hz
    · obtain ⟨position, hposition, rfl⟩ := List.mem_map.mp hrow
      exact hpositions position hposition
  have hpinRows : ∀ row ∈ pinPoints.map (basis.weights (· * ·) log),
      row.length = weights.length := fun row hrow =>
    hrows row (List.mem_append_left _ hrow)
  have hbatched : ∀ position ∈ positions,
      (basis.weights (· * ·) log (fieldOfNat position)).length
        = (batchWeights (· * ·) weights (gamma.take (1 + pinPoints.length))
          (pinPoints.map (basis.weights (· * ·) log))).length := by
    intro position hposition
    rw [length_batchWeights _ _ hpinRows]
    exact hpositions position hposition
  have hhead : (gamma.take (1 + pinPoints.length)).headD 0 = gamma.headD 0 := by
    cases gamma with
    | nil => simp
    | cons first rest => rw [Nat.add_comm, List.take_succ_cons]; rfl
  have htail : (gamma.take (1 + pinPoints.length)).tail = gamma.tail.take pinPoints.length := by
    cases gamma with
    | nil => simp
    | cons first rest => rw [Nat.add_comm, List.take_succ_cons]; rfl
  have hdrop : gamma.drop (1 + pinPoints.length) = gamma.tail.drop pinPoints.length := by
    cases gamma with
    | nil => simp
    | cons first rest => rw [Nat.add_comm, List.drop_succ_cons]; rfl
  have htailLength : gamma.tail.length = pinPoints.length + positions.length := by
    rw [List.length_tail, hgamma]
    omega
  rw [joinWeights, dot_addPositions hbatched, dot_batchWeights _ hpinRows, hhead, htail, hdrop,
    joinClaim, hclaims] at hdot
  have hmap : (positions.map fun position =>
        basis.weights (· * ·) log (fieldOfNat position)).map (dot (· * ·) · w)
      = positions.map fun position =>
        dot (· * ·) (basis.weights (· * ·) log (fieldOfNat position)) w := by
    rw [List.map_map]
    rfl
  have hsplit : dot (· * ·) (batchWeights (· * ·) weights gamma
        (joinRows basis log pinPoints positions)) w
      = gamma.headD 0 * claim + dot (· * ·) gamma.tail (pinClaims ++ queries) := by
    rw [dot_batchWeights _ hrows, joinRows, List.map_append,
      dot_append_right _ _ _ (by rw [List.length_map, List.length_map, htailLength]; omega),
      dot_append_right _ _ _ (by rw [hclaims, htailLength]; omega), List.length_map,
      List.length_map, hclaims, hmap]
    linear_combination hdot
  obtain ⟨hclaim, hsums⟩ := holds_of_batch
    (by rw [joinRows, List.length_append, List.length_map, List.length_map, hgamma]; omega)
    hset hw hsplit
  rw [joinRows, List.map_append] at hsums
  obtain ⟨hpin, hquery⟩ := List.append_inj hsums
    (by rw [List.length_map, List.length_map, hclaims])
  exact ⟨hclaim, hpin, hquery⟩

end Setting

end PQZcash.Hinoki.Beep.Analysis
