module

public import PQZcash.Hinoki.Common.Binding

@[expose] public section

/-!
# Stability at the S1 binding queries

Every binding query fixes the first root. If adding later queries changes
a row under that root, either two inputs gave the same digest or a later
answer hit a digest already fixed by the transcript or a node query.
-/

namespace PQZcash.Hinoki.Common

open CompPoly PQZcash.Fields Beep
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening (ownRootOf fixedDigest_mem_guessTargets)
open scoped ENNReal

def treeTargets (ds : List Digest) (x : blake3.Query) : Set (blake3.range x.1) :=
  leafTargets ds x ∪ digestTargets ds x

def TreeGuess (target : blake3.Query → Option Digest) (log : blake3.Log) : Prop :=
  log.Hits fun before x => treeTargets (guessTargets target before) x

theorem treeGuess_le {α : Type} (target : blake3.Query → Option Digest)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | TreeGuess target y.2}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  have hbad (log : blake3.Log) (x : blake3.Query) :
      (uniform (blake3.range x.1)).toOuterMeasure (treeTargets (guessTargets target log) x)
        ≤ (log.length : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    have hlen : ((guessTargets target log).length : ℝ≥0∞) / (2 ^ 256 : ℕ)
        ≤ (log.length : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
      ENNReal.div_le_div_right (by exact_mod_cast List.length_filterMap_le _ _) _
    obtain ⟨i, input⟩ := x
    cases i <;> simp only [treeTargets, leafTargets, digestTargets, Set.empty_union,
      Set.union_empty, MeasureTheory.measure_empty]
    all_goals first | exact zero_le | exact (uniform_mem_list_le _).trans hlen
  refine (guess_prob_le hbad hq).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]

def TreeEvent (target : blake3.Query → Option Digest) (log : blake3.Log) : Prop :=
  MerkleCollision log ∨ TreeGuess target log ∨ TreeGuess leftOf log ∨ TreeGuess rightOf log

variable {O : blake3.Tables} {before after : blake3.Log}
    {entry : Σ x : blake3.Query, blake3.range x.1} {root : Digest}
    {target : blake3.Query → Option Digest}

theorem treeEvent_of_hit (he : entry.1.1 = .transcript)
    (hroot : ∃ e ∈ entry :: before, target e.1 = some root)
    (hlog : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2)
    (hit : Hit O (treeTargets (fixedDigests before root)) before.keys (after ++ [entry]).keys) :
    TreeEvent target (after ++ entry :: before) := by
  obtain ⟨⟨i, t⟩, hmem, -, hhit⟩ := hit
  have hlater : (⟨i, t⟩ : blake3.Query) ∈ after.keys := by
    rw [List.keys_append, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hmem
    have hquery : (⟨i, t⟩ : blake3.Query) = entry.1 := by simpa [List.keys] using hmem
    have hi : i = .transcript := by rw [← he, ← hquery]
    subst hi
    simp [treeTargets, leafTargets, digestTargets] at hhit
  obtain ⟨r, hr⟩ := List.exists_of_mem_keys hlater
  obtain ⟨first, later, hsplit⟩ := List.append_of_mem hr
  have hanswer : O i t = r := hlog _ (List.mem_append_left _ hr)
  rw [hanswer] at hhit
  rw [hsplit, List.append_assoc, List.cons_append]
  refine .inr ?_
  have hdigest := fixedDigest_mem_guessTargets hroot later
  cases i <;> simp only [treeTargets, leafTargets, digestTargets, Set.empty_union,
    Set.union_empty, Set.mem_ofPred_eq, Set.notMem_empty] at hhit
  all_goals
    rcases hdigest r hhit with h | h | h
    · refine .inl (OracleSpec.Log.hits_append_cons first _ _ _ ?_)
      simpa [treeTargets, leafTargets, digestTargets] using! h
    · refine .inr (.inl (OracleSpec.Log.hits_append_cons first _ _ _ ?_))
      simpa [treeTargets, leafTargets, digestTargets] using! h
    · refine .inr (.inr (OracleSpec.Log.hits_append_cons first _ _ _ ?_))
      simpa [treeTargets, leafTargets, digestTargets] using! h

/-- The word in the final log agrees with the word fixed before the
query, outside the three collision and three digest-guess events. -/
theorem firstWord_stable (he : entry.1.1 = .transcript)
    (hroot : ∃ e ∈ entry :: before, target e.1 = some root)
    (hlog : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2)
    (safe : ¬ TreeEvent target (after ++ entry :: before)) (code : Code) :
    firstWord before root code = firstWord (after ++ entry :: before) root code := by
  have sub : before.keys ++ (after ++ [entry]).keys ⊆ (after ++ entry :: before).keys := by
    intro x hx
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  have split : after ++ entry :: before = (after ++ [entry]) ++ before := by
    rw [List.append_assoc, List.singleton_append]
  have all := hlog
  rw [split] at all ⊢
  have old := fun e (h : e ∈ before) => all e (List.mem_append_right _ h)
  have new := fun e (h : e ∈ after ++ [entry]) => all e (List.mem_append_left _ h)
  funext i
  rcases Beep.Join.digestAt_append_or_break O old new root code.positions.log2 i.val with
    hd | ⟨c | hit⟩
  · simp only [firstWord, hd]
    cases hg : digestAt before root code.positions.log2 i.val with
    | none => rfl
    | some hash =>
      rcases Beep.Join.preimage_append_or_break O old new .merkleLeaf hash
          (targets := treeTargets (fixedDigests before root))
          (fun _ => .inl (digestAt_mem_fixedDigests hg)) with hp | ⟨c | hit⟩
      · simp only [Bind.bind, Option.bind, hp]
      · exact False.elim (safe (.inl (.inl (hasCollision_of_collision hlog sub c))))
      · exact False.elim (safe (treeEvent_of_hit he hroot hlog hit))
  · exact False.elim (safe (.inl (.inr (.inr (hasCollision_of_collision hlog sub c)))))
  · exact False.elim (safe (treeEvent_of_hit he hroot hlog
      ⟨hit.query, hit.mem, hit.fresh, .inr hit.hit⟩))

theorem binding_or_tree {α : Type} {p : Policy} (G : Blake3Comp α)
    (O : blake3.Tables) (claim : RingSwitch.PackedClaim)
    (hqueries : (binding p claim.root claim.mixerSeed).queries O ⊆ G.queries O)
    (hset : ((binding p claim.root claim.mixerSeed).runTables O).points ∈
      bindingSet p (firstWord (G.logFrom O []) claim.root (Johnson.firstCode p))) :
    (bindingWay p).Bad (G.logFrom O []) ∨ TreeEvent (ownRootOf 0) (G.logFrom O []) := by
  refine or_iff_not_imp_right.mpr fun safe =>
    binding_bad G O claim (fun _ hx => hqueries hx) fun after entry before cut hin => ?_
  have valid := (G.logFrom_spec O (log := []) (by simp)).2.2
  obtain ⟨he, hr⟩ := holds_of_inBlock_binding 0 hin
  rw [cut] at valid safe hset
  rw [firstWord_stable he ⟨entry, List.mem_cons_self, hr⟩ valid safe]
  exact hset

theorem or_le {α : Type} {μ : MeasureTheory.OuterMeasure α} {P Q : α → Prop} {p q : ℝ≥0∞}
    (hp : μ {y | P y} ≤ p) (hq : μ {y | Q y} ≤ q) :
    μ {y | P y ∨ Q y} ≤ p + q :=
  (MeasureTheory.measure_union_le _ _).trans (add_le_add hp hq)

/-- Three collision events and three ways a previously fixed digest
can occur as a later answer. The budget counts all oracle domains. -/
theorem treeEvent_le {α : Type} (target : blake3.Query → Option Digest)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | TreeEvent target y.2}
      ≤ 6 * (((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256) := by
  have coll (i : Blake3Oracle) (hi : (Fintype.card (blake3.range i) : ℝ≥0∞) = 2 ^ 256) :
      (G.runRandom []).toOuterMeasure {y | y.2.HasCollision i}
        ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
    refine (digestCollision_prob_le hq i hi).trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast Nat.choose_le_choose 2
      (Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i))
  refine (or_le (or_le (coll .merkleLeaf card_range_digest.1)
    (or_le (coll .merkleSaltedLeaf card_range_digest.1) (coll .merkleNode card_range_digest.2)))
    (or_le (treeGuess_le target hq)
      (or_le (treeGuess_le leftOf hq) (treeGuess_le rightOf hq)))).trans_eq ?_
  ring

end PQZcash.Hinoki.Common
