module

public import PQZcash.Hinoki.Soundness.Beep
public import PQZcash.Hinoki.Soundness.Beep.Batch

@[expose] public section

/-!
# Tests that are computed for the sets of the opening

The sets of the opening's challenges are sets of messages and points (`Beep.listOf`,
`Beep.bindingSet`, `Beep.batchSet`). This file decides membership in those whose list is the
list of a word of the first level, by functions that are computed, each with the lemma that it
decides membership.

* `inListOf p word message`: the message is in the word's list (`inListOf_iff`).
* `bindingSetTest p word points`: the points are in the binding set of the word, by a search for
  two different messages of the list with the same evaluations there (`bindingSetTest_iff`).
* `batchSetTest list n weights target rows claims gamma`: the challenges are in the set of a
  batch, for a list given by a test that takes only messages of `n` words, by a search for a
  message of the list that the batch lets through (`batchSetTest_iff`).

The searches go through every message of `2 ^ packedLog` words (`findMessage`). They are
programs, not decoders that one could run at a policy's sizes.
-/

namespace PQZcash.Hinoki.Beep

open PQZcash.Fields BF128Ghash PQZcash.Coding

/-- **Whether a message is in the list of a word**, computed: it has `2 ^ packedLog` words, and
its codeword agrees with the word at all positions but as many as the threshold leaves outside,
with the agreement counted along the positions (`countAgreement`). -/
def inListOf (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (message : List F128) : Bool :=
  decide (message.length = 2 ^ p.packedLog
    ∧ (Johnson.firstCode p).positions
        - (Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).outside
      ≤ countAgreement
          (Johnson.codeword (NovelBasis.new (· * ·) p.packedLog) (Johnson.firstCode p) message)
          word)

/-- The computed test of the list is membership in the list. -/
theorem inListOf_iff {p : Policy} {word : Fin (Johnson.firstCode p).positions → List F128}
    {message : List F128} : inListOf p word message = true ↔ message ∈ listOf p word := by
  simp only [inListOf, decide_eq_true_eq, countAgreement_eq, listOf, Set.mem_ofPred_eq]

/-- **Whether two points are in the binding set of a word**, computed: there are two of them, and
a search through the messages of `2 ^ packedLog` words finds one of the list for which a second
search finds another of the list with the same evaluations at the points. -/
def bindingSetTest (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (points : List F128) : Bool :=
  decide (points.length = 2)
    && (findMessage (fun message => inListOf p word message
      && (findMessage (fun other => inListOf p word other && decide (message ≠ other)
        && decide (evaluationsAt p points message = evaluationsAt p points other))
        (2 ^ p.packedLog)).isSome) (2 ^ p.packedLog)).isSome

/-- **The computed test of the binding set is membership in it.** -/
theorem bindingSetTest_iff {p : Policy} {word : Fin (Johnson.firstCode p).positions → List F128}
    {points : List F128} : bindingSetTest p word points = true ↔ points ∈ bindingSet p word := by
  unfold bindingSetTest bindingSet
  simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlength, hfound⟩
    obtain ⟨message, hmessage⟩ := Option.isSome_iff_exists.mp hfound
    have hm := (findMessage_spec hmessage).2
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hlist, hinner⟩ := hm
    obtain ⟨other, hother⟩ := Option.isSome_iff_exists.mp hinner
    have h := (findMessage_spec hother).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨hlength, message, inListOf_iff.mp hlist, other, inListOf_iff.mp h.1.1, h.1.2, h.2⟩
  · rintro ⟨hlength, message, hmessage, other, hother, hne, heq⟩
    refine ⟨hlength, isSome_findMessage hmessage.1 ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨inListOf_iff.mpr hmessage, isSome_findMessage hother.1 ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨inListOf_iff.mpr hother, hne⟩, heq⟩

/-- **Whether challenges are in the set of a batch**, computed, for a list given by a test: there
are as many as the claims, and a search through the messages of `n` words finds one that the test
takes, that does not satisfy the claims, and that satisfies the batched claim. -/
def batchSetTest (list : List F128 → Bool) (n : ℕ) (weights : List F128) (target : F128)
    (rows : List (List F128)) (claims gamma : List F128) : Bool :=
  decide (gamma.length = rows.length + 1)
    && (findMessage (fun message => list message
      && decide (¬(dot (· * ·) weights message = target
          ∧ rows.map (dot (· * ·) · message) = claims)
        ∧ dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
          = gamma.headD 0 * target + dot (· * ·) gamma.tail claims)) n).isSome

/-- **The computed test of a batch's set is membership in it**, for a test of the list that takes
exactly its messages, all of which have `n` words. -/
theorem batchSetTest_iff {list : List F128 → Bool} {listSet : Set (List F128)} {n : ℕ}
    (hlist : ∀ message, list message = true ↔ message ∈ listSet)
    (hlength : ∀ message ∈ listSet, message.length = n) (weights : List F128) (target : F128)
    (rows : List (List F128)) (claims gamma : List F128) :
    batchSetTest list n weights target rows claims gamma = true
      ↔ gamma ∈ batchSet listSet weights target rows claims := by
  unfold batchSetTest batchSet
  simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hgamma, hfound⟩
    obtain ⟨message, hmessage⟩ := Option.isSome_iff_exists.mp hfound
    have h := (findMessage_spec hmessage).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨hgamma, message, (hlist message).mp h.1, h.2⟩
  · rintro ⟨hgamma, message, hmessage, hbatch⟩
    refine ⟨hgamma, isSome_findMessage (hlength message hmessage) ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(hlist message).mpr hmessage, hbatch⟩

/-- **Whether challenges are in the set of the batch of the binding points**, computed: the set of
a batch for the list of the first level's word (`batchSetTest` with `inListOf`). This is the set
of the round `batch` of the analysis. -/
def listBatchSetTest (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (weights : List F128) (target : F128) (rows : List (List F128)) (claims gamma : List F128) :
    Bool :=
  batchSetTest (inListOf p word) (2 ^ p.packedLog) weights target rows claims gamma

/-- The computed test of the set of the batch of the binding points is membership in it. -/
theorem listBatchSetTest_iff {p : Policy} {word : Fin (Johnson.firstCode p).positions → List F128}
    (weights : List F128) (target : F128) (rows : List (List F128)) (claims gamma : List F128) :
    listBatchSetTest p word weights target rows claims gamma = true
      ↔ gamma ∈ batchSet (listOf p word) weights target rows claims :=
  batchSetTest_iff (fun _ => inListOf_iff) (fun _ h => h.1) weights target rows claims gamma

end PQZcash.Hinoki.Beep
