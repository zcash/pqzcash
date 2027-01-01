module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
public import PQZcash.Hinoki.Soundness.Join.Opening.Stable

@[expose] public section

/-!
# The roots that the opening's own transcripts hold

The opening's step ends with an unstable extraction as one of its ways to go wrong
(`Beep.Join.Unstable`): a later query changed the word that a root commits to. The events of
two queries of the composition (`PQZcash/Hinoki/Soundness/Composition/Verifier/Pairs.lean`)
have it for a cut of the log at a query that holds the proof's commitment, the query of a
sample or of a digest (`events_of_unstable_of_root`), with `rootOf` for the root that a query
holds. The ties of the opening need two more roots, and a cut of another form.

## What this adds

* The block of the binding points is sampled from the transcript of the witness binding,
  which holds the proof's root but no commitment, so `rootOf` reads no root from it.
* The opening has a second root, of its second level, which its own transcript absorbs after
  the folds of the first level.

`ownRootOf offset` reads both from the bytes of a query to the transcript oracle, at a fixed
place: after the first 9 bytes for the transcript of the witness binding, which absorbs the
proof's root first, and after `offset` bytes for the opening's transcript. It gives one digest
for a query, so `DigestGuess (ownRootOf offset)` is one more event of two queries, with the
chance of `digestGuess_prob_le` (`ownRoot_prob_le`). It is not among the eight of
`pairEvents`.

`events_of_unstable_at`: cut a log at a query to the transcript oracle. If that query or a
query before it holds the root, by a reading `targetOf`, an unstable extraction from the log
before the cut is a collision of the salted leaf oracle or of the node oracle, or a
`DigestGuess` for `targetOf`, for the left half or for the right half of a node. The cut may be
at the work of a block, where the query that holds the root is the digest's, before the cut.

## What is proved, and what is not

Proved: the bound, for every computation with a budget, the lemmas on what a query holds, and
`events_of_unstable_at`, for any reading. Not proved here: the number of bytes of the
opening's messages before its second root, which `ownRootOf` takes as `offset`. It is
`secondRootOffset`, in `PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/SecondRoot.lean`.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (digestOf)
open Beep.Join (Unstable)
open scoped ENNReal

/-! ## The root at a fixed place of a query -/

/-- The root that an input of the transcript oracle holds, for the opening's own transcripts:
for the transcript of the witness binding the 32 bytes after the first 9, and for the
opening's transcript the 32 bytes after `offset`. -/
def ownRootOfInput (offset : ℕ) (input : Context × List UInt8) : Option Digest :=
  match input.1 with
  | .witnessBinding => some (digestOf (input.2.drop 9))
  | .opening => some (digestOf (input.2.drop offset))
  | _ => none

/-- **The root that a query of the opening's own transcripts holds**: the proof's root, in a
query from the transcript of the witness binding, and the opening's second root, in a query
from the opening's transcript. Other queries hold none. -/
def ownRootOf (offset : ℕ) : blake3.Query → Option Digest
  | ⟨.transcript, input⟩ => ownRootOfInput offset input
  | _ => none

/-- The digest that 32 bytes are, with more bytes after them. -/
theorem digestOf_append (root : Digest) (rest : List UInt8) :
    digestOf (root.toList ++ rest) = root := by
  refine Vector.ext fun i hi => ?_
  have hlength : i < root.toList.length := by rw [Vector.length_toList]; exact hi
  rw [digestOf, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hlength, List.getElem?_eq_getElem hlength, Option.getD_some,
    Vector.getElem_toList]

/-- The bytes of the history of a transcript that absorbed a root after other messages: those
of the messages before, the 9 bytes that frame the root, the root, and what follows. -/
theorem encode_absorbed_root (pre post : List Transcript.Entry) (root : Digest) :
    ∃ frame rest : List UInt8, frame.length = 9
      ∧ Transcript.encode (pre ++ .absorbed root.toList :: post)
        = Transcript.encode pre ++ (frame ++ (root.toList ++ rest)) := by
  refine ⟨0 :: encodeU64 root.toList.length, Transcript.encode post, by simp [length_encodeU64],
    ?_⟩
  simp [Transcript.encode, Transcript.Entry.bytes, Transcript.Entry.tag,
    Transcript.Entry.payload]

/-- The 32 bytes of a root that a transcript absorbed, in the bytes of its history and whatever
follows them: they come after the bytes of the messages before and 9 more. -/
theorem digestOf_drop_encode (pre post : List Transcript.Entry) (root : Digest)
    (tail : List UInt8) :
    digestOf ((Transcript.encode (pre ++ .absorbed root.toList :: post) ++ tail).drop
      ((Transcript.encode pre).length + 9)) = root := by
  obtain ⟨frame, rest, hframe, hencode⟩ := encode_absorbed_root pre post root
  rw [hencode, List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_assoc,
    ← hframe, ← List.length_append, List.drop_left]
  exact digestOf_append root _

/-- **The transcript of the witness binding holds the root that it absorbed first**, in the
query of a sample. -/
theorem ownRootOf_binding (offset : ℕ) {s : Transcript} (hcontext : s.context = .witnessBinding)
    {root : Digest} {post : List Transcript.Entry}
    (hhistory : s.history = .absorbed root.toList :: post) (len : ℕ) :
    ownRootOf offset ⟨.transcript, s.sampleQuery len⟩ = some root := by
  change ownRootOfInput offset (s.context, Transcript.encode s.history ++ _) = _
  rw [ownRootOfInput, hcontext, hhistory]
  exact congrArg some (digestOf_drop_encode [] post root _)

/-- **The opening's transcript holds the root that it absorbed** after messages of
`offset - 9` bytes, in the query of a sample and in the query of a digest. -/
theorem ownRootOf_opening {offset : ℕ} {s : Transcript} (hcontext : s.context = .opening)
    {root : Digest} {pre post : List Transcript.Entry}
    (hhistory : s.history = pre ++ .absorbed root.toList :: post)
    (hoffset : (Transcript.encode pre).length + 9 = offset) (len : ℕ) :
    ownRootOf offset ⟨.transcript, s.sampleQuery len⟩ = some root
      ∧ ownRootOf offset ⟨.transcript, s.digestQuery⟩ = some root := by
  constructor
  · change ownRootOfInput offset (s.context, Transcript.encode s.history ++ _) = _
    rw [ownRootOfInput, hcontext, hhistory, ← hoffset]
    exact congrArg some (digestOf_drop_encode pre post root _)
  · change ownRootOfInput offset (s.context, Transcript.encode s.history) = _
    rw [ownRootOfInput, hcontext, hhistory, ← hoffset]
    have h := digestOf_drop_encode pre post root []
    rw [List.append_nil] at h
    exact congrArg some h

/-! ## The event -/

/-- **A hash that is a root of the opening's own transcripts.** A computation with `budget`
queries gets a Merkle hash that is the root which an earlier query from the transcript of the
witness binding or from the opening's holds, at its fixed place, with probability at most
`C(budget, 2) / 2 ^ 256`. -/
theorem ownRoot_prob_le {α : Type} (offset : ℕ) {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | DigestGuess (ownRootOf offset) y.2}
      ≤ bound (pairError budget) :=
  (digestGuess_prob_le (ownRootOf offset) hq).trans (choose_div_le_pairError hbudget)

/-! ## An unstable extraction, at a cut where the root is held -/

/-- A digest fixed at a cut is the root or a child in an earlier node
query. It remains a target after any later queries. -/
theorem fixedDigest_mem_guessTargets {targetOf : blake3.Query → Option Digest}
    {before : blake3.Log} {e : Σ x : blake3.Query, blake3.range x.1} {root : Digest}
    (hroot : ∃ entry ∈ e :: before, targetOf entry.1 = some root) (later : blake3.Log) :
    ∀ digest : Digest, digest ∈ Beep.fixedDigests before root →
      digest ∈ guessTargets targetOf (later ++ e :: before)
        ∨ digest ∈ guessTargets leftOf (later ++ e :: before)
        ∨ digest ∈ guessTargets rightOf (later ++ e :: before) := by
  intro digest hdigest
  rcases List.mem_cons.mp hdigest with rfl | hdigest
  · obtain ⟨entry, hentry, htarget⟩ := hroot
    exact .inl (List.mem_filterMap.mpr ⟨entry, List.mem_append_right _ hentry, htarget⟩)
  · obtain ⟨⟨bytes, parent⟩, hentry, hhalf⟩ := List.mem_flatMap.mp hdigest
    have hin : (⟨⟨.merkleNode, bytes⟩, parent⟩ : Σ x : blake3.Query, blake3.range x.1)
        ∈ later ++ e :: before :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (OracleSpec.Log.mem_entriesOf.mp hentry))
    unfold Beep.halvesList at hhalf
    split at hhalf
    · rename_i children hchildren
      rcases List.mem_cons.mp hhalf with rfl | hhalf
      · exact .inr (.inl (List.mem_filterMap.mpr ⟨_, hin, by
          change (Beep.halves bytes).map (·.1) = _
          rw [hchildren, Option.map_some]⟩))
      · rw [List.mem_singleton] at hhalf
        subst hhalf
        exact .inr (.inr (List.mem_filterMap.mpr ⟨_, hin, by
          change (Beep.halves bytes).map (·.2) = _
          rw [hchildren, Option.map_some]⟩))
    · exact absurd hhalf (by simp)

/-- **An unstable extraction is one of the events**, at a cut where the root is held. Cut a
log, which the oracles answered as it says, at a query to the transcript oracle, and suppose
that this query or one before it holds the root, by the reading `targetOf`. If the Merkle
extraction for the root is unstable from the log before the cut, then the log has a collision
of the salted leaf oracle or of the node oracle, or a Merkle hash in it is the root that an
earlier query holds, or the left or the right half of an earlier query to the node oracle. -/
theorem events_of_unstable_at {O : blake3.Tables} (targetOf : blake3.Query → Option Digest)
    {before after : blake3.Log} {e : Σ x : blake3.Query, blake3.range x.1} {root : Digest}
    (he : e.1.1 = .transcript) (hroot : ∃ entry ∈ e :: before, targetOf entry.1 = some root)
    (hlog : ∀ e' ∈ after ++ e :: before, O e'.1.1 e'.1.2 = e'.2)
    (h : Unstable O before (after ++ [e]) root) :
    (after ++ e :: before).HasCollision .merkleSaltedLeaf
      ∨ (after ++ e :: before).HasCollision .merkleNode
      ∨ DigestGuess targetOf (after ++ e :: before)
      ∨ DigestGuess leftOf (after ++ e :: before)
      ∨ DigestGuess rightOf (after ++ e :: before) := by
  have hkeys : before.keys ++ (after ++ [e]).keys ⊆ (after ++ e :: before).keys := fun x hx => by
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact Or.inl (hasCollision_of_collision hlog hkeys collision)
  · exact Or.inr (Or.inl (hasCollision_of_collision hlog hkeys collision))
  · obtain ⟨⟨i, t⟩, hmem, -, hhit⟩ := hit
    -- The query that hit is a Merkle query, so it is not the query of the cut.
    have hlater : (⟨i, t⟩ : blake3.Query) ∈ after.keys := by
      rw [List.keys_append, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hmem
      · have hquery : (⟨i, t⟩ : blake3.Query) = e.1 := by simpa [List.keys] using hmem
        have hi : i = .transcript := by rw [← he, ← hquery]
        subst hi
        exact absurd hhit (by simp [Beep.digestTargets])
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hlater
    obtain ⟨first, later, hsplit⟩ := List.append_of_mem hr
    have hanswer : O i t = r := hlog _ (List.mem_append_left _ hr)
    have hwhole : after ++ e :: before
        = first ++ (⟨⟨i, t⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: (later ++ e :: before) := by
      rw [hsplit, List.append_assoc]
      rfl
    have hdigest := fixedDigest_mem_guessTargets hroot later
    rw [hanswer] at hhit
    cases i
    case merkleSaltedLeaf =>
      rcases hdigest r hhit with h | h | h
      · exact .inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩))
      · exact .inr (.inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨first, _, r, _, hwhole, h⟩)))
    case merkleNode =>
      rcases hdigest r hhit with h | h | h
      · exact .inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩))
      · exact .inr (.inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨first, _, r, _, hwhole, h⟩)))
    all_goals exact absurd hhit (by simp [Beep.digestTargets])

end PQZcash.Hinoki.Composition.Opening
