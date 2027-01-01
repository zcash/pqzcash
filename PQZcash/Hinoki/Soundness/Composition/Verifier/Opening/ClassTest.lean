module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.BindingTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Positions
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.FoldPoints
public import PQZcash.Hinoki.Soundness.Beep.Analysis.SetsTest

@[expose] public section

/-!
# The classes of the opening's rounds and queries, decided by functions that are computed

`roundAccept` (`Opening/Class.lean`) and `queriesAccept` (`Opening/Positions.lean`) decide, under
`open Classical`, whether a block or the positions that a state samples are in the set of the
state: there is something that the state fixes (`Gives`), and the block is in the round's set for
it. This file gives both computed, with the lemma that they agree with the two at every argument,
for a parse that is a parameter.

* `fixedOf? p parse s`: what a state of the opening's transcript fixes, read back from its
  history (`fixedOf?_eq_some_iff`: it is `some d` exactly when the state gives `d`).
* `setsElementsTest`, `setsPositionsTest`: the sets of `Beep.Join.setsOf`, by the tests of the
  analysis (`setsElementsTest_iff`, `setsPositionsTest_iff`).
* `roundAcceptOf`, `queriesAcceptOf`: the twins (`roundAcceptOf_eq`, `queriesAcceptOf_eq`).

The tests of the sets are searches through every message, every set of positions and every
element of the field: programs, not tests that one could run.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open RingSwitch (PackedClaim)
open Beep (Policy Round Tier Messages header policyHeader)
open Bitz (fieldBytes)
open Beep.Join (setsOf claimOf)

/-! ## The sets of `setsOf` -/

/-- **Whether a block is in the set of a round of `setsOf`**, computed: the conditions under which
the sets are those of the analysis, and the test of the analysis's set. -/
def setsElementsTest (p : Policy) (word : Fin (Beep.Johnson.firstCode p).positions → List F128)
    (root : Digest) (values : Vector UInt8 32) (target : F128) (extended bindingPoints : List F128)
    (round : Round) (seen : Beep.Seen p) (z : List F128) : Bool :=
  decide ((∀ position, (word position).length = (Beep.Johnson.firstCode p).lanes)
      ∧ extended.length = 2 ^ p.packedLog ∧ bindingPoints.length = 2)
    && Beep.Analysis.elementsTest p word (claimOf root values target) extended bindingPoints round
      seen z

/-- The computed test of a round's set of `setsOf` is membership in it. -/
theorem setsElementsTest_iff (p : Policy)
    (word : Fin (Beep.Johnson.firstCode p).positions → List F128) (root : Digest)
    (values : Vector UInt8 32) (target : F128) (extended bindingPoints : List F128) (round : Round)
    (seen : Beep.Seen p) (z : List F128) :
    setsElementsTest p word root values target extended bindingPoints round seen z = true
      ↔ z ∈ (setsOf word root values target extended bindingPoints).elements round seen := by
  unfold setsElementsTest setsOf
  rw [Bool.and_eq_true, decide_eq_true_eq, Beep.Analysis.elementsTest_iff]
  split
  · rename_i h
    exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rename_i h
    exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h' (Set.notMem_empty z)⟩

/-- **Whether a position is in the set of a level's queries of `setsOf`**, computed. -/
def setsPositionsTest (p : Policy) (word : Fin (Beep.Johnson.firstCode p).positions → List F128)
    (root : Digest) (values : Vector UInt8 32) (target : F128) (extended bindingPoints : List F128)
    (tier : Tier) (seen : Beep.Seen p) (x : ℕ) : Bool :=
  decide ((∀ position, (word position).length = (Beep.Johnson.firstCode p).lanes)
      ∧ extended.length = 2 ^ p.packedLog ∧ bindingPoints.length = 2)
    && Beep.Analysis.positionsTest p word (claimOf root values target) extended bindingPoints tier
      seen x

/-- The computed test of a level's queries of `setsOf` is membership in their set. -/
theorem setsPositionsTest_iff (p : Policy)
    (word : Fin (Beep.Johnson.firstCode p).positions → List F128) (root : Digest)
    (values : Vector UInt8 32) (target : F128) (extended bindingPoints : List F128) (tier : Tier)
    (seen : Beep.Seen p) (x : ℕ) :
    setsPositionsTest p word root values target extended bindingPoints tier seen x = true
      ↔ x ∈ (setsOf word root values target extended bindingPoints).positions tier seen := by
  unfold setsPositionsTest setsOf
  rw [Bool.and_eq_true, decide_eq_true_eq, Beep.Analysis.positionsTest_iff]
  split
  · rename_i h
    exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rename_i h
    exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h' (Finset.notMem_empty x)⟩

/-! ## What a state fixes, read back -/

/-- The message that the entry at a place of a history absorbed, or none. -/
def absorbedAt (h : List Transcript.Entry) (i : ℕ) : List UInt8 :=
  match h[i]? with
  | some (.absorbed m) => m
  | _ => []

/-- The entries of absorbed messages, followed by more, give the messages back at their places. -/
theorem absorbedAt_append (ms : List (List UInt8)) (trail : List Transcript.Entry) {i : ℕ}
    (hi : i < ms.length) : absorbedAt (ms.map .absorbed ++ trail) i = ms[i] := by
  unfold absorbedAt
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

/-- What a state fixes, from the root, the seed and the binding evaluations that its header
holds: the target and the weights read from the messages after them, and the parse of the history
for what the exchange read. -/
def fixedOfParts (p : Policy) (parse : List Transcript.Entry → Messages) (s : Transcript)
    (root seed : Digest) (values : Vector UInt8 32) : Fixed :=
  { root := root, seed := seed, values := values
    target := Bitz.fieldOfBytes (absorbedAt s.history (6 + 2 ^ p.packedLog))
    extended := (List.range (2 ^ p.packedLog)).map fun i =>
      Bitz.fieldOfBytes (absorbedAt s.history (6 + i))
    before := parse s.history }

/-- **What a state of the opening's transcript fixes, read back from its history**: the root,
the seed, the binding evaluations and the context from the first messages of the header, the
weights for the whole committed message and the target from those after them, and what the
exchange read from the parse of the history; if the state is the opening's header for them,
followed by more entries. -/
def fixedOf? (p : Policy) (parse : List Transcript.Entry → Messages) (s : Transcript) :
    Option Fixed :=
  match digest? (absorbedAt s.history 0), digest? (absorbedAt s.history 3),
      digest? (absorbedAt s.history 4), digest? (absorbedAt s.history 5) with
  | some root, some seed, some values, some context =>
    if s = openingState p (fixedOfParts p parse s root seed values) context
        (s.history.drop (7 + 2 ^ p.packedLog)) then
      some (fixedOfParts p parse s root seed values)
    else none
  | _, _, _, _ => none

/-- **What a state fixes, read back, is what it gives.** -/
theorem fixedOf?_eq_some_iff (p : Policy) (parse : List Transcript.Entry → Messages)
    (s : Transcript) (d : Fixed) : fixedOf? p parse s = some d ↔ Gives p parse d s := by
  constructor
  · intro h
    unfold fixedOf? at h
    split at h
    · split at h
      · rename_i context _ _ _ _ hs
        cases h
        exact ⟨by simp [fixedOfParts], ⟨context, _, hs⟩, rfl⟩
      · cases h
    · cases h
  · rintro ⟨hlength, ⟨context, trail, rfl⟩, hbefore⟩
    have hheader : (header p (d.claim context) d.extended).length = 7 + 2 ^ p.packedLog := by
      simp [header, policyHeader, hlength]
      omega
    have hat : ∀ i (hi : i < (header p (d.claim context) d.extended).length),
        absorbedAt (openingState p d context trail).history i
          = (header p (d.claim context) d.extended)[i] :=
      fun i hi => absorbedAt_append _ _ hi
    have h0 := hat 0 (by omega)
    have h3 := hat 3 (by omega)
    have h4 := hat 4 (by omega)
    have h5 := hat 5 (by omega)
    have htarget := hat (6 + 2 ^ p.packedLog) (by omega)
    simp [header, policyHeader, Fixed.claim] at h0 h3 h4 h5 htarget
    have hext : ((List.range (2 ^ p.packedLog)).map fun i =>
        Bitz.fieldOfBytes (absorbedAt (openingState p d context trail).history (6 + i)))
        = d.extended := by
      refine List.ext_getElem (by simp [hlength]) fun i hi hi' => ?_
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, hat (6 + i) (by omega)]
      simp only [header, policyHeader, Fixed.claim]
      rw [List.getElem_append_left (by simp [hlength]; omega),
        List.getElem_append_right (by simp), List.getElem_map]
      · simp only [List.length_append, List.length_cons, List.length_nil]
        have : 6 + i - (4 + 2) = i := by omega
        simp only [this]
        exact Bitz.fieldOfBytes_fieldBytes _
    have htarget' : absorbedAt (openingState p d context trail).history (6 + 2 ^ p.packedLog)
        = fieldBytes d.target := by
      rw [htarget]
      simp only [show 6 + 2 ^ p.packedLog = 2 ^ p.packedLog + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [hlength])]
      simp [hlength]
    have hd : fixedOfParts p parse (openingState p d context trail) d.root d.seed d.values = d := by
      unfold fixedOfParts
      rw [hext, htarget', Bitz.fieldOfBytes_fieldBytes, ← hbefore]
    have htrail : (openingState p d context trail).history.drop (7 + 2 ^ p.packedLog) = trail := by
      rw [← hheader]
      simp [openingState]
    unfold fixedOf?
    rw [h0, h3, h4, h5]
    simp only [digest?_toList, hd, htrail, ite_true]

/-! ## The twins -/

/-- **Whether a block is in the set of a round**, computed, for a reading and what a state fixes:
the test of the round's set of `setsOf` (`roundSet`). -/
def roundSetTest {p : Policy} (read : Reading p) (round : Round) (log : blake3.Log) (d : Fixed)
    (z : List F128) : Bool :=
  setsElementsTest p (read.first log d.root) d.root d.values d.target d.extended
    (read.points log d.root d.seed) round
    ⟨d.before, if round.afterRoot then some (read.second log d.before.folded.root) else none⟩ z

/-- The computed test of a round's set is membership in `roundSet`. -/
theorem roundSetTest_iff {p : Policy} (read : Reading p) (round : Round) (log : blake3.Log)
    (d : Fixed) (z : List F128) :
    roundSetTest read round log d z = true ↔ z ∈ roundSet read round log d :=
  setsElementsTest_iff _ _ _ _ _ _ _ _ _ _

/-- **The class of a round's block, computed**: what the state fixes, read back from its history
(`fixedOf?`), and the test of the round's set for it. -/
def roundAcceptOf {p : Policy} (read : Reading p) (round : Round)
    (parse : List Transcript.Entry → Messages) (log : blake3.Log) (s : Transcript)
    (block : List F128) : Bool :=
  match fixedOf? p parse s with
  | some d => roundSetTest read round log d block
  | none => false

/-- **The computed class of a round is `roundAccept`**, at every argument. -/
theorem roundAcceptOf_eq {p : Policy} (read : Reading p) (round : Round)
    (parse : List Transcript.Entry → Messages) (log : blake3.Log) (s : Transcript)
    (block : List F128) :
    roundAcceptOf read round parse log s block = roundAccept read round parse log s block := by
  rw [Bool.eq_iff_iff, roundAccept_iff]
  unfold roundAcceptOf
  constructor
  · cases h : fixedOf? p parse s with
    | none => simp
    | some d =>
      intro hb
      exact ⟨d, (fixedOf?_eq_some_iff p parse s d).mp h,
        (roundSetTest_iff read round log d _).mp hb⟩
  · rintro ⟨d, hd, hb⟩
    rw [(fixedOf?_eq_some_iff p parse s d).mpr hd]
    exact (roundSetTest_iff read round log d _).mpr hb

/-- **The class of the tail of a block, computed**: `roundAcceptOf` at the state after the head. -/
def tailAcceptOf {p : Policy} (read : Reading p) (round : Round)
    (parse : List Transcript.Entry → Messages) (head : ℕ) (log : blake3.Log) (u : Transcript)
    (block : List F128) : Bool :=
  roundAcceptOf read round parse log (sampledWith u (block.take head)) (block.drop head)

/-- **The computed class of a tail is `tailAccept`**, at every argument. -/
theorem tailAcceptOf_eq {p : Policy} (read : Reading p) (round : Round)
    (parse : List Transcript.Entry → Messages) (head : ℕ) (log : blake3.Log) (u : Transcript)
    (block : List F128) :
    tailAcceptOf read round parse head log u block = tailAccept read round parse head log u block :=
  roundAcceptOf_eq read round parse log _ _

/-- **Whether a position is in the set of a level's queries**, computed, for a reading and what a
state fixes: the test of the level's set of `setsOf` (`positionsSet`). -/
def positionsSetTest {p : Policy} (read : Reading p) (tier : Tier) (log : blake3.Log) (d : Fixed)
    (x : ℕ) : Bool :=
  setsPositionsTest p (read.first log d.root) d.root d.values d.target d.extended
    (read.points log d.root d.seed) tier ⟨d.before, some (read.second log d.before.folded.root)⟩ x

/-- The computed test of a level's set is membership in `positionsSet`. -/
theorem positionsSetTest_iff {p : Policy} (read : Reading p) (tier : Tier) (log : blake3.Log)
    (d : Fixed) (x : ℕ) :
    positionsSetTest read tier log d x = true ↔ x ∈ positionsSet read tier log d :=
  setsPositionsTest_iff _ _ _ _ _ _ _ _ _ _

/-- **The class of a level's queries, computed**: what the state fixes, read back from its
history, and the test of each position. -/
def queriesAcceptOf {p : Policy} (read : Reading p) (tier : Tier)
    (parse : List Transcript.Entry → Messages) (log : blake3.Log) (s : Transcript)
    (found : List ℕ) : Bool :=
  match fixedOf? p parse s with
  | some d => found.all fun x => positionsSetTest read tier log d x
  | none => false

/-- **The computed class of a level's queries is `queriesAccept`**, at every argument. -/
theorem queriesAcceptOf_eq {p : Policy} (read : Reading p) (tier : Tier)
    (parse : List Transcript.Entry → Messages) (log : blake3.Log) (s : Transcript)
    (found : List ℕ) :
    queriesAcceptOf read tier parse log s found = queriesAccept read tier parse log s found := by
  rw [Bool.eq_iff_iff, queriesAccept_iff]
  unfold queriesAcceptOf
  constructor
  · cases h : fixedOf? p parse s with
    | none => simp
    | some d =>
      intro hb
      refine ⟨d, (fixedOf?_eq_some_iff p parse s d).mp h, fun x hx => ?_⟩
      exact (positionsSetTest_iff read tier log d x).mp (List.all_eq_true.mp hb x hx)
  · rintro ⟨d, hd, hb⟩
    rw [(fixedOf?_eq_some_iff p parse s d).mpr hd]
    exact List.all_eq_true.mpr fun x hx => (positionsSetTest_iff read tier log d x).mpr (hb x hx)

end PQZcash.Hinoki.Composition.Opening
