module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point

@[expose] public section

/-!
# A computed test of the sets of a coordinate of the point that batches the equations

The set of coordinate `i` (`pointSets`) is the challenge that zeroes the fold, for the datum of
the state (`PointData`): the public inputs and the answers to the samples before the coordinate.
The datum is reached through `∃`; the test reads it back from the state's history instead.

* `cellOf?`, `inputsParses`: the public inputs that the messages of a header can spell. A
  column's length is absorbed as 8 bytes, so it is known only modulo `2 ^ 64`: the parse tries
  each length that fits. This is a search, which is a program but not one to run on a long
  history; in a real history it has one candidate for each column.
* `pointCandidates`: the data that a state can have, each checked by recomputing its state.
* `pointSetsTest`, `pointSetsTest_iff`: the test, and that it decides `pointSets`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open Pallas (eqTable foldSet tableAt ZeroBelow foldAt)

/-! ## Reading a header back -/

/-- The element of the Pallas base field that 32 bytes encode, if any. -/
def cellOf? (m : List UInt8) : Option Fp :=
  if h : m.length = ByteCodec.width Fp then
    ByteCodec.ofBytes? (⟨m.toArray, by simpa using h⟩ : Vector UInt8 (ByteCodec.width Fp))
  else none

/-- A cell of the header reads back as its element. -/
theorem cellOf?_cellBytes (x : Fp) : cellOf? (Verifier.cellBytes x) = some x := by
  have hv : ∀ v : Vector UInt8 (ByteCodec.width Fp),
      cellOf? v.toList = ByteCodec.ofBytes? v := by
    intro v
    obtain ⟨arr, harr⟩ := v
    unfold cellOf?
    rw [dite_eq_left_of_eq_true (by simp [harr])]
    rfl
  rw [Verifier.cellBytes, hv, ByteCodec.ofBytes?_toBytes]

/-- The cells of a column read back as the column. -/
theorem mapM_cellOf?_cellBytes (column : List Fp) :
    (column.map Verifier.cellBytes).mapM cellOf? = some column := by
  induction column with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, cellOf?_cellBytes, ih]

/-- **The public inputs that some messages can spell**, with `fuel` columns at most. A column's
length is known modulo `2 ^ 64` from its 8 bytes, so each length that fits is tried: a search. -/
def inputsParses : ℕ → List (List UInt8) → List (List (List Fp))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, lenMsg :: rest =>
    ((List.range (rest.length / 2 ^ 64 + 1)).map fun k => ofListLE lenMsg + k * 2 ^ 64).flatMap
      fun n =>
        if lenMsg.length = 8 ∧ n ≤ rest.length then
          match (rest.take n).mapM cellOf? with
          | some column => (inputsParses fuel (rest.drop n)).map (column :: ·)
          | none => []
        else []

/-- **The public inputs are among the parses of their messages**, with enough fuel. -/
theorem mem_inputsParses (publicInputs : List (List Fp)) :
    ∀ fuel, publicInputs.length ≤ fuel →
      publicInputs ∈ inputsParses fuel (inputsMessages publicInputs) := by
  induction publicInputs with
  | nil => intro fuel _; cases fuel <;> simp [inputsMessages, inputsParses]
  | cons column rest ih =>
    intro fuel hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hcons : inputsMessages (column :: rest)
        = encodeU64 column.length :: (column.map Verifier.cellBytes ++ inputsMessages rest) := by
      simp [inputsMessages]
    rw [hcons, inputsParses]
    have hlen : column.length ≤ (column.map Verifier.cellBytes ++ inputsMessages rest).length := by
      simp
    have hmod : ofListLE (encodeU64 column.length) = column.length % 2 ^ 64 := by
      rw [encodeU64, ofListLE_toListLE]
      norm_num
    refine List.mem_flatMap.mpr ⟨column.length, List.mem_map.mpr ⟨column.length / 2 ^ 64,
      List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlen)), by rw [hmod]; omega⟩, ?_⟩
    simp only [length_encodeU64, hlen, and_self, ↓reduceIte]
    have htake : (column.map Verifier.cellBytes ++ inputsMessages rest).take column.length
        = column.map Verifier.cellBytes := by
      simp
    have hdrop : (column.map Verifier.cellBytes ++ inputsMessages rest).drop column.length
        = inputsMessages rest := by
      simp
    rw [htake, mapM_cellOf?_cellBytes, hdrop]
    exact List.mem_map.mpr ⟨rest, ih fuel (by simp at hfuel; omega), rfl⟩


/-! ## The data of a state -/

/-- The block of a sample of 64 bytes, if the entry is one. -/
def sampledBlock? : Transcript.Entry → Option Block
  | .sampled bytes => if h : bytes.length = 64 then some ⟨bytes.toArray, by simpa using h⟩ else none
  | .absorbed _ => none

/-- The entry of a sample of 64 bytes reads back as its block. -/
theorem sampledBlock?_firstBytes (b : Block) :
    sampledBlock? (.sampled (firstBytes 64 (le_refl 64) b).toList) = some b := by
  rw [firstBytes_all]
  obtain ⟨arr, harr⟩ := b
  show (if h : _ then _ else none) = _
  rw [dite_eq_left_of_eq_true (by simp [harr])]
  rfl

/-- The samples of some blocks read back as the blocks. -/
theorem mapM_sampledBlock? (blocks : List Block) :
    (blocks.map fun b => Transcript.Entry.sampled (firstBytes 64 (le_refl 64) b).toList).mapM
      sampledBlock? = some blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simp [List.mapM_cons, sampledBlock?_firstBytes, ih]

/-- The message of an absorbed entry. -/
def absorbed? : Transcript.Entry → Option (List UInt8)
  | .absorbed m => some m
  | .sampled _ => none

/-- Absorbed messages read back as the messages. -/
theorem mapM_absorbed? (messages : List (List UInt8)) :
    (messages.map Transcript.Entry.absorbed).mapM absorbed? = some messages := by
  induction messages with
  | nil => rfl
  | cons m ms ih => simp [List.mapM_cons, absorbed?, ih]

/-- 32 bytes, as a vector, if the list has 32. -/
def vec32? (l : List UInt8) : Option (Vector UInt8 32) :=
  if h : l.length = 32 then some ⟨l.toArray, by simpa using h⟩ else none

/-- A vector of 32 bytes reads back as itself. -/
theorem vec32?_toList (v : Vector UInt8 32) : vec32? v.toList = some v := by
  obtain ⟨arr, harr⟩ := v
  unfold vec32?
  rw [dite_eq_left_of_eq_true (by simp [harr])]
  rfl

/-- A proof with the fields of the header that a state holds, and nothing else. -/
def headerOnly (root mixerSeed bindingValues : Vector UInt8 32) (nonce : UInt64) : Proof where
  root := root
  mixerSeed := mixerSeed
  bindingValues := bindingValues
  nonce := nonce
  pallas := []
  bits := ⟨Vector.replicate 25 0, []⟩
  reduction := []
  opening := []

/-- **The data that a state of coordinate `i` can have**, read back from its history: the
blocks of the last `i` samples, the seed and the nonce of the start, the fields of the header, and
each parse of the public inputs (`inputsParses`), kept if its state is the state. -/
def pointCandidates (key : Key) (i : ℕ) (s : Transcript) : List PointData :=
  match (s.history.drop (s.history.length - i)).mapM sampledBlock?,
      (s.history.take (s.history.length - i)).reverse with
  | some blocks, .absorbed nonceBytes :: .sampled seedBytes :: rest =>
    match rest.reverse.mapM absorbed?, vec32? seedBytes with
    | some msgs, some seed =>
      match vec32? (msgs.getD (msgs.length - 6) []), vec32? (msgs.getD (msgs.length - 3) []),
          vec32? (msgs.getD (msgs.length - 2) []) with
      | some root, some mixerSeed, some bindingValues =>
        ((inputsParses msgs.length ((msgs.drop 3).take (msgs.length - 9))).map fun pubs =>
          ({ publicInputs := pubs
             proof := headerOnly root mixerSeed bindingValues (UInt64.ofNat (ofListLE nonceBytes))
             seed := seed
             blocks := blocks } : PointData)).filter
          fun d => d.blocks.length == i && decide (d.state key = s)
      | _, _, _ => []
    | _, _ => []
  | _, _ => []

/-- A candidate is a datum of the state. -/
theorem of_mem_pointCandidates {key : Key} {i : ℕ} {s : Transcript} {d : PointData}
    (h : d ∈ pointCandidates key i s) : d.blocks.length = i ∧ d.state key = s := by
  unfold pointCandidates at h
  split at h
  · split at h
    · split at h
      · obtain ⟨-, hd⟩ := List.mem_filter.mp h
        simpa using hd
      · simp at h
    · simp at h
  · simp at h


/-- The public inputs have at most as many columns as their messages. -/
theorem length_le_inputsMessages (publicInputs : List (List Fp)) :
    publicInputs.length ≤ (inputsMessages publicInputs).length := by
  induction publicInputs with
  | nil => simp [inputsMessages]
  | cons column rest ih =>
    simp only [inputsMessages, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_map] at ih ⊢
    omega

/-- The six last entries of a list, by their places from the end. -/
theorem getD_six {α : Type} (P : List α) (a b c e f g dflt : α) :
    (P ++ [a, b, c, e, f, g]).getD ((P ++ [a, b, c, e, f, g]).length - 6) dflt = a
      ∧ (P ++ [a, b, c, e, f, g]).getD ((P ++ [a, b, c, e, f, g]).length - 3) dflt = e
      ∧ (P ++ [a, b, c, e, f, g]).getD ((P ++ [a, b, c, e, f, g]).length - 2) dflt = f := by
  simp only [List.length_append, List.length_cons, List.length_nil, List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_⟩
  · rw [show P.length + 6 - 6 = P.length + 0 by omega, List.getElem?_append_right (by omega)]
    simp
  · rw [show P.length + 6 - 3 = P.length + 3 by omega, List.getElem?_append_right (by omega)]
    simp
  · rw [show P.length + 6 - 2 = P.length + 4 by omega, List.getElem?_append_right (by omega)]
    simp

/-- **Every datum of a state is among its candidates**, with the same public inputs and the same
blocks. -/
theorem exists_pointCandidates (key : Key) (d : PointData) :
    ∃ d' ∈ pointCandidates key d.blocks.length (d.state key),
      d'.publicInputs = d.publicInputs ∧ d'.blocks = d.blocks := by
  obtain ⟨publicInputs, proof, seed, blocks⟩ := d
  have hhist : (({ publicInputs := publicInputs, proof := proof, seed := seed, blocks := blocks }
      : PointData).state key).history
      = ((Verifier.header key.header publicInputs proof).map Transcript.Entry.absorbed
          ++ [.sampled seed.toList, .absorbed (encodeU64 proof.nonce.toNat)])
        ++ blocks.map fun b => Transcript.Entry.sampled (firstBytes 64 (le_refl 64) b).toList := by
    rw [PointData.state, history_afterChallenges]
    rfl
  have hmsgs : Verifier.header key.header publicInputs proof
      = ([key.header.domain, key.header.circuitDigest.toList, encodeU64 key.header.logRows]
          ++ inputsMessages publicInputs)
        ++ [proof.root.toList, key.header.frame.toList, "masked binary reduction v1".toUTF8.toList,
          proof.mixerSeed.toList, proof.bindingValues.toList,
          "Halo2 BitZ masked Akita bridge v1".toUTF8.toList] := by
    simp [Verifier.header, inputsMessages]
  obtain ⟨hroot, hmix, hvalues⟩ := getD_six
    ([key.header.domain, key.header.circuitDigest.toList, encodeU64 key.header.logRows]
      ++ inputsMessages publicInputs) proof.root.toList key.header.frame.toList
    "masked binary reduction v1".toUTF8.toList proof.mixerSeed.toList proof.bindingValues.toList
    "Halo2 BitZ masked Akita bridge v1".toUTF8.toList []
  have hinputs : ((Verifier.header key.header publicInputs proof).drop 3).take
      ((Verifier.header key.header publicInputs proof).length - 9) = inputsMessages publicInputs := by
    rw [hmsgs]
    simp
  have hnonce : UInt64.ofNat (ofListLE (encodeU64 proof.nonce.toNat)) = proof.nonce := by
    rw [encodeU64, ofListLE_toListLE]
    have : proof.nonce.toNat < 256 ^ 8 := by have := proof.nonce.toNat_lt; norm_num at this ⊢; omega
    rw [Nat.mod_eq_of_lt this, UInt64.ofNat_toNat]
  refine ⟨{ publicInputs := publicInputs
            proof := headerOnly proof.root proof.mixerSeed proof.bindingValues proof.nonce
            seed := seed
            blocks := blocks }, ?_, rfl, rfl⟩
  unfold pointCandidates
  rw [hhist]
  simp only [List.length_append, List.length_map, Nat.add_sub_cancel, List.drop_left',
    List.take_left', mapM_sampledBlock?, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    mapM_absorbed?, vec32?_toList]
  have hroot' : (Verifier.header key.header publicInputs proof).getD
      ((Verifier.header key.header publicInputs proof).length - 6) [] = proof.root.toList := by
    rw [hmsgs]
    exact hroot
  have hmix' : (Verifier.header key.header publicInputs proof).getD
      ((Verifier.header key.header publicInputs proof).length - 3) [] = proof.mixerSeed.toList := by
    rw [hmsgs]
    exact hmix
  have hvalues' : (Verifier.header key.header publicInputs proof).getD
      ((Verifier.header key.header publicInputs proof).length - 2) []
        = proof.bindingValues.toList := by
    rw [hmsgs]
    exact hvalues
  rw [hroot', hmix', hvalues', vec32?_toList, vec32?_toList, vec32?_toList, hinputs, hnonce]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨publicInputs, mem_inputsParses _ _ ?_, rfl⟩, ?_⟩
  · refine (length_le_inputsMessages publicInputs).trans ?_
    rw [hmsgs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    rfl


/-! ## The test -/

/-- Whether a table is zero below a bound, checked entry by entry. -/
def zeroBelowTest (bound : ℕ) (table : ℕ → Fp) : Bool :=
  (List.range bound).all fun j => table j == 0

/-- The check decides `ZeroBelow`. -/
theorem zeroBelowTest_iff (bound : ℕ) (table : ℕ → Fp) :
    zeroBelowTest bound table = true ↔ ZeroBelow bound table := by
  simp [zeroBelowTest, ZeroBelow]

/-- **The test of the set of a coordinate of a batch** (`Pallas.foldSet`): the table is not zero
below `2 ^ (bits + 1)`, and its fold at the challenge is zero below `2 ^ bits`. -/
def foldTest (bits : ℕ) (table : ℕ → Fp) (c : Fp) : Bool :=
  !zeroBelowTest (2 ^ (bits + 1)) table && zeroBelowTest (2 ^ bits) (foldAt c table)

/-- The test decides `Pallas.foldSet`. -/
theorem foldTest_iff (bits : ℕ) (table : ℕ → Fp) (c : Fp) :
    foldTest bits table c = true ↔ c ∈ foldSet bits table := by
  simp only [Pallas.foldSet, Finset.mem_filter, Finset.mem_univ, true_and, ← zeroBelowTest_iff,
    foldTest, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true]

/-- **The test of the sets of coordinate `i` of the point** (`pointWay`): a candidate datum of the
state (`pointCandidates`) for which the challenge is in the set of the fold. The candidates come
from a search through the parses of the public inputs (`inputsParses`). -/
def pointSetsTest (key : Key) (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp)
    (i : ℕ) (log : blake3.Log) (s : Transcript) (c : Fp) : Bool :=
  (pointCandidates key i s).any fun d =>
    foldTest (arity key.relation.equations.size - i - 1)
      (tableAt (d.blocks.map pallasOfBlock) (table log s d.publicInputs)) c

/-- **The test decides the sets of a coordinate of the point.** -/
theorem pointSetsTest_iff (key : Key) (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp)
    (i : ℕ) (log : blake3.Log) (s : Transcript) (c : Fp) :
    pointSetsTest key table i log s c = true ↔ c ∈ pointSets key table i log s := by
  simp only [pointSetsTest, List.any_eq_true, foldTest_iff, pointSets, Set.mem_ofPred_eq,
    Finset.mem_coe]
  constructor
  · rintro ⟨d, hd, hc⟩
    exact ⟨d, of_mem_pointCandidates hd, hc⟩
  · rintro ⟨d, ⟨hlength, hstate⟩, hc⟩
    obtain ⟨d', hd', hinputs, hblocks⟩ := exists_pointCandidates key d
    rw [hlength, hstate] at hd'
    refine ⟨d', hd', ?_⟩
    rw [hinputs, hblocks]
    exact hc

end PQZcash.Hinoki.Composition
