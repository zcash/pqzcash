module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Model
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Run
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages

@[expose] public section

/-!
# The start of the sixth stage, and the work of the gates' point

Two facts about a key and a proof that the ties of the sixth stage took as hypotheses.

* **The transcript that the stage starts with is valid** (`valid_start_of_run`). It has absorbed
  the header, whose messages have 32 bytes at most, and the proof's BitZ reduction stream. A
  proof that the key's decoder returns has a stream of fewer than `2 ^ 32` bytes
  (`Key.decodeProof?_eq_some_iff`), which is what a valid transcript needs of a message.
* **The proof of work of the point that batches the gates has 64 bits at most**
  (`work_of_ringSwitchSetup?`). The number of gates of a binary circuit that `Circuit.read?`
  returns is a word of eight bytes of the circuit's own bytes (`gates_lt_of_read?`). So the
  point has 64 coordinates at most, and its work 8 bits.

Both are proved with no hypothesis.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch

variable {M : StageModel} {prover : Adversary}

/-! ## The start of the stage -/

/-- **The transcript at the start of the stage is valid**, for a proof whose BitZ reduction
stream is shorter than `2 ^ 64` bytes. -/
theorem valid_start (context : Vector UInt8 32) {proof : Proof} (grid : Grid)
    (frame : Vector UInt8 6) (compactWork : Bool) (h : proof.reduction.length < 2 ^ 64) :
    (start context proof grid frame compactWork).transcript.Valid := by
  intro e he
  change e ∈ (([] : List Transcript.Entry)
    ++ (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed)
    ++ [Transcript.Entry.absorbed proof.reduction] at he
  rw [List.nil_append] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp he
    exact lt_of_le_of_lt (BitzTie.length_le_of_mem_header hmessage) (by norm_num)
  · rw [List.mem_singleton.mp he]
    exact h

/-- **The transcript at the start of the stage is valid, for the stages of an accepted run.**
The proof is one that the key's decoder returned, so its streams fit in four bytes. -/
theorem valid_start_of_run {O : blake3.Tables} {key : Key} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hrun : s.Checked O key M prover publicInputs bytes)
    (context : Vector UInt8 32) (grid : Grid) (frame : Vector UInt8 6) (compactWork : Bool) :
    (start context s.proof grid frame compactWork).transcript.Valid := by
  exact valid_start context grid frame compactWork
    hrun.fits

/-! ## The number of gates -/

/-- The number that `width` bytes spell is below `256 ^ width`. -/
theorem numberAt_lt (bytes : ByteArray) (position width : ℕ) :
    numberAt bytes position width < 256 ^ width := by
  induction width generalizing position with
  | zero => exact Nat.one_pos
  | succ width ih =>
    have hbyte : byteAt bytes position < 256 := by
      unfold byteAt
      exact UInt8.toNat_lt _
    have hrest := ih (position + 1)
    rw [numberAt, pow_succ]
    omega

/-- A word of eight bytes is below `2 ^ 64`. -/
theorem wordAt_lt (bytes : ByteArray) (position : ℕ) : wordAt bytes position < 2 ^ 64 := by
  unfold wordAt
  split
  · unfold load
    exact UInt64.toNat_lt _
  · exact lt_of_lt_of_le (numberAt_lt bytes position 8) (by norm_num)

/-- **A circuit that `Circuit.read?` returns has fewer than `2 ^ 64` gates**: their number is a
word of the circuit's bytes. -/
theorem gates_lt_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : c.gates < 2 ^ 64 := by
  unfold Circuit.read? at h
  obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨bindingsAt, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨placement, last⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨htest, h⟩ := Option.ite_none_right_eq_some.mp h
  rw [Option.some.injEq] at h
  rw [← h]
  show binary.gates < 2 ^ 64
  rw [← htest.2.2.1]
  exact wordAt_lt _ _

/-- The number of rounds for fewer than `2 ^ k` terms is `k` at most. -/
theorem arity_le {n k : ℕ} (h : n ≤ 2 ^ k) : arity n ≤ k := by
  unfold arity
  rw [Nat.size_le]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- **The proof of work of the point that batches the gates has 64 bits at most**, for the
binary circuit that the stage takes from a key. -/
theorem work_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    arity (3 * arity c.gates) ≤ 64 := by
  have hgates : c.gates < 2 ^ 64 := by
    unfold Key.ringSwitchSetup? at hsetup
    obtain ⟨layout, -, hsetup⟩ := Option.bind_eq_some_iff.mp hsetup
    split at hsetup
    · rw [Option.some.injEq] at hsetup
      rw [← hsetup] at hcircuit
      exact absurd hcircuit (by simp)
    · obtain ⟨c', hread, hsetup⟩ := Option.map_eq_some_iff.mp hsetup
      rw [← hsetup, Option.some.injEq] at hcircuit
      rw [← hcircuit]
      exact gates_lt_of_read? hread
  have harity : arity c.gates ≤ 64 := arity_le hgates.le
  exact arity_le (by omega)

end PQZcash.Hinoki.Composition.RingSwitchTie
