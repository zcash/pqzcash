module

public import Batteries.Data.UInt
public import PQZcash.Hinoki.Beep.Opening
public import PQZcash.Hinoki.Complete.Stream

@[expose] public section

/-!
# An honest prover on the stream of the opening

The opening reads its messages from a stream and samples its challenges from its transcript,
like the stages before it (`PQZcash/Hinoki/Complete/Stream.lean`), but its state also records the
levels and the Merkle checks that it got to (`Beep.Exchange`). A prover of the opening
(`Prover`) is therefore a function of that state: what it writes on the stream from there, the
state after it, the value that the verifier gets, and the condition that the honest prover cannot
guarantee there. The state's own bytes are not read by a prover.

This file has the laws of the opening's readers for such a prover: messages of a fixed width
(`honest_pieces`, `honest_fields`, `honest_hashes`), a proof of work on an 8-byte nonce
(`honest_work`, with the condition `Stream.WorkPasses` of the stages before), sampled points
(`honest_points`), and the positions of a level's queries (`honest_positions`), whose condition is
that the samples find the positions within the verifier's limit.

## What is proved, and what is not

The laws hold for every oracle, under the conditions of the run. That a passing nonce exists, and
that the samples of a level find its positions within the limit, are not proved here.
-/

namespace PQZcash.Hinoki.Complete.BeepStream

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Beep
open PQZcash.Hinoki.Bitz (fieldBytes fieldOfBytes_fieldBytes)
open CompPoly.Bytes

/-! ## Provers -/

/-- **What a prover of the opening sends from a state**: the bytes that it writes, the state after
them (whose bytes do not count), the value that the verifier gets, and the condition under which
the verifier accepts them. -/
structure Sent (α : Type) where
  /-- The bytes that the prover writes. -/
  bytes : List UInt8
  /-- The state after them. -/
  next : Exchange
  /-- What the verifier gets. -/
  value : α
  /-- What the honest prover cannot guarantee at this state. -/
  ok : Prop

/-- **A prover of the opening**: what it sends, as a function of the state that it starts from. -/
abbrev Prover (α : Type) := Exchange → Sent α

/-- A prover that sends nothing and gives `a`. -/
def Prover.pure {α : Type} (a : α) : Prover α := fun e =>
  { bytes := [], next := e, value := a, ok := True }

/-- **Two provers in sequence**, as in `Stream.Prover.bind`. -/
def Prover.bind {α β : Type} (P : Prover α) (Q : α → Prover β) : Prover β := fun e =>
  { bytes := (P e).bytes ++ (Q (P e).value (P e).next).bytes
    next := (Q (P e).value (P e).next).next
    value := (Q (P e).value (P e).next).value
    ok := (P e).ok ∧ (Q (P e).value (P e).next).ok }

/-- **A step of the opening accepts a prover's bytes at a state**: from the state `e` with a
stream that starts with what the prover writes, if the prover's condition holds, the step accepts
with the prover's value and leaves the prover's state with the rest of the stream. -/
def HonestAt {α : Type} (O : blake3.Tables) (step : Beep.Step α) (P : Prover α) (e : Exchange) :
    Prop :=
  (P e).ok → ∀ rest : List UInt8,
    step.result O { e with bytes := (P e).bytes ++ rest }
      = .ok ((P e).value, { (P e).next with bytes := rest })

/-- **A step of the opening accepts a prover's bytes at every state.** -/
def Honest {α : Type} (O : blake3.Tables) (step : Beep.Step α) (P : Prover α) : Prop :=
  ∀ e, HonestAt O step P e

/-- A step that only returns accepts the prover that sends nothing. -/
theorem honest_pure {α : Type} (O : blake3.Tables) (a : α) :
    Honest O (Pure.pure a) (Prover.pure a) := fun _ _ _ => rfl

/-- **Steps in sequence accept provers in sequence.** -/
theorem honestAt_bind {α β : Type} {O : blake3.Tables} {step : Beep.Step α}
    {next : α → Beep.Step β} {P : Prover α} {Q : α → Prover β} {e : Exchange}
    (hP : HonestAt O step P e)
    (hQ : (P e).ok → HonestAt O (next (P e).value) (Q (P e).value) (P e).next) :
    HonestAt O (step >>= next) (P.bind Q) e := by
  rintro ⟨ha, hb⟩ rest
  rw [Step.result_bind]
  simp only [Prover.bind]
  rw [List.append_assoc, hP ha]
  exact hQ ha hb rest

/-- **Steps in sequence accept provers in sequence**, at every state. -/
theorem honest_bind {α β : Type} {O : blake3.Tables} {step : Beep.Step α}
    {next : α → Beep.Step β} {P : Prover α} {Q : α → Prover β} (hP : Honest O step P)
    (hQ : ∀ a, Honest O (next a) (Q a)) : Honest O (step >>= next) (P.bind Q) :=
  fun e => honestAt_bind (hP e) fun _ => hQ _ _

/-- A prover that sends nothing and changes the records of the state. -/
def Prover.modify (f : Exchange → Exchange) : Prover Unit := fun e =>
  { bytes := [], next := f e, value := (), ok := True }

/-- **The verifier changes its records**, if the change keeps the bytes. -/
theorem honest_modify (O : blake3.Tables) (f : Exchange → Exchange)
    (hf : ∀ e rest, f { e with bytes := rest } = { f e with bytes := rest }) :
    Honest O (modify f) (Prover.modify f) := by
  intro e _ rest
  show Except.ok ((), f { e with bytes := [] ++ rest }) = _
  rw [List.nil_append, hf]
  rfl

/-- A prover that sends nothing and gives the result of a computation of the oracles. -/
def Prover.lift {α : Type} (O : blake3.Tables) (x : Blake3Comp α) : Prover α := fun e =>
  { bytes := [], next := e, value := x.runTables O, ok := True }

/-- A computation of the oracles accepts the prover that sends nothing. -/
theorem honest_lift {α : Type} (O : blake3.Tables) (x : Blake3Comp α) :
    Honest O (liftM x) (Prover.lift O x) := fun e _ rest =>
  RingSwitch.result_lift x O { e with bytes := rest }

/-! ## Messages -/

/-- Messages of one width, written one after another, are that width times as many bytes. -/
theorem length_flatten {width : ℕ} : ∀ (messages : List (List UInt8)),
    (∀ m ∈ messages, m.length = width) → messages.flatten.length = messages.length * width
  | [], _ => by simp
  | m :: ms, h => by
    rw [List.flatten_cons, List.length_append, h m List.mem_cons_self,
      length_flatten ms fun m' hm' => h m' (List.mem_cons_of_mem _ hm'), List.length_cons]
    ring

/-- A prover that writes messages of one width, which the transcript absorbs. -/
def Prover.pieces (messages : List (List UInt8)) : Prover (List (List UInt8)) := fun e =>
  { bytes := messages.flatten, next := { e with transcript := e.transcript.absorbAll messages }
    value := messages, ok := True }

/-- **The reader of messages of a fixed width reads back what was written.** -/
theorem honest_pieces (O : blake3.Tables) {width : ℕ} (messages : List (List UInt8))
    (h : ∀ m ∈ messages, m.length = width) :
    Honest O (pieces width messages.length) (Prover.pieces messages) := by
  intro e _ rest
  have hread : readBytes (messages.length * width) (messages.flatten ++ rest)
      = some (messages.flatten, rest) := by
    rw [← length_flatten messages h, readBytes_append]
  unfold pieces
  rw [Step.result_bind, Step.result_get]
  simp only [Prover.pieces, hread, cut_flatten messages h]
  rw [Step.result_bind, Stream.result_set]
  dsimp only
  rw [Step.result_pure]

/-- A prover that writes field elements, 16 bytes each. -/
def Prover.fields (xs : List F128) : Prover (List F128) := fun e =>
  { bytes := (xs.map fieldBytes).flatten
    next := { e with transcript := e.transcript.absorbAll (xs.map fieldBytes) }
    value := xs, ok := True }

/-- **The reader of field elements reads back what was written.** -/
theorem honest_fields (O : blake3.Tables) (xs : List F128) :
    Honest O (Beep.fields xs.length) (Prover.fields xs) := by
  intro e _ rest
  have hlen : ∀ m ∈ xs.map fieldBytes, m.length = 16 := by
    intro m hm
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
    exact Bitz.length_fieldBytes x
  have h := honest_pieces O (xs.map fieldBytes) hlen e trivial rest
  rw [List.length_map] at h
  simp only [Prover.pieces] at h
  have hback : (Bitz.fieldOfBytes ∘ fieldBytes) = id := funext fieldOfBytes_fieldBytes
  unfold Beep.fields
  simp only [Prover.fields]
  rw [Step.result_bind, h]
  dsimp only
  rw [Step.result_pure, List.map_map, hback, List.map_id]

/-- The digest that the bytes of a digest are is the digest. -/
theorem digestOf_toList (d : Digest) : digestOf d.toList = d := by
  ext i hi
  simp [digestOf, List.getD_eq_getElem?_getD]

/-- A prover that writes digests, 32 bytes each. -/
def Prover.hashes (ds : List Digest) : Prover (List Digest) := fun e =>
  { bytes := (ds.map Vector.toList).flatten
    next := { e with transcript := e.transcript.absorbAll (ds.map Vector.toList) }
    value := ds, ok := True }

/-- **The reader of digests reads back what was written.** -/
theorem honest_hashes (O : blake3.Tables) (ds : List Digest) :
    Honest O (Beep.hashes ds.length) (Prover.hashes ds) := by
  intro e _ rest
  have hlen : ∀ m ∈ ds.map Vector.toList, m.length = 32 := by
    intro m hm
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hm
    simp
  have h := honest_pieces O (ds.map Vector.toList) hlen e trivial rest
  rw [List.length_map] at h
  simp only [Prover.pieces] at h
  have hback : (digestOf ∘ Vector.toList) = id := funext digestOf_toList
  unfold Beep.hashes
  simp only [Prover.hashes]
  rw [Step.result_bind, h]
  dsimp only
  rw [Step.result_pure, List.map_map, hback, List.map_id]

/-! ## Proofs of work and samples -/

/-- **A prover for a proof of work**: the nonce that the honest prover picks for the transcript
and the number of bits, in 8 bytes. Its condition is that the nonce passes there. -/
def Prover.work (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (bits : ℕ) : Prover Unit :=
  fun e =>
    { bytes := toListLE 8 (nonce e.transcript bits).toNat
      next := { e with transcript :=
        ((e.transcript.checkWork bits (nonce e.transcript bits)).runTables O).getD e.transcript }
      value := ()
      ok := Stream.WorkPasses O false e.transcript bits (nonce e.transcript bits) }

/-- **The reader of a proof of work accepts an honest prover's nonce**, if it passes. -/
theorem honest_work (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (bits : ℕ) :
    Honest O (work bits) (Prover.work O nonce bits) := by
  intro e hok rest
  obtain ⟨hfits, hpass⟩ := hok
  have hfits' : (nonce e.transcript bits).toNat < 256 ^ 8 := hfits
  obtain ⟨checked, hchecked⟩ := Option.isSome_iff_exists.mp hpass
  have hlength : (toListLE 8 (nonce e.transcript bits).toNat).length = 8 := by simp
  have hread := readBytes_append (toListLE 8 (nonce e.transcript bits).toNat) rest
  rw [hlength] at hread
  have hnonce : UInt64.ofNat (ofListLE (toListLE 8 (nonce e.transcript bits).toNat))
      = nonce e.transcript bits := by
    rw [ofListLE_toListLE_of_lt hfits', UInt64.ofNat_toNat]
  unfold work
  rw [Step.result_bind, Step.result_get]
  simp only [Prover.work, hread, hnonce]
  rw [Step.result_bind, RingSwitch.result_lift, hchecked]
  dsimp only
  rw [Stream.result_set, Option.getD_some]

/-- **A prover that sends nothing for sampled points.** -/
def Prover.points (O : blake3.Tables) : ℕ → Prover (List F128)
  | 0 => Prover.pure []
  | count + 1 => fun e =>
    { bytes := (Prover.points O count
        { e with transcript := ((e.transcript.sample 16).runTables O).2 }).bytes
      next := (Prover.points O count
        { e with transcript := ((e.transcript.sample 16).runTables O).2 }).next
      value := Bitz.fieldOfBytes ((e.transcript.sample 16).runTables O).1.toList
        :: (Prover.points O count
          { e with transcript := ((e.transcript.sample 16).runTables O).2 }).value
      ok := (Prover.points O count
        { e with transcript := ((e.transcript.sample 16).runTables O).2 }).ok }

/-- Sampling writes nothing. -/
theorem bytes_points (O : blake3.Tables) : ∀ (count : ℕ) (e : Exchange),
    (Prover.points O count e).bytes = []
  | 0, _ => rfl
  | count + 1, _ => bytes_points O count _

/-- Sampling asks nothing of the prover. -/
theorem ok_points (O : blake3.Tables) : ∀ (count : ℕ) (e : Exchange), (Prover.points O count e).ok
  | 0, _ => trivial
  | count + 1, _ => ok_points O count _

/-- Sampled points are as many as were asked for. -/
theorem length_points (O : blake3.Tables) : ∀ (count : ℕ) (e : Exchange),
    (Prover.points O count e).value.length = count
  | 0, _ => rfl
  | count + 1, _ => by
    simp only [Prover.points, List.length_cons]
    rw [length_points O count]

/-- **The verifier samples points**, as the transcript gives them. -/
theorem honest_points (O : blake3.Tables) : ∀ count, Honest O (points count) (Prover.points O count)
  | 0 => honest_pure O []
  | count + 1 => by
    intro e hok rest
    simp only [Prover.points] at hok ⊢
    have h := honest_points O count
      { e with transcript := ((e.transcript.sample 16).runTables O).2 }
      hok rest
    rw [bytes_points] at h ⊢
    unfold points
    rw [Step.result_bind, Step.result_get]
    dsimp only
    rw [Step.result_bind, RingSwitch.result_lift]
    dsimp only
    rw [Step.result_bind, Stream.result_set]
    dsimp only
    rw [Step.result_bind]
    simp only [List.nil_append] at h ⊢
    rw [h]
    dsimp only
    rw [Step.result_pure]

/-! ## The positions of a level -/

/-- **A prover that sends nothing for the positions of a level's queries**: the samples of the
transcript, each taken to its position, until `count` positions are found. Its condition is that
they are found within the samples left (`attempts`): the limit of the verifier's sampling loop is
not met. -/
def Prover.positions (O : blake3.Tables) (modulus count : ℕ) : List ℕ → ℕ → Prover (List ℕ)
  | found, 0 => fun e => { bytes := [], next := e, value := found, ok := count ≤ found.length }
  | found, attempts + 1 => fun e =>
    if count ≤ found.length then { bytes := [], next := e, value := found, ok := True }
    else
      Prover.positions O modulus count
        (insertPosition (ofListLE ((e.transcript.sample 16).runTables O).1.toList % modulus) found)
        attempts { e with transcript := ((e.transcript.sample 16).runTables O).2 }

/-- Sampling positions writes nothing. -/
theorem bytes_positions (O : blake3.Tables) (modulus count : ℕ) :
    ∀ (attempts : ℕ) (found : List ℕ) (e : Exchange),
      (Prover.positions O modulus count found attempts e).bytes = []
  | 0, _, _ => rfl
  | attempts + 1, found, e => by
    unfold Prover.positions
    split
    · rfl
    · exact bytes_positions O modulus count attempts _ _

/-- **The verifier samples the positions of a level**, as the transcript gives them, if they are
found within the limit. -/
theorem honest_positions (O : blake3.Tables) (modulus count : ℕ) :
    ∀ (attempts : ℕ) (found : List ℕ),
      Honest O (positions modulus count found attempts)
        (Prover.positions O modulus count found attempts)
  | 0, found => by
    intro e hok rest
    simp only [Prover.positions] at hok
    unfold positions
    simp only [hok, ↓reduceIte]
    rfl
  | attempts + 1, found => by
    intro e hok rest
    by_cases hc : count ≤ found.length
    · unfold positions
      simp only [Prover.positions, hc, ↓reduceIte]
      rfl
    · unfold Prover.positions at hok ⊢
      simp only [hc, ↓reduceIte] at hok ⊢
      have h := honest_positions O modulus count attempts _
        { e with transcript := ((e.transcript.sample 16).runTables O).2 } hok rest
      rw [bytes_positions, List.nil_append] at h ⊢
      unfold positions
      simp only [hc, ↓reduceIte]
      rw [Step.result_bind, Step.result_get]
      dsimp only
      rw [Step.result_bind, RingSwitch.result_lift]
      dsimp only
      rw [Step.result_bind, Stream.result_set]
      dsimp only
      exact h

/-- **What the positions of a level are**, for an honest prover: they increase, they are below
the modulus, and under the condition of the run there are as many as the level asks for. -/
theorem value_positions (O : blake3.Tables) {modulus : ℕ} (hmodulus : 0 < modulus) (count : ℕ) :
    ∀ (attempts : ℕ) (found : List ℕ) (e : Exchange), found.Pairwise (· < ·) →
      (∀ x ∈ found, x < modulus) →
      (Prover.positions O modulus count found attempts e).value.Pairwise (· < ·)
        ∧ (∀ x ∈ (Prover.positions O modulus count found attempts e).value, x < modulus)
        ∧ ((Prover.positions O modulus count found attempts e).ok →
          count ≤ (Prover.positions O modulus count found attempts e).value.length)
  | 0, found, e, hinc, hlt => ⟨hinc, hlt, id⟩
  | attempts + 1, found, e, hinc, hlt => by
    unfold Prover.positions
    split
    · rename_i hc
      exact ⟨hinc, hlt, fun _ => hc⟩
    · refine value_positions O hmodulus count attempts _ _ (pairwise_insertPosition hinc) ?_
      intro x hx
      rcases mem_insertPosition.mp hx with hx | hx
      · rw [hx]
        exact Nat.mod_lt _ hmodulus
      · exact hlt x hx

/-- **The positions of a level are as many as it asks for**, under the condition of the run, if
no more were found before. -/
theorem length_positions (O : blake3.Tables) (modulus count : ℕ) :
    ∀ (attempts : ℕ) (found : List ℕ) (e : Exchange), found.length ≤ count →
      (Prover.positions O modulus count found attempts e).ok →
      (Prover.positions O modulus count found attempts e).value.length = count
  | 0, found, e, hle, hok => by
    simp only [Prover.positions] at hok ⊢
    omega
  | attempts + 1, found, e, hle, hok => by
    unfold Prover.positions at hok ⊢
    split at hok
    · rename_i hc
      simp only [hc, ↓reduceIte]
      omega
    · rename_i hc
      simp only [hc, ↓reduceIte]
      refine length_positions O modulus count attempts _ _ ?_ hok
      have := length_insertPosition_le
        (ofListLE ((e.transcript.sample 16).runTables O).1.toList % modulus) found
      omega

/-- Lists of one width, written one after another, are that width times as many entries. -/
theorem length_flatten' {α : Type} {width : ℕ} : ∀ (pieces : List (List α)),
    (∀ m ∈ pieces, m.length = width) → pieces.flatten.length = pieces.length * width
  | [], _ => by simp
  | m :: ms, h => by
    rw [List.flatten_cons, List.length_append, h m List.mem_cons_self,
      length_flatten' ms fun m' hm' => h m' (List.mem_cons_of_mem _ hm'), List.length_cons]
    ring

/-! ## Refusals -/

/-- **A prover with a condition more**: the verifier refuses where `c` holds, which the honest
prover cannot rule out (a sampled challenge). -/
def Prover.unless {α : Type} (c : Prop) (P : Prover α) : Prover α := fun e =>
  { P e with ok := ¬c ∧ (P e).ok }

/-- **A refusal that an honest prover's run does not meet**, as a condition of the run. -/
theorem honest_unless {α : Type} {O : blake3.Tables} (c : Prop) [Decidable c] (reason : Reason)
    {step : Beep.Step α} {P : Prover α} (h : Honest O step P) :
    Honest O (if c then refuseFor reason else step) (Prover.unless c P) := by
  intro e hok rest
  obtain ⟨hc, hok⟩ := hok
  simp only [hc, ↓reduceIte]
  exact h e hok rest

/-! ## A fixed rest of the stream -/

/-- **A step of the opening accepts a prover's bytes at a state, before a given rest of the
stream.** The opening's last test is that nothing is left, so its law is for one rest only. -/
def HonestRest {α : Type} (O : blake3.Tables) (step : Beep.Step α) (P : Prover α) (e : Exchange)
    (rest : List UInt8) : Prop :=
  (P e).ok →
    step.result O { e with bytes := (P e).bytes ++ rest }
      = .ok ((P e).value, { (P e).next with bytes := rest })

/-- A law for every rest is a law for each. -/
theorem HonestAt.rest {α : Type} {O : blake3.Tables} {step : Beep.Step α} {P : Prover α}
    {e : Exchange} (h : HonestAt O step P e) (rest : List UInt8) : HonestRest O step P e rest :=
  fun hok => h hok rest

/-- **Steps in sequence accept provers in sequence**, before a given rest of the stream. -/
theorem honestRest_bind {α β : Type} {O : blake3.Tables} {step : Beep.Step α}
    {next : α → Beep.Step β} {P : Prover α} {Q : α → Prover β} {e : Exchange} {rest : List UInt8}
    (hP : HonestAt O step P e)
    (hQ : (P e).ok → HonestRest O (next (P e).value) (Q (P e).value) (P e).next rest) :
    HonestRest O (step >>= next) (P.bind Q) e rest := by
  rintro ⟨ha, hb⟩
  rw [Step.result_bind]
  simp only [Prover.bind]
  rw [List.append_assoc, hP ha]
  exact hQ ha hb

/-- **The test that nothing is left accepts at the end of the stream.** -/
theorem honestRest_leftover {α : Type} (O : blake3.Tables) (a : α) (e : Exchange) :
    HonestRest O (get >>= fun e => if e.bytes.isEmpty then Pure.pure a else refuseFor .leftover)
      (Prover.pure a) e [] := by
  intro _
  rw [Step.result_bind, Step.result_get]
  rfl

end PQZcash.Hinoki.Complete.BeepStream
