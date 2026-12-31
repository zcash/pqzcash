module

public import PQZcash.Hinoki.Common.Handoff
import Mathlib.Data.List.TakeWhile

@[expose] public section

/-!
# The ring-switch trace frame

A grouped trace contains 128 field elements, hence 2048 bytes. The
decoder can distinguish it from every shorter entry. After this frame
the adapter copies the remaining messages unchanged.
-/

namespace PQZcash.Hinoki.Common.Wire

open Transcript (Entry)

def unpack (width : ℕ) : ℕ → List UInt8 → History
  | 0, _ => []
  | n + 1, bytes => .absorbed (bytes.take width) :: unpack width n (bytes.drop width)

theorem unpack_group {xs : History} {width : ℕ}
    (h : ∀ e ∈ xs, (e.tag == 0 && e.payload.length == width) = true) :
    (grouped xs).payload.length = xs.length * width ∧
      unpack width xs.length (grouped xs).payload = xs := by
  induction xs with
  | nil => simp [grouped, Entry.payload, unpack]
  | cons e xs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨size, eq⟩ := ih h.2
    cases e with
    | sampled _ => simp [Entry.tag] at h
    | absorbed bytes =>
      have hb : bytes.length = width := by simpa [Entry.tag, Entry.payload] using h.1
      change (bytes ++ (grouped xs).payload).length = (xs.length + 1) * width ∧
        unpack width (xs.length + 1) (bytes ++ (grouped xs).payload) = _
      rw [List.length_append, size, hb, Nat.add_mul, one_mul, Nat.add_comm width,
        unpack, List.take_left' hb, List.drop_left' hb, eq]
      exact ⟨rfl, rfl⟩

def untrace : History → History
  | [] => []
  | e :: xs =>
    if e.payload.length = 2048 then unpack 16 128 e.payload ++ xs else e :: untrace xs

def Short (xs : History) : Prop := ∀ e ∈ xs, e.payload.length < 2048

private theorem trace_run {e : Entry} {xs : History}
    (he : (e.tag == 0 && e.payload.length == 16) = true)
    (hr : ((xs.take 127).takeWhile fun x => x.tag == 0 && x.payload.length == 16).length = 127) :
    (e :: xs.take 127).length = 128 ∧
      ∀ x ∈ e :: xs.take 127, (x.tag == 0 && x.payload.length == 16) = true := by
  let p := fun x : Entry => x.tag == 0 && x.payload.length == 16
  have hp : (xs.take 127).takeWhile p <+: xs.take 127 := List.takeWhile_prefix _
  have hl := hp.length_le
  change ((xs.take 127).takeWhile p).length = 127 at hr
  have ht : (xs.take 127).length = 127 :=
    le_antisymm (List.length_take_le _ _) (hr.symm.le.trans hl)
  have all := hp.eq_of_length (hr.trans ht.symm)
  exact ⟨by rw [List.length_cons, ht], List.forall_mem_cons.mpr
    ⟨he, List.takeWhile_eq_self_iff.mp all⟩⟩

theorem untrace_traces {xs : History} {fuel : ℕ} (h : Short xs) (hf : xs.length ≤ fuel) :
    untrace (traces fuel xs) = xs := by
  induction fuel generalizing xs with
  | zero => cases xs <;> simp_all [traces, untrace]
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons e xs =>
      rw [traces]
      split
      · rename_i hr
        obtain ⟨he, hxs⟩ := Bool.and_eq_true_iff.mp hr
        obtain ⟨len, all⟩ := trace_run he (beq_iff_eq.mp hxs)
        obtain ⟨size, eq⟩ := unpack_group all
        rw [len] at size eq
        rw [untrace, ite_eq_left size, eq, List.cons_append, List.take_append_drop]
      · unfold Short at h
        rw [List.forall_mem_cons] at h
        rw [untrace, ite_eq_right h.1.ne, ih h.2 (Nat.le_of_succ_le_succ hf)]

/-- Recover the entire logical ring-switch query in the absence of
a handoff failure. Both BitZ hash calls are charged to the log. -/
theorem ring_input_inj {log : blake3.Log} (safe : ¬ HandoffFailure log)
    {O attempts r layout frame ctx ctx' proof proof' xs ys} {b b' : Block}
    {tail tail' : History} {a a' : Option ℕ}
    (h : Finished O attempts r layout frame ctx proof xs)
    (h' : Finished O attempts r layout frame ctx' proof' ys)
    (hx : Sized (reduction r layout.folds xs)) (hy : Sized (reduction r layout.folds ys))
    (l : ⟨⟨.transcript, digestInput r layout xs⟩, b⟩ ∈ log)
    (l' : ⟨⟨.transcript, digestInput r layout ys⟩, b'⟩ ∈ log)
    (ht : Short tail) (ht' : Short tail') (ha : Request a) (ha' : Request a')
    (hl : Sized (ring r (Transcript.half b) (ringHistory r layout frame ctx proof tail)))
    (hr : Sized (ring r (Transcript.half b') (ringHistory r layout frame ctx' proof' tail')))
    (eq : input .ringSwitch (ring r (Transcript.half b)
        (ringHistory r layout frame ctx proof tail)) a =
      input .ringSwitch (ring r (Transcript.half b')
        (ringHistory r layout frame ctx' proof' tail')) a') :
    ringHistory r layout frame ctx proof tail = ringHistory r layout frame ctx' proof' tail' ∧
      a = a' := by
  have stream : proof.reduction = proof'.reduction := by
    by_contra ne
    exact safe ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, h', ne, hx, hy,
      l, l', ha, ha', hl, hr, eq⟩
  obtain ⟨_, he, rfl⟩ := input_inj hl hr ha ha' eq
  rw [ring_eq, ring_eq] at he
  obtain ⟨front, rest⟩ := List.append_inj he (by simp [withoutSeed, length_prefix])
  have headerEq := congrArg restoreSeed front
  have left := restore_prefix (r := r) (layout := layout) (frame := frame) (ctx := ctx) h.seed []
  have right := restore_prefix (r := r) (layout := layout) (frame := frame) (ctx := ctx') h'.seed []
  simp only [List.append_nil] at left right
  rw [left, right] at headerEq
  have endEq := congrArg untrace (List.cons.inj rest).2
  rw [untrace_traces ht (by simp [ringHistory]), untrace_traces ht' (by simp [ringHistory])] at endEq
  unfold bitzHeader at headerEq
  simp only [ringHistory, RingSwitch.start, Transcript.absorb, Transcript.absorbAll, Transcript.new,
    List.nil_append, headerEq, stream, endEq, and_self]

end PQZcash.Hinoki.Common.Wire
