module

public import PQZcash.Hinoki.Common.Properties
import all Init.Data.String.Defs

@[expose] public section

/-!
# Decoding the S1 hash input

A complete transcript and a pending sample are distinct, even after
the same domain prefix is added. Counts and lengths fit in the u64s
in which the implementation writes them.
-/

namespace PQZcash.Hinoki.Common.Wire

open CompPoly.Bytes CompPoly.DelimitedCodec
open Transcript (Entry)

def Sized (xs : History) : Prop := ∀ e ∈ xs, e.payload.length < 2 ^ 64

def Request (size : Option ℕ) : Prop := ∀ n, size = some n → 0 < n ∧ n < 2 ^ 64

theorem read_body {xs : History} {size : Option ℕ} (h : Sized xs) (hs : Request size) :
    read (body xs size).length (body xs size) [] = (xs, size) := by
  cases size with
  | none =>
    simpa [body, Transcript.digestQuery] using read_digest ⟨.opening, xs⟩ h
  | some n => exact read_sample ⟨.opening, xs⟩ h (hs n rfl).1 (hs n rfl).2

theorem body_inj {xs ys : History} {a b : Option ℕ} (hx : Sized xs) (hy : Sized ys)
    (ha : Request a) (hb : Request b) (eq : body xs a = body ys b) :
    xs = ys ∧ a = b := by
  have h := read_body hx ha
  rw [eq, read_body hy hb] at h
  exact Prod.mk.inj h.symm

private theorem label_length (c : Context) : (label c).toUTF8.toList.length < 2 ^ 64 := by
  cases c <;> decide +kernel

private theorem label_inj (a b : Context) :
    (label a).toUTF8.toList = (label b).toUTF8.toList → a = b := by
  cases a <;> cases b <;> decide +kernel

/-- Domain separation holds for arbitrary payloads, including work queries. -/
theorem domainInput_inj {a b : Context} {x y : List UInt8}
    (h : domainInput (label a) x = domainInput (label b) y) : a = b ∧ x = y := by
  unfold domainInput at h
  dsimp only at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hlen, rest⟩ := List.append_inj h (by simp)
  obtain ⟨hl, he⟩ := List.append_inj rest
    (toListLE_inj_of_lt (by exact label_length a) (by exact label_length b) hlen)
  exact ⟨label_inj a b hl, he⟩

def input (ctx : Context) (xs : History) (size : Option ℕ) : List UInt8 :=
  domainInput (label ctx) (body xs size)

theorem input_inj {c d : Context} {xs ys : History} {a b : Option ℕ}
    (hx : Sized xs) (hy : Sized ys) (ha : Request a) (hb : Request b)
    (eq : input c xs a = input d ys b) : c = d ∧ xs = ys ∧ a = b :=
  ⟨(domainInput_inj eq).1, body_inj hx hy ha hb (domainInput_inj eq).2⟩

/-- Each vector frame contains a fixed count of fixed-width elements.
The width can be zero when the count is known. -/
theorem grouped_inj {xs ys : List (List UInt8)} {w : ℕ}
    (hx : ∀ x ∈ xs, x.length = w) (hy : ∀ y ∈ ys, y.length = w)
    (hc : xs.length = ys.length)
    (eq : grouped (xs.map Entry.absorbed) = grouped (ys.map Entry.absorbed)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hc
    | cons y ys =>
      rw [List.forall_mem_cons] at hx hy
      have e : x ++ (xs.map Entry.absorbed).flatMap Entry.payload =
          y ++ (ys.map Entry.absorbed).flatMap Entry.payload := Entry.absorbed.inj eq
      obtain ⟨rfl, t⟩ := List.append_inj e (hx.1.trans hy.1.symm)
      rw [ih hx.2 hy.2 (by simpa using hc) (congrArg Entry.absorbed t)]

variable (key : Key) (folds rows : ℕ) (p : Beep.Policy) (handoff : Thunk Digest)
  {xs : History} {size : Option ℕ}

/-- The transcript and the three tree hashes have distinct BLAKE2s personalizations. -/
theorem personalizations : [personal 'S', personal 'L', personal 'A', personal 'N'].Nodup := by
  decide +kernel

def binding (p : Beep.Policy) (rows : ℕ) (xs : History) : History :=
  policy p rows xs ++ xs.drop 4

theorem frame_binding (h : Sized xs) (hs : Request size) :
    frameQuery key folds (some p) rows handoff .witnessBinding (body xs size) =
      (body (binding p rows xs) size, false) := by
  rw [frameQuery, read_body h hs]
  all_goals first | rfl | simp

/-- The two binding samples use the root, the policy and any previous
samples. The omitted mixer seed is fixed to zero by acceptance. -/
theorem binding_input_inj {claim claim' : RingSwitch.PackedClaim} {tail tail' : History}
    {a b : Option ℕ} (hs : claim.mixerSeed = Vector.replicate 32 0)
    (hs' : claim'.mixerSeed = Vector.replicate 32 0)
    (hx : Sized (binding p rows ((policyHeader p claim).map Entry.absorbed ++ tail)))
    (hy : Sized (binding p rows ((policyHeader p claim').map Entry.absorbed ++ tail')))
    (ha : Request a) (hb : Request b)
    (eq : input .witnessBinding (binding p rows ((policyHeader p claim).map Entry.absorbed ++ tail)) a =
      input .witnessBinding (binding p rows ((policyHeader p claim').map Entry.absorbed ++ tail')) b) :
    (policyHeader p claim).map Entry.absorbed ++ tail =
      (policyHeader p claim').map Entry.absorbed ++ tail' ∧ a = b := by
  obtain ⟨_, hist, rfl⟩ := input_inj hx hy ha hb eq
  simp only [binding, policy, policyHeader, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons.injEq, Entry.absorbed.injEq, List.append_cancel_left_eq, true_and] at hist
  simp only [policyHeader, hs, hs', hist.1, hist.2, and_self]

theorem frame_opening (h : Sized xs) (hs : Request size) :
    frameQuery key folds (some p) rows handoff .opening (body xs size) =
      (body (opening p rows xs) size, false) := by
  rw [frameQuery, read_body h hs]
  all_goals first | rfl | simp

theorem frame_reduction (policy? : Option Beep.Policy) (h : Sized xs) (hs : Request size) :
    frameQuery key folds policy? rows handoff .fp64Reduction (body xs size) =
      (body (reduction key.relation folds xs) size, false) := by
  rw [frameQuery, read_body h hs]
  all_goals first | rfl | simp

theorem frame_ring (h : Sized xs) (hs : Request size) :
    frameQuery key folds (some p) rows handoff .ringSwitch (body xs size) =
      (body (ring key.relation handoff.get xs) size, false) := by
  rw [frameQuery, read_body h hs]
  all_goals first | rfl | simp

end PQZcash.Hinoki.Common.Wire
