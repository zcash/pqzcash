module

public import PQZcash.Hinoki.Common.Descriptor
public import PQZcash.Hinoki.Common.Frames

@[expose] public section

/-!
# Binding the compact BEEP description on the wire

Work backwards from the S1 hash input. The three grouped vectors
determine the logical description, including empty vectors. The omitted
seed is fixed by acceptance.
-/

namespace PQZcash.Hinoki.Common.Wire

open CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields
open PQZcash.Hinoki.Composition (Stages)
open Transcript (Entry)

def fields (xs : List F128) : History := (xs.map Bitz.fieldBytes).map Entry.absorbed

theorem fields_inj {xs ys : List F128} (hl : xs.length = ys.length)
    (h : grouped (fields xs) = grouped (fields ys)) : xs = ys := by
  have hw (zs : List F128) : ∀ z ∈ zs.map Bitz.fieldBytes, z.length = 16 := by
    simp [Bitz.length_fieldBytes]
  exact List.map_injective_iff.mpr
    (Function.LeftInverse.injective Bitz.fieldOfBytes_fieldBytes)
    (grouped_inj (hw xs) (hw ys) (by simpa using hl) h)

theorem vectors_step {xs : List F128} (h : xs.length < 2 ^ 64) (tail : History) (k : ℕ) :
    vectors (k + 1) (.absorbed (encodeU64 xs.length) :: (fields xs ++ tail)) =
      .absorbed (encodeU64 xs.length) :: grouped (fields xs) :: vectors k tail := by
  have hl : (fields xs).length = xs.length := by simp [fields]
  rw [vectors]
  dsimp only [Entry.payload]
  rw [encodeU64, ofListLE_toListLE_of_lt (by exact h), List.take_left' hl, List.drop_left' hl]

def Fits (d : Description) : Prop :=
  d.point.length < 2 ^ 64 ∧ d.coefficients.length < 2 ^ 64 ∧ d.masks.length < 2 ^ 64

def packedHeader (params : Parameters) (rows : ℕ) (out : RingSwitch.Output) : History :=
  let d := describe params.witnessWords out
  let claim := out.packed
  let p := params.schedule.policy
  [.absorbed claim.root.toList, .absorbed (frame p).toList, .absorbed (encodeU64 p.dataWords)] ++
    (policySuffix p rows).map Entry.absorbed ++
    [.absorbed claim.bindingValues.toList, .absorbed claim.context.toList,
     .absorbed (encodeU64 params.witnessWords),
     .absorbed (encodeU64 d.point.length), grouped (fields d.point),
     .absorbed (encodeU64 d.coefficients.length), grouped (fields d.coefficients),
     .absorbed (encodeU64 d.masks.length), grouped (fields d.masks),
     .absorbed (Bitz.fieldBytes claim.target)]

theorem vectors_description {d : Description} (h : Fits d) (tail : History) :
    vectors 3 (d.messages.map Entry.absorbed ++ tail) =
      .absorbed (encodeU64 d.point.length) :: grouped (fields d.point) ::
      .absorbed (encodeU64 d.coefficients.length) :: grouped (fields d.coefficients) ::
      .absorbed (encodeU64 d.masks.length) :: grouped (fields d.masks) :: tail := by
  simp only [Description.messages, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.map_cons, List.map_append, List.map_nil, List.nil_append, List.append_assoc]
  rw [← fields, ← fields, ← fields, vectors_step h.1, vectors_step h.2.1, vectors_step h.2.2]
  rfl

def withHeader (params : Parameters) (out : RingSwitch.Output) (tail : History) : History :=
  (openingHeader params out).map Entry.absorbed ++ tail

theorem opening_eq {params : Parameters} {out : RingSwitch.Output}
    (h : Fits (describe params.witnessWords out)) (rows : ℕ) (tail : History) :
    opening params.schedule.policy rows (withHeader params out tail) =
      packedHeader params rows out ++
        openingBody params.schedule.policy (tail.length + 7) 0 tail := by
  simp only [opening, policy, withHeader, openingHeader, policyHeader, descriptor_eq,
    List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, vectors_description h, List.length_cons, packedHeader]

variable {key : Key} {O O' : blake3.Tables} {params : Parameters} {s s' : Stages}

private theorem description_eq {d e : Description} (p : d.point = e.point)
    (c : d.coefficients = e.coefficients) (m : d.masks = e.masks) : d = e := by
  cases d
  cases e
  simp_all only

/-- Recover the logical header and the framed suffix separately. -/
theorem opening_components {inputs bytes inputs' bytes' rows tail tail' a b}
    (h : Accepted O key inputs bytes params s) (h' : Accepted O' key inputs' bytes' params s')
    (hf : Fits (describe params.witnessWords s.switched))
    (hx : Sized (opening params.schedule.policy rows (withHeader params s.switched tail)))
    (hy : Sized (opening params.schedule.policy rows (withHeader params s'.switched tail')))
    (ha : Request a) (hb : Request b)
    (eq : input .opening (opening params.schedule.policy rows (withHeader params s.switched tail)) a =
      input .opening (opening params.schedule.policy rows (withHeader params s'.switched tail')) b) :
    openingHeader params s.switched = openingHeader params s'.switched ∧
    openingBody params.schedule.policy (tail.length + 7) 0 tail =
      openingBody params.schedule.policy (tail'.length + 7) 0 tail' ∧ a = b := by
  obtain ⟨_, setup, _, hs⟩ := h.layouts
  obtain ⟨p, c, m⟩ := h.description_lengths hs
  obtain ⟨p', c', m'⟩ := h'.description_lengths hs
  have hp := p.trans p'.symm
  have hc := c.trans c'.symm
  have hm := m.trans m'.symm
  have hf' : Fits (describe params.witnessWords s'.switched) := by
    unfold Fits
    rw [← hp, ← hc, ← hm]
    exact hf
  obtain ⟨_, raw, size⟩ := input_inj hx hy ha hb eq
  rw [opening_eq hf, opening_eq hf'] at raw
  obtain ⟨hdr, rest⟩ := List.append_inj raw (by simp [packedHeader])
  simp only [packedHeader, List.cons_append, List.nil_append,
    List.cons.injEq, List.append_cancel_left_eq, Entry.absorbed.injEq, hp, hc, hm, true_and,
    and_true] at hdr
  obtain ⟨root, values, context, point, coeff, masks, target⟩ := hdr
  have desc := description_eq (fields_inj hp point) (fields_inj hc coeff) (fields_inj hm masks)
  refine ⟨?_, rest, size⟩
  simp only [openingHeader, policyHeader, descriptor_eq, h.seedless, h'.seedless, desc,
    root, values, context, target]

/-- In accepted runs at one key, even when the proof, statement,
oracle tables and trailing messages differ, the framed opening query
fixes the entire dense claim. -/
theorem opening_fixes_claim {inputs bytes inputs' bytes' rows tail tail' a b}
    (h : Accepted O key inputs bytes params s) (h' : Accepted O' key inputs' bytes' params s')
    (hf : Fits (describe params.witnessWords s.switched))
    (hx : Sized (opening params.schedule.policy rows (withHeader params s.switched tail)))
    (hy : Sized (opening params.schedule.policy rows (withHeader params s'.switched tail')))
    (ha : Request a) (hb : Request b)
    (eq : input .opening (opening params.schedule.policy rows (withHeader params s.switched tail)) a =
      input .opening (opening params.schedule.policy rows (withHeader params s'.switched tail')) b) :
    s.switched.packed = s'.switched.packed := by
  apply h.header_fixes_claim h' (trail := []) (trail' := [])
  rw [(opening_components h h' hf hx hy ha hb eq).1]

end PQZcash.Hinoki.Common.Wire
