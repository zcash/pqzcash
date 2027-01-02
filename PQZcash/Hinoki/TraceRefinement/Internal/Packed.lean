module
public import PQZcash.Hinoki.TraceRefinement.Internal.WeightLaw

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal.Measured
open PQZcash.Fields CompPoly BF128Ghash Spec ZK ZK.LayoutS

/-- The low 128 bits used by the little-endian word emitter. -/
def field (x : Nat) : F128 := ofBitVec (BitVec.ofNat 128 x)

private theorem field_zero : field 0 = 0 := rfl

private theorem field_xor (x y : Nat) : field (Nat.xor x y) = field x + field y := by
  apply toBitVec_injective
  simp only [field, toBitVec_ofBitVec, toBitVec_add]
  exact BitVec.ofNat_xor

private theorem read_payload (f : Nat → Nat) (n w : Nat) :
    field (payloadWord 0 f n 128 w) = payloadWord 0 (field ∘ f) n 128 w := by
  unfold payloadWord
  dsimp only
  split <;> simp [field_zero]

private theorem read_group (f : Nat → Nat) (n i : Nat) :
    field (groupWeight 0 Nat.xor f n 128 i) = groupWeight 0 (· + ·) (field ∘ f) n 128 i := by
  have fold (xs : List Nat) (a : Nat) :
      field (xs.foldl (fun b w => Nat.xor b (payloadWord 0 f n 128 w)) a) =
      xs.foldl (fun b w => b + payloadWord 0 (field ∘ f) n 128 w) (field a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons w xs ih => rw [List.foldl_cons, List.foldl_cons, ih, field_xor, read_payload]
  simp only [groupWeight,fold,field_zero]

private theorem read_extension (f : Nat → Nat) (n w : Nat) :
    field (physicalWeight 0 Nat.xor f n 128 w) =
      physicalWeight 0 (· + ·) (field ∘ f) n 128 w := by
  unfold physicalWeight
  split
  · split
    · split <;> simp only [read_group,field_zero]
    · exact field_zero
  · exact read_payload _ _ _

private theorem read_mask (raw f : Nat → Nat) (n w : Nat) :
    field (maskedWord 0 Nat.xor raw f n 128 w) =
      maskedWord 0 (· + ·) (field ∘ raw) (field ∘ f) n 128 w := by
  unfold maskedWord
  split
  · split <;> simp [field_zero]
  · split
    · rw [field_xor,read_payload]; rfl
    · exact field_zero

/-- The actual word emitters in a successful capture produce the model's
masked column and dual coefficients at the measured geometry. This identifies
the field elements before serialization, including the unused suffix. -/
theorem accepted_words (t : KeyTrace) (r : Run) (h : checkCapture t r = .ok ()) :
    let c := t.circuit
    let A := family c
    let l := layoutFor c t.sections
    let raw := word128 (masks (seedAt r.tape (3+redraws r.seeds)) (3072*16))
    ∃ (m u : Nat → Nat) (logical : ByteArray),
      r.message = fieldWords (2^l.packed) m ∧
      logical.size = 16 * size c ∧ r.weights = logical ++ logical ∧
      r.physical = fieldWords (2^l.packed) u ++ fieldWords (2^l.packed) u ∧
      (∀ w (hw : w < 128 * (geom c).finalWords),
        field (m w) = wordAt (A.pos w hw)
          ((payload c).E (fun d => field (word128 r.data d.val)) +
            LayoutS.P A.placement (fun i => field (raw (modelDrawIndex A i))))) ∧
      (∀ w, 128 * (geom c).finalWords ≤ w → field (m w) = 0) ∧
      (∀ w, field (u w) = (payload c).extend
        (weightDual (fun d => field (word128 logical d.val))) (unitWord c w)) := by
  obtain ⟨hk,_,_,_,_,hr,_⟩ := bundle_refines t r h
  have ha : (layoutFor t.circuit t.sections).active = size t.circuit := by
    simp only [layoutFor,hk.1.1.2.1]
    cases t.circuit <;> rfl
  obtain ⟨logical,len,hw,hp⟩ := hr.2.1
  have hm := hr.1.2.2.2
  unfold masked at hm
  unfold extended at hp
  rw [ha] at hm hp len
  refine ⟨_,_,logical,hm.symm,len,hw,hp,?_,?_,?_⟩
  · intro w hlt
    rw [read_mask]
    exact masked_all t.circuit _ _ w hlt
  · intro w hge
    rw [read_mask]
    exact masked_suffix t.circuit _ _ w (by rw [stop]; exact hge)
  · intro w
    rw [read_extension]
    exact extended_weight t.circuit _ w

end PQZcash.Hinoki.TraceRefinement.Internal.Measured
