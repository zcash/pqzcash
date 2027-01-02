module
public import PQZcash.Hinoki.TraceRefinement.Internal.ZK

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal.Measured
open Spec ZK ZK.Disclosures ZK.LayoutS

/-! The placement, payload and pad laws share one family per accepted key.
Each profile uses the very same placement as the model retry and hiding theorems. -/

def geom : Circuit → Geometry
  | .js2 => Geometry.joinSplit2
  | .ks => Geometry.keySwitch

def family : (c : Circuit) → Family (geom c)
  | .js2 => Family.joinSplit2
  | .ks => Family.keySwitch

def size : Circuit → Nat
  | .js2 => 30887
  | .ks => 3665

def start (c : Circuit) := messageEnd (size c) 128 - size c

def payload : (c : Circuit) → DataLayout (family c).placement (Fin (size c))
  | .js2 => js2Payload
  | .ks => Family.keySwitch.data 3119 (by decide +kernel) (by decide +kernel)

/-- Key acceptance fixes geometry for both model openings. -/
theorem accepted_geometry (t : KeyTrace) (h : checkKey t = .ok ()) :
    t.key.policy = numbers (fixedPolicy t.circuit) ∧
      traceGeometry (fixedPolicy t.circuit) = openingGeometry (family t.circuit).opening := by
  refine ⟨(accepted_policy t h).1, ?_⟩
  cases t.circuit
  · exact js2_geometry
  · exact ks_geometry

variable (c : Circuit)
theorem cube : (family c).cube = 10 := by cases c <;> rfl
theorem homes : (family c).home = 14 := by cases c <;> rfl
theorem stop : messageEnd (size c) 128 = 128 * (geom c).finalWords := by
  cases c <;> decide +kernel
theorem start_ge : 3072 ≤ start c := payload_start_ge (Or.inl rfl)
theorem stop_add : start c + size c = messageEnd (size c) 128 := by cases c <;> decide +kernel
theorem lane : start c ≤ 128 * (family c).laneEnd := by cases c <;> decide +kernel
theorem cap : copiedPads (size c) 128 ≤ 1680 := by cases c <;> decide +kernel
theorem pad_count : pads (size c) 128 = Fintype.card (family c).placement.PadIdx := by
  rw [Family.card_padIdx]
  cases c <;> decide +kernel

theorem copy_at (w : Nat) (hw : w < 128 * (geom c).finalWords)
    (hlo : 128 * ((family c).cube + (family c).home) ≤ w) :
    copyIndex (size c) 128 w = some ((family c).padNum ((family c).copy w hw hlo)) :=
  model_copy _ _ _ (by rw [cube,homes]) (stop c) (by cases c <;> decide +kernel) hw hlo

theorem data_pos (d : Fin (size c)) :
    flatWord (family c) ((payload c).pos d) = start c + d.val := by
  have hd : start c + d.val < 128 * (geom c).finalWords := by
    have := stop_add c
    rw [← stop]
    omega
  have h : (payload c).pos d = (family c).pos (start c+d.val) hd := by cases c <;> rfl
  rw [h,flatWord_pos]

theorem data_copy (d : Fin (size c)) : copyIndex (size c) 128 (start c+d.val) =
    some ((family c).padNum ((payload c).copy d)) := by
  have hd : start c + d.val < 128 * (geom c).finalWords := by
    have := stop_add c
    rw [← stop]
    omega
  rw [copy_at c _ hd (by rw [cube,homes]; have := start_ge c; omega)]
  cases c <;> rfl

theorem masked_payload {B : Type} [Field B] (raw logical : Nat → B) (d : Fin (size c)) :
    maskedWord 0 (· + ·) raw logical (size c) 128 (start c + d.val) =
      wordAt ((payload c).pos d) ((payload c).E (fun k => logical k.val) +
        LayoutS.P (family c).placement (fun pad => raw (modelDrawIndex (family c) pad))) := by
  have := start_ge c
  have hd := d.isLt
  have hs := stop_add c
  rw [map_add, DataLayout.wordAt_E_pos, wordAt_P_of_pad _ ((payload c).pad_pos d)]
  simp only [maskedWord, ite_eq_right (show ¬ start c + d.val < 3072 by omega),
    data_copy, modelDrawIndex, model_home _ (cube c)]
  change (if start c ≤ start c + d.val ∧ start c + d.val < messageEnd (size c) 128 then
    logical (start c + d.val - start c) else 0) + _ = _
  simp [show start c+d.val < messageEnd (size c) 128 by omega]

end PQZcash.Hinoki.TraceRefinement.Internal.Measured
