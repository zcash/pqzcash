module
public import PQZcash.Hinoki.Spec.Prover.Public
public import PQZcash.Hinoki.TraceRefinement.Internal.Bundle
public import PQZcash.Hinoki.ZK.Blake2sPlainOpen

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Fields Spec ZK CompPoly

def digits (w : Public.Word) (i : Fin 16) : Fin 256 := w[i].toFin

theorem digits_injective : Function.Injective digits := by
  intro a b h
  ext i hi
  exact UInt8.toFin_inj.mp (congrFun h ⟨i,hi⟩)

def encodeWord (x : F128) : Public.Word := ByteCodec.toBytes x

theorem word_surjective : Function.Surjective encodeWord := by
  have h : Function.Bijective (digits ∘ encodeWord) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨digits_injective.comp ByteCodec.toBytes_injective,
      by rw [F128.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide +kernel⟩
  intro w
  obtain ⟨x,hx⟩ := h.2 (digits w)
  exact ⟨x,digits_injective hx⟩

noncomputable def wordOf (w : Public.Word) : F128 := (word_surjective w).choose

theorem encode_wordOf : encodeWord ∘ wordOf = id :=
  funext fun w => (word_surjective w).choose_spec

/-- A public observation with grouped wire messages, full rows at both
levels and explicit salts at the second level. -/
noncomputable def observation (v : Public.View) : Blake2sPlainProof₃ :=
  ⟨v.first,v.before,v.second,v.middle,
    ⟨v.plain.map (fun (pos,row) => ⟨pos,row.map wordOf⟩),v.siblings⟩,v.after,
    ⟨v.salted.map (fun (pos,row,salt) => ⟨pos,row.map wordOf,salt⟩),v.paths⟩⟩

def bytesView (o : Blake2sPlainProof₃) : Public.View :=
  ⟨o.root₁,o.msgs₁,o.root₂,o.msgs₂,
    o.opening₁.rows.map (fun r => (r.position,r.row.map encodeWord)),
    o.opening₁.siblings,o.msgs₃,
    o.opening₂.rows.map (fun r => (r.position,r.row.map encodeWord,r.salt)),
    o.opening₂.siblings⟩

def encodeObservation (o : Blake2sPlainProof₃) := Public.encode (bytesView o)

theorem bytes_observation (v : Public.View) : bytesView (observation v) = v := by
  simp [observation, bytesView, List.map_map, Function.comp_def,
    show ∀ x, encodeWord (wordOf x) = x from fun x => congrFun encode_wordOf x]

/-- An accepted record yields an observation in the ZK proof type with exactly
the captured wire bytes. This uses the public normalization above, without
identifying the message grouping with the work prover's message schedule. -/
theorem observed_publication (t : KeyTrace) (r : Run) (h : checkCapture t r = .ok ()) :
    ∃ w v, decodeWire r.wire = .ok w ∧ Public.normalize r.events w = .ok v ∧
      encodeObservation (observation v) = some r.result := by
  obtain ⟨_,_,_,_,_,_,w,hw,_,_,_,_,v,hv,he⟩ := bundle_refines t r h
  exact ⟨w,v,hw,hv,by rw [encodeObservation, bytes_observation, he]⟩

end PQZcash.Hinoki.TraceRefinement.Internal
