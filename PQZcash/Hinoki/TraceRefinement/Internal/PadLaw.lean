module

public import PQZcash.Hinoki.TraceRefinement.Internal.Measured
public import PQZcash.Hinoki.ZK.SaltSeedBlake2s

@[expose] public section

/-! # Raw draw addresses of both measured fixed masks -/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec PQZcash.Hinoki.ZK PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS


theorem flatWord_injective {G : Geometry} (A : Family G) : Function.Injective (flatWord A) := by
  rintro ⟨j,k,b⟩ ⟨j',k',b'⟩ h
  change (A.lane₀ j).val + 16*(A.lane₁ k).val + 128*b.val =
    (A.lane₀ j').val + 16*(A.lane₁ k').val + 128*b'.val at h
  have := (A.lane₀ j).isLt
  have := (A.lane₀ j').isLt
  have := (A.lane₁ k).isLt
  have := (A.lane₁ k').isLt
  rw [A.lane₀.injective (show A.lane₀ j = A.lane₀ j' from Fin.ext (by omega)),
    A.lane₁.injective (show A.lane₁ k = A.lane₁ k' from Fin.ext (by omega)),
    (show b = b' from Fin.ext (by omega))]

/-- The addresses of cube pads, top-lane pads and copied-pad homes are pairwise distinct. -/
theorem modelDrawIndex_injective {G : Geometry} (A : Family G) :
    Function.Injective (modelDrawIndex A) := by
  rintro (⟨j,k,b⟩ | ⟨k,b⟩ | σ) (⟨j',k',b'⟩ | ⟨k',b'⟩ | τ) h <;>
    simp only [modelDrawIndex] at h <;>
    have e := flatWord_injective A h <;>
    have hj := congrArg (fun n : Pos G => n.1) e <;>
    have hk := congrArg (fun n : Pos G => n.2.1) e <;>
    have eb := A.blk.injective (congrArg (fun n : Pos G => n.2.2) e)
  · exact congrArg Sum.inl (Prod.ext hj (Prod.ext hk (Sum.inl.inj eb)))
  · cases eb
  · cases eb
  · cases eb
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (Prod.ext hk (Sum.inl.inj (Sum.inr.inj eb)))
  · exact False.elim (A.homeSlot_ne τ hj.symm)
  · cases eb
  · exact False.elim (A.homeSlot_ne σ hj)
  · exact congrArg (fun t => Sum.inr (Sum.inr t))
      (A.homeSlot_injective (Prod.ext hj (Prod.ext hk (Sum.inl.inj (Sum.inr.inj eb)))))


/-- The model position of the independent draw supplying a pad. -/
def drawPos {G : Geometry} (A : Family G) : A.placement.PadIdx → Pos G
  | .inl (j,k,b) => (j,k,A.blk (.inl b))
  | .inr (.inl (k,b)) => (top G,k,A.blk (.inr (.inl b)))
  | .inr (.inr σ) => A.placement.homePos σ

theorem flatWord_drawPos {G : Geometry} (A : Family G) (i : A.placement.PadIdx) :
    flatWord A (drawPos A i) = modelDrawIndex A i := by
  rcases i with ⟨j,k,b⟩ | ⟨k,b⟩ | σ <;> rfl

theorem wordAt_P_drawPos {G : Geometry} (A : Family G) {B : Type} [Field B]
    (u : A.placement.PadIdx → B) (i : A.placement.PadIdx) :
    wordAt (drawPos A i) (LayoutS.P A.placement u) = u i := by
  rcases i with ⟨j,k,b⟩ | ⟨k,b⟩ | σ
  · change LayoutS.P A.placement u j k (A.placement.blk (.inl b)) = _
    rw [P_apply_blk]
    rfl
  · change LayoutS.P A.placement u (top G) k (A.placement.blk (.inr (.inl b))) = _
    rw [P_apply_blk]
    have h : ∀ σ, A.placement.home σ ≠ (top G,k,b) :=
      fun σ e => A.placement.home_ne σ (congrArg Prod.fst e)
    simp [padFun,h]
  · exact wordAt_P_homePos A.placement σ u

namespace Measured
variable (c : Circuit)

theorem draw_bound (i : (family c).placement.PadIdx) : modelDrawIndex (family c) i < 3072 := by
  rcases i with ⟨j,k,b⟩ | ⟨k,b⟩ | σ
  · change ((family c).lane₀ j).val + 16*((family c).lane₁ k).val + 128*b.val < 3072
    have := ((family c).lane₀ j).isLt
    have := ((family c).lane₁ k).isLt
    have : b.val < 10 := by rw [← cube c]; exact b.isLt
    omega
  · simp only [modelDrawIndex,flatWord,Family.lane₀_top]
    have := ((family c).lane₁ k).isLt
    have : b.val < 14 := by rw [← homes c]; exact b.isLt
    change 15+16*((family c).lane₁ k).val+128*((family c).cube+b.val) < 3072
    rw [cube]
    omega
  · change flatWord (family c) ((family c).placement.homePos σ) < _
    rw [model_home (family c) (cube c)]
    have h := (family c).padNum_lt σ
    rw [homes] at h
    exact (home_bounds h).2.1

private theorem copied_lt (σ : (family c).placement.HPad) :
    (family c).padNum σ < copiedPads (size c) 128 := by
  have counts : copiedPads (size c) 128 = 8 * ((family c).laneEnd - 24) +
      ((geom c).finalWords - (family c).laneEnd) := by cases c <;> decide +kernel
  rw [counts]
  rcases σ with ⟨k,b⟩ | b
  · have := ((family c).lane₁ k).isLt
    have hb : b.val < (family c).laneEnd - ((family c).cube + (family c).home) := b.isLt
    rw [cube,homes] at hb
    simp only [Family.padNum]
    omega
  · have hb : b.val < (geom c).finalWords - (family c).laneEnd := b.isLt
    simp only [Family.padNum,cube,homes]
    omega

theorem draw_live (i : (family c).placement.PadIdx) :
    modelDrawIndex (family c) i ∈ liveEntropyWords (size c) 128 := by
  rw [mem_liveEntropyWords (cap c)]
  rcases i with ⟨j,k,b⟩ | ⟨k,b⟩ | σ
  · let w := ((family c).lane₀ j).val+16*((family c).lane₁ k).val+128*b.val
    have := ((family c).lane₀ j).isLt
    have := ((family c).lane₁ k).isLt
    have : b.val < 10 := by rw [← cube c]; exact b.isLt
    have hw : w < 1280 := by dsimp [w]; omega
    exact ⟨w, by change entropyIndex (size c) 128 w = _; simp [entropyIndex,hw]⟩
  · let g := ((family c).lane₁ k).val+8*b.val
    have := ((family c).lane₁ k).isLt
    have : b.val < 14 := by rw [← homes c]; exact b.isLt
    have hg : g < 112 := by dsimp [g]; omega
    have e : modelDrawIndex (family c) (.inr (.inl (k,b))) = entropyWord (1280+g) := by
      simp only [modelDrawIndex,flatWord,Family.lane₀_top]
      change 15+16*((family c).lane₁ k).val+128*((family c).cube+b.val) = entropyWord (1280+g)
      rw [cube]
      simp [entropyWord,show 1280+g < 1392 by omega,g]
      omega
    rw [e]
    exact ⟨1280+g,entropyIndex_entropyWord (cap c) (by unfold pads; omega)⟩
  · change ∃ _, entropyIndex (size c) 128 (flatWord (family c) ((family c).placement.homePos σ)) = _
    rw [model_home (family c) (cube c)]
    exact ⟨_,entropyIndex_home (cap c) (copied_lt c σ)⟩

/-- Exactly the retained Rust draws are addresses of model pads. -/
theorem draw_image : Finset.univ.image (modelDrawIndex (family c)) =
    (liveEntropyWords (size c) 128).toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨i,_,rfl⟩
    exact List.mem_toFinset.mpr (draw_live c i)
  · rw [Finset.card_image_of_injective _ (modelDrawIndex_injective (family c)),Finset.card_univ,
      List.toFinset_card_of_nodup (liveEntropyWords_nodup (cap c))]
    simp only [liveEntropyWords,List.length_map,List.length_range]
    exact Nat.le_of_eq (pad_count c)

/-- Restricting a uniform tape of 3,072 field words to the live addresses gives
the uniform law on the model pad vector. -/
theorem uniform_pads (X : Type) [Fintype X] [Nonempty X] :
    (PQZcash.Oracle.uniform (Fin 3072 → X)).map
      (fun u i => u ⟨modelDrawIndex (family c) i, draw_bound c i⟩) =
      PQZcash.Oracle.uniform ((family c).placement.PadIdx → X) := by
  let idx : (family c).placement.PadIdx → Fin 3072 :=
    fun i => ⟨modelDrawIndex (family c) i, draw_bound c i⟩
  have hi : Function.Injective idx := fun _ _ e =>
    modelDrawIndex_injective _ (congrArg Fin.val e)
  exact map_uniform_comp_injective (X := X) idx hi

theorem E_before {B : Type} [Field B] (logical : Nat → B) (n : Pos (geom c))
    (hw : flatWord (family c) n < start c) :
    wordAt n ((payload c).E (fun k => logical k.val)) = 0 := by
  rw [DataLayout.wordAt_E]
  refine Finset.sum_eq_zero fun d _ => ?_
  have h : (payload c).pos d ≠ n := by
    intro e
    have hd := data_pos c d
    rw [e] at hd
    omega
  simp [h]

theorem masked_drawPos {B : Type} [Field B] (raw logical : Nat → B)
    (i : (family c).placement.PadIdx) :
    maskedWord 0 (· + ·) raw logical (size c) 128 (modelDrawIndex (family c) i) =
      wordAt (drawPos (family c) i) ((payload c).E (fun k => logical k.val) +
        LayoutS.P (family c).placement (fun pad => raw (modelDrawIndex (family c) pad))) := by
  have hw := draw_bound c i
  have := start_ge c
  obtain ⟨k,hk⟩ := (mem_liveEntropyWords (cap c)).mp (draw_live c i)
  rw [map_add, E_before c logical _ (by rw [flatWord_drawPos]; omega),zero_add,
    wordAt_P_drawPos]
  simp [maskedWord,hw,hk]

/-- An unused word in the initial 24 blocks receives no contribution from the pad matrix. -/
theorem unused_prefix {B : Type} [Field B] (u : (family c).placement.PadIdx → B)
    (n : Pos (geom c)) (hw : flatWord (family c) n < 3072)
    (h : ∀ i, drawPos (family c) i ≠ n) :
    wordAt n (LayoutS.P (family c).placement u) = 0 := by
  rcases n with ⟨j,k,b⟩
  obtain ⟨t,rfl⟩ := (family c).blk.surjective b
  rcases t with b | b | b | b
  · exact False.elim (h (.inl (j,k,b)) rfl)
  · have ht : j ≠ top _ := fun e => h (.inr (.inl (k,b))) (by subst j; rfl)
    have hh : ∀ σ, (family c).placement.home σ ≠ (j,k,b) := by
      intro σ e
      apply h (.inr (.inr σ))
      change (family c).placement.homePos σ = _
      simp only [Placement.homePos,e]
      rfl
    change LayoutS.P (family c).placement u j k ((family c).placement.blk (.inr (.inl b))) = 0
    rw [P_apply_blk (family c).placement u j k (.inr (.inl b))]
    simp only [padFun,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,coord_apply,
      smul_eq_mul,ite_eq_right ht,zero_mul,zero_add]
    apply Finset.sum_eq_zero
    intro τ _
    split
    · rename_i e
      exact False.elim (hh τ e)
    · exact zero_mul _
  · change ((family c).lane₀ j).val + 16*((family c).lane₁ k).val +
      128*((family c).blk (.inr (.inr (.inl b)))).val < 3072 at hw
    rw [Family.blk_lane] at hw
    have := cube c
    have := homes c
    omega
  · change ((family c).lane₀ j).val + 16*((family c).lane₁ k).val +
      128*((family c).blk (.inr (.inr (.inr b)))).val < 3072 at hw
    rw [Family.blk_block] at hw
    have := lane c
    have := start_ge c
    omega

set_option maxRecDepth 3840 in
/-- At every occupied word, including unused homes and block-alignment slack, the executable
fixed mask equals the sum of the model's embedded payload and its pad matrix. -/
theorem masked_all {B : Type} [Field B] (raw logical : Nat → B) (w : Nat)
    (hw : w < 128 * (geom c).finalWords) :
    maskedWord 0 (· + ·) raw logical (size c) 128 w = wordAt ((family c).pos w hw)
      ((payload c).E (fun k => logical k.val) + LayoutS.P (family c).placement
        (fun pad => raw (modelDrawIndex (family c) pad))) := by
  set n := (family c).pos w hw
  have hn : flatWord (family c) n = w := flatWord_pos _ _ _
  let v := (payload c).E (fun k => logical k.val) + LayoutS.P (family c).placement
    (fun pad => raw (modelDrawIndex (family c) pad))
  have hstop : w < messageEnd (size c) 128 := by rw [stop]; exact hw
  have := start_ge c
  have := stop_add c
  by_cases hd : start c ≤ w
  · let d : Fin (size c) := ⟨w-start c, by omega⟩
    have h := masked_payload c raw logical d
    have e : start c+d.val = w := by dsimp [d]; omega
    have ep : (payload c).pos d = n := flatWord_injective _ (by
      exact (data_pos c d).trans (e.trans hn.symm))
    exact (congrArg (maskedWord (0 : B) (· + ·) raw logical (size c) 128) e.symm).trans
      (h.trans (congrArg (fun q => wordAt q v) ep))
  by_cases hp : w < 3072
  · by_cases he : ∃ i, drawPos (family c) i = n
    · obtain ⟨i,hi⟩ := he
      have e := congrArg (flatWord (family c)) hi
      rw [flatWord_drawPos,hn] at e
      rw [← hi,← e]
      apply masked_drawPos
    · have miss := not_exists.mp he
      have dead : entropyIndex (size c) 128 w = none := by
        cases eq : entropyIndex (size c) 128 w with
        | none => rfl
        | some k =>
          have mem := (mem_liveEntropyWords (cap c)).mpr ⟨k,eq⟩
          have image := List.mem_toFinset.mpr mem
          rw [← draw_image c] at image
          obtain ⟨i,_,hi⟩ := Finset.mem_image.mp image
          exact False.elim (miss i (flatWord_injective _ ((flatWord_drawPos _ _).trans (hi.trans hn.symm))))
      rw [map_add,E_before c logical n (by omega),unused_prefix c _ n (by omega) miss]
      simp [maskedWord,hp,dead]
  · have hreg : 128*((family c).cube+(family c).home) ≤ w := by
      rw [cube,homes]
      omega
    let σ := (family c).copy w hw hreg
    have hpad : (family c).placement.pad n = some σ := by
      have e : w/128 < (family c).laneEnd := by have := lane c; omega
      change (family c).placement.pad ((family c).pos w _) =
        some ((family c).copy w _ _)
      simp only [Family.copy,dite_eq_left e,Family.pos]
      apply (family c).pad_lane
      dsimp only
      omega
    rw [map_add,E_before c logical n (by omega),zero_add,wordAt_P_of_pad _ hpad]
    change maskedWord _ _ _ _ _ _ w =
      raw (flatWord (family c) ((family c).placement.homePos σ))
    rw [model_home _ (cube c),maskedWord,ite_eq_right hp,copy_at c w hw hreg]
    dsimp only
    change (if start c ≤ w ∧ w < messageEnd (size c) 128 then logical (w-start c) else 0) + _ = _
    simp [hd,σ]

/-- The zero extension of the occupied model agrees with the executable suffix. -/
theorem masked_suffix {B : Type} [Field B] (raw logical : Nat → B) (w : Nat)
    (hw : messageEnd (size c) 128 ≤ w) : maskedWord 0 (· + ·) raw logical (size c) 128 w = 0 := by
  have := stop_add c
  have := start_ge c
  have hp : ¬ w < 3072 := by omega
  have he := Nat.not_lt.mpr hw
  simp [maskedWord,hp,copyIndex,he]

end Measured
end PQZcash.Hinoki.TraceRefinement.Internal
