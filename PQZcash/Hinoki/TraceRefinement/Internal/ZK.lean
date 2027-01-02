module

public import PQZcash.Hinoki.TraceRefinement.Internal.Policy
public import PQZcash.Hinoki.ZK.KeyProfiles
public import PQZcash.Hinoki.ZK.KeyOpeningSwitch
public import PQZcash.Hinoki.ZK.RecoveryPolicyBits
public import PQZcash.Hinoki.ZK.PointKeys

@[expose] public section

/-!
# Trace policy and placement in the ZK key model

The projections below read the 23-field Rust trace record and compare it with the
occupied-prefix geometry used by `KeyOpening`. Both measured schedules use the very same
families and work widths as the conditional security proofs. For the three Recovery keys with no
trace capture, `orchard_geometry`, `sapling_geometry` and `js5_geometry` evaluate the same policy
at the data words of the key probe and obtain the geometries of `KeyOpening`.
`ZKKeySwitchOrchard.lean` does the same for the Orchard key switch, which has no capture either.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS

/-- Occupied words, final words, per-level queries, binding samples, all disclosed values,
and successive fold sample counts in the trace. -/
def traceGeometry (p : List Nat) : List Nat :=
  [p.getD 3 0, p.getD 3 0 / p.getD 2 0, p.getD 7 0, p.getD 16 0, p.getD 10 0, p.getD 19 0,
    p.getD 5 0] ++ (p.drop 11).take 4 ++ (p.drop 20).take 3

def openingGeometry (O : KeyOpening) : List Nat :=
  [O.words, O.G.finalWords, O.G.queries₀, O.G.queries₁, O.G.pins, O.G.switchPins,
    O.G.laterCount + O.G.pins] ++ List.ofFn O.G.deep₀ ++ List.ofFn O.G.deep₁

/-- The 18 grind widths in opening order, reconstructed from the per-level record. -/
def traceWorkWidths (p : List Nat) (queryWork : Nat) : List Nat :=
  [p.getD 9 0] ++ (List.replicate 4 [p.getD 8 0, p.getD 9 0]).flatten ++
    [queryWork, p.getD 18 0] ++ (List.replicate 3 [p.getD 17 0, p.getD 18 0]).flatten ++ [queryWork]

theorem js2_geometry :
    traceGeometry (policy 30887 16 6 8 14 10 18) = openingGeometry KeyOpening.joinSplit2 := by
  rw [policy_js2]
  decide +kernel

theorem js2_pad_count : pads 30887 128 = Fintype.card Family.joinSplit2.placement.PadIdx := by
  rw [Family.card_padIdx]
  decide +kernel

theorem js2_work_widths :
    traceWorkWidths (policy 30887 16 6 8 14 10 18) 18 = Recovery.joinSplit2BitsList := by
  rw [policy_js2]
  decide +kernel

theorem ks_geometry :
    traceGeometry (policy 3665 13 4 7 12 10 13) = openingGeometry KeyOpening.keySwitch := by
  rw [policy_ks_auth]
  decide +kernel

theorem ks_pad_count : pads 3665 128 = Fintype.card keySwitchS.PadIdx := by
  rw [KeyOpening.keySwitch_card_padIdx]
  decide +kernel

theorem ks_payload_start : messageEnd 3665 128 - 3665 =
    KeyOpening.keySwitch.words - 3665 := by decide +kernel

theorem ks_work_widths :
    traceWorkWidths (policy 3665 13 4 7 12 10 13) 13 = Recovery.keySwitchBitsList := by
  rw [policy_ks_auth]
  decide +kernel

/-- The DKT26 policy at the 34525 data words of OrchardRecovery gives the geometry of
`KeyOpening.orchardRecovery`: words, queries, binding samples, views and DEEP counts. The data
words come from the key probe of common `a71b2fe4`; there is no trace capture of this key. -/
theorem orchard_geometry :
    traceGeometry (policy 34525 16 6 8 14 10 18) = openingGeometry KeyOpening.orchardRecovery := by
  rw [policy_orchard_recovery]
  decide +kernel

/-- The DKT26 policy at the 51932 data words of SaplingRecovery gives the geometry of
`KeyOpening.saplingRecovery`. The data words come from the key probe; there is no trace
capture. -/
theorem sapling_geometry :
    traceGeometry (policy 51932 16 6 8 14 10 18) = openingGeometry KeyOpening.saplingRecovery := by
  rw [policy_sapling_recovery]
  decide +kernel

/-- The DKT26 policy at the 69332 data words of IronwoodJoinSplit with five inputs gives the
geometry of `KeyOpening.joinSplit5`. The data words come from the key probe; there is no trace
capture. -/
theorem js5_geometry :
    traceGeometry (policy 69332 17 6 8 14 10 18) = openingGeometry KeyOpening.joinSplit5 := by
  rw [policy_js5]
  decide +kernel

/-- Flatten the two model lanes and block into the Rust word number. -/
def flatWord {G : Geometry} (A : Family G) (pos : Pos G) : Nat :=
  (A.lane₀ pos.1 : Nat) + 16 * (A.lane₁ pos.2.1 : Nat) + 128 * (pos.2.2 : Nat)

theorem flatWord_pos {G : Geometry} (A : Family G) (w : Nat) (hw : w < 128 * G.finalWords) :
    flatWord A (A.pos w hw) = w := by
  simp only [flatWord, Family.pos, Equiv.apply_symm_apply]
  omega

/-- Every copied pad of a model family with the 1,280-word reserve has the same physical
home as the fixed-mask implementation at its model pad number. -/
theorem model_home {G : Geometry} (A : Family G) (hc : A.cube = 10) (σ : A.placement.HPad) :
    flatWord A (A.placement.homePos σ) = home (A.padNum σ) := by
  change (A.lane₀ (A.homeSlot σ).1 : Nat) + 16 * (A.lane₁ (A.homeSlot σ).2.1 : Nat) +
    128 * (A.blk (.inr (.inl (A.homeSlot σ).2.2)) : Nat) = _
  rw [A.blk_home, hc]
  simp only [Family.homeSlot, Equiv.apply_symm_apply, home]
  omega

/-- The model and the fixed mask identify the same copy at every occupied payload position
when the two cutoffs and the 3,072-word pad region agree. -/
theorem model_copy {G : Geometry} (A : Family G) (active w : Nat)
    (hr : A.cube + A.home = 24)
    (hs : messageEnd active 128 = 128 * G.finalWords) (hl : laneEnd active 128 = 128 * A.laneEnd)
    (hw : w < 128 * G.finalWords) (hlo : 128 * (A.cube + A.home) ≤ w) :
    copyIndex active 128 w = some (A.padNum (A.copy w hw hlo)) := by
  have hw' : 3072 ≤ w ∧ w < messageEnd active 128 := by omega
  rw [copyIndex, ite_eq_left hw']
  unfold Family.copy
  split
  · rename_i h
    have hm : w / 128 < A.laneEnd := by omega
    simp only [dite_eq_left hm, Family.padNum, Equiv.apply_symm_apply]
    exact congrArg some (by omega)
  · rename_i h
    have hm : ¬w / 128 < A.laneEnd := by omega
    simp only [dite_eq_right hm, Family.padNum, lanePads]
    exact congrArg some (by omega)

theorem js2_copy (w : Nat) (hw : w < 128 * Geometry.joinSplit2.finalWords)
    (hlo : 128 * (Family.joinSplit2.cube + Family.joinSplit2.home) ≤ w) :
    copyIndex 30887 128 w = some (Family.joinSplit2.padNum (Family.joinSplit2.copy w hw hlo)) :=
  model_copy Family.joinSplit2 30887 w rfl (by decide +kernel) (by decide +kernel) hw hlo

/-- Which of the implementation's 3,072 independent draws supplies each model pad. -/
def modelDrawIndex {G : Geometry} (A : Family G) : A.placement.PadIdx → Nat
  | .inl (j, j', b) => flatWord A (j, j', A.blk (.inl b))
  | .inr (.inl (j', b)) => flatWord A (LayoutS.top G, j', A.blk (.inr (.inl b)))
  | .inr (.inr σ) => flatWord A (A.placement.homePos σ)

/-- The right-aligned 30,887 logical payload words of the JS2 model. -/
def js2Payload : DataLayout Family.joinSplit2.placement (Fin 30887) :=
  Family.joinSplit2.data 3161 (by decide +kernel) (by decide +kernel)

/-- At each logical data position the executable Rust-style mask reads the same word as
the model's sum of the embedded data and the pad matrix, for arbitrary data and raw draws. -/
theorem js2_masked_payload {B : Type} [Field B] (raw logical : Nat → B) (d : Fin 30887) :
    maskedWord 0 (· + ·) raw logical 30887 128 (3161 + d) =
      (wordAt (js2Payload.pos d))
        (js2Payload.E (fun k => logical k.val) +
          LayoutS.P Family.joinSplit2.placement (fun pad => raw (modelDrawIndex Family.joinSplit2 pad))) := by
  let w : Nat := 3161 + d
  have hd := d.isLt
  have hlo : 128 * (Family.joinSplit2.cube + Family.joinSplit2.home) ≤ w := by
    change 3072 ≤ 3161 + d.val
    omega
  have hw : w < 128 * Geometry.joinSplit2.finalWords := by
    change 3161 + d.val < 34048
    omega
  have hge : ¬w < 3072 := Nat.not_lt.mpr hlo
  rw [map_add, js2Payload.wordAt_E_pos, wordAt_P_of_pad _ (js2Payload.pad_pos d)]
  change maskedWord 0 (· + ·) raw logical 30887 128 w =
    logical d.val + raw (flatWord Family.joinSplit2
      (Family.joinSplit2.placement.homePos (Family.joinSplit2.copy w hw hlo)))
  rw [model_home _ rfl, maskedWord, ite_eq_right hge, js2_copy w hw hlo]
  dsimp only
  congr 1
  change (if 3161 ≤ 3161 + d.val ∧ 3161 + d.val < 34048 then
    logical (3161 + d.val - 3161) else 0) = logical d.val
  simp [show 3161 + d.val < 34048 by omega]

private theorem js2_padNum_lt (σ : Family.joinSplit2.placement.HPad) :
    Family.joinSplit2.padNum σ < copiedPads 30887 128 := by
  rcases σ with ⟨j, i⟩ | i
  · have hj := (Family.joinSplit2.lane₁ j).isLt
    have hi : i.val < 64 := i.isLt
    change (Family.joinSplit2.lane₁ j).val + 8 * i.val < 690
    omega
  · have hi : i.val < 178 := i.isLt
    change 512 + i.val < 690
    omega

/-- The physical home word in the executable mask and in the model carries exactly the
same raw draw, for each of the 690 copied JS2 pads. -/
theorem js2_masked_home {B : Type} [Field B] (raw logical : Nat → B) (σ : Family.joinSplit2.placement.HPad) :
    maskedWord 0 (· + ·) raw logical 30887 128 (home (Family.joinSplit2.padNum σ)) =
      (wordAt (Family.joinSplit2.placement.homePos σ))
        (js2Payload.E (fun k => logical k.val) +
          LayoutS.P Family.joinSplit2.placement (fun pad => raw (modelDrawIndex Family.joinSplit2 pad))) := by
  have hcap : copiedPads 30887 128 ≤ 1680 := by decide +kernel
  have hi := js2_padNum_lt σ
  have hw := (home_bounds (Nat.lt_of_lt_of_le hi hcap)).2.1
  rw [map_add, js2Payload.wordAt_E_homePos, wordAt_P_homePos, zero_add]
  change maskedWord 0 (· + ·) raw logical 30887 128 (home (Family.joinSplit2.padNum σ)) =
    raw (flatWord Family.joinSplit2 (Family.joinSplit2.placement.homePos σ))
  rw [model_home Family.joinSplit2 rfl σ]
  simp [maskedWord, hw, entropyIndex_home hcap hi]

/-- The copy numbers agree on the whole KS payload, including its filler. -/
theorem ks_copy (w : Nat) (hw : w < 128 * Geometry.keySwitch.finalWords) (hlo : 3072 ≤ w) :
    copyIndex 3665 128 w = some (Family.keySwitch.padNum (Family.keySwitch.copy w hw hlo)) :=
  model_copy Family.keySwitch 3665 w rfl (by decide +kernel) (by decide +kernel) hw hlo

/-- The schedule projection is parametric in the slack bits. Neither the
recorder nor the checker infers an entropy law from a concrete tape. -/
def scheduleOf (p : Spec.Profile) (d : Dimensions) (l : Layout) (slack : Nat) :
    Recovery.Profile where
  eqLog := d.eqLog
  degree := d.degree
  gateRounds := d.rounds
  groups := d.groups
  batchRounds := if p.products < 4 then 0 else ceilLg p.products
  columns := 25
  columnBits := d.columnBits
  logBits := l.logBits
  folds := 2*p.columns
  foldBits := 64+p.rowLog
  quotientBits := 24
  columnsLog := l.logBits-p.rowLog
  rowsLog := p.rowLog
  gateLog := d.gateLog
  productLog := d.productLog
  lanes := 128
  slackBits := slack

def keyProfile (c : Circuit) :=
  match c with
  | .js2 => Recovery.Profile.joinSplit2
  | .ks => Recovery.Profile.keySwitchKey

def padAddresses (c : Circuit) :=
  match c with
  | .js2 => Recovery.joinSplit2Addresses
  | .ks => Recovery.keySwitchKeyAddresses

/-- **An accepted key switch authorization key has the schedule, the six pad offsets and the
logical data size of the key switch profile with the layers of the product trees checked at one
point** (`Recovery.Profile.atPoint`, the variant of `zakura-core/common` pull request 1474, which
the Rust of the pinned revision runs). The schedule fields that the key measures are those of
`Recovery.Profile.keySwitchKey`; the flag is not a measured field. The data size is `2941`
witness words, `594` mask words and `130` words of trace packing, `3665` in all
(`Recovery.keySwitchKey_atPoint_dataWords`); without the flag the model has `621` mask words and
`3692`.

This is the key switch half of the earlier statement for both circuits. The IronwoodJoinSplit
half is left out because it is false at the pinned key, and no model of its protocol exists:
the twelve Pallas products of that key are batched and checked at one point, as the layers are,
and the model has either their product sumcheck (without the flag) or a hybrid (with it: the
layers at the point, the Pallas products as before). At the pinned key the two last offsets
differ: the quotient offset and the end of the pads are `3845888` and `30049 * 128`, where
`joinSplit2Addresses` has `3845632` and `30047 * 128` (the key has `144` Pallas pad words, the
model `143`). The data size `Recovery.dataWords (Recovery.Profile.joinSplit2 slack) 30049` is
`30918` without the flag, where the key has `30887` active words; with the flag (the hybrid) it
is `30887`. The schedule fields and the first four offsets agree. -/
theorem accepted_profile (t : KeyTrace) (h : checkKey t = .ok ()) (hc : t.circuit = .ks)
    (slack : Nat) :
    let l := layoutFor .ks t.sections
    let p := profile .ks
    let a := Recovery.keySwitchKeyAddresses
    ∃ d, Spec.measure .ks t.sections t.expansion = .ok d ∧
      (scheduleOf p d l slack).atPoint = (Recovery.Profile.keySwitchKey slack).atPoint ∧
      [128*l.first, 128*(l.first+2*p.columns), 128*(l.pallasStart-2*l.logBits),
       128*l.pallasStart, 128*(l.pallasStart+2*p.arith), 128*l.witness] =
      [a.firstBit,a.columnStart,a.roundStart,a.pallasStart,a.quotientStart,a.endBit] ∧
      Recovery.dataWords (Recovery.Profile.keySwitchKey slack).atPoint l.witness = l.active := by
  have hp := key_trace_refines t h
  rw [hc] at hp
  refine ⟨_, hp.2, ?_⟩
  simp only [layoutFor, hp.1.1.2.1]
  exact ⟨rfl, by decide +kernel, Recovery.keySwitchKey_atPoint_dataWords slack⟩

def OpeningComparison (c : Circuit) (v : List Nat) : Prop :=
  match c with
  | .js2 => traceGeometry v = openingGeometry KeyOpening.joinSplit2 ∧
      traceWorkWidths v 18 = Recovery.joinSplit2BitsList
  | .ks => traceGeometry v = openingGeometry KeyOpening.keySwitch ∧
      traceWorkWidths v 13 = Recovery.keySwitchBitsList

private theorem derived_policy (c : Circuit) (s : Sections) :
    (derive (profile c) s).policy = numbers (keyPolicy c s) := by
  simp only [derive, keyPolicy, layoutFor]

private theorem compare_fixed (c : Circuit) : OpeningComparison c (fixedPolicy c) := by
  cases c <;> simp only [OpeningComparison, fixedPolicy]
  · exact ⟨js2_geometry, js2_work_widths⟩
  · exact ⟨ks_geometry, ks_work_widths⟩

theorem accepted_policy (t : KeyTrace) (h : checkKey t = .ok ()) :
    t.key.policy = numbers (fixedPolicy t.circuit) ∧
    OpeningComparison t.circuit (fixedPolicy t.circuit) := by
  have hp := key_trace_refines t h
  refine ⟨?_, compare_fixed t.circuit⟩
  rw [hp.1.2.1, derived_policy, fixed_policy t.circuit t.sections hp.1.1.2.1]

/-- An accepted JS2 key supplies the DKT26 parameters of the Recovery proof,
including the tree sizes used in the room inequalities. -/
theorem accepted_js2_room (t : KeyTrace) (h : checkKey t = .ok ()) (hc : t.circuit = .js2) :
    let v := fixedPolicy .js2
    t.key.policy = numbers v ∧
    traceGeometry v = openingGeometry KeyOpening.joinSplit2 ∧
    traceWorkWidths v 18 = Recovery.joinSplit2BitsList ∧
    GoodProb.CheckRoom Geometry.joinSplit2 joinSplit2S (v.getD 6 0) (v.getD 15 0) 88 := by
  have ha := accepted_policy t h
  rw [hc] at ha
  refine ⟨ha.1, ha.2.1, ha.2.2, ?_⟩
  rw [fixedPolicy, policy_js2]
  exact GoodProb.joinSplit2_checkRoom

/-- The two tree sizes in an accepted KS key are exactly the sizes used
by the grouped completeness proof. Its hypotheses on the opening geometry,
work widths and room require no change to the production layout. -/
theorem accepted_ks_room (t : KeyTrace) (h : checkKey t = .ok ()) (hc : t.circuit = .ks) :
    let v := fixedPolicy .ks
    t.key.policy = numbers v ∧
    traceGeometry v = openingGeometry KeyOpening.keySwitch ∧
    traceWorkWidths v 13 = Recovery.keySwitchBitsList ∧
    GoodProb.CheckRoomHalf Geometry.keySwitch keySwitchS (v.getD 6 0) (v.getD 15 0) := by
  have ha := accepted_policy t h
  rw [hc] at ha
  refine ⟨ha.1, ha.2.1, ha.2.2, ?_⟩
  rw [fixedPolicy, policy_ks_auth]
  exact Prune.keySwitch_checkRoomHalf

end PQZcash.Hinoki.TraceRefinement.Internal
