module

public import PQZcash.Hinoki.Common.Reduction

@[expose] public section

/-!
# What the compact S1 header commits to

The opening transcript absorbs a point, the coefficients of a bit-linear
map, and mask weights. Recover the dense weights from those three lists.
The lengths of the lists are fixed by the layout, independently of the proof.
-/

namespace PQZcash.Hinoki.Common

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields
open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition (Stages)

structure Description where
  point : List F128
  coefficients : List F128
  masks : List F128

def describe (n : ℕ) (out : RingSwitch.Output) : Description :=
  let mul := F128.mulFast
  let batch := RingSwitch.BitLinear.new (out.trace.delta.toArray.map fun d => mul d d)
  ⟨out.terminal.point.drop 7,
    (RingSwitch.packingCoefficients mul (RingSwitch.dualBasis mul) out.terminal batch).toList,
    out.packed.weights.toList.drop n⟩

def Description.expand (d : Description) (n : ℕ) : List F128 :=
  let table := (Bitz.eqTable F128.mulFast d.point).extract 0 n
  (table.map (RingSwitch.BitLinear.new d.coefficients.toArray).at).toList ++ d.masks

def Description.messages (d : Description) : List (List UInt8) :=
  [d.point, d.coefficients, d.masks].flatMap fun xs =>
    encodeU64 xs.length :: xs.map Bitz.fieldBytes

theorem descriptor_eq (n : ℕ) (out : RingSwitch.Output) :
    descriptor n out = encodeU64 n :: (describe n out).messages := rfl

variable {key : Key} {inputs : List (List Fp)} {bytes : List UInt8} {O : blake3.Tables}
  {params : Parameters} {s : Stages} {setup : RingSwitch.Setup}

theorem witnessWords_eq (hp : parameters? key = some params)
    (hs : key.ringSwitchSetup? = some setup) :
    params.witnessWords = setup.masks.witnessWords := by
  obtain ⟨layout, hl, _, hm⟩ := Key.of_ringSwitchSetup? hs
  unfold parameters? at hp
  obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_, hl', hp⟩ := Option.bind_eq_some_iff.mp hp
  cases Option.some.inj (hl.symm.trans hl')
  obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  cases hp
  rw [hm]

theorem expand_of_pack {n : ℕ} {out : RingSwitch.Output}
    (fits : n ≤ 2 ^ (out.terminal.point.length - 7))
    (h : out.packed.weights = (RingSwitch.pack F128.mulFast (RingSwitch.dualBasis F128.mulFast)
      n out.terminal out.reduced.batched.maskWeights out.trace).weights) :
    (describe n out).expand n = out.packed.weights.toList := by
  let table := (Bitz.eqTable F128.mulFast (out.terminal.point.drop 7)).extract 0 n
  have size : table.size = n := by
    unfold table
    rw [Array.size_extract, RingSwitch.size_eqTable, List.length_drop]
    omega
  simp only [Description.expand, describe, Array.toArray_toList, h, RingSwitch.pack,
    Array.toList_append, List.append_assoc]
  rw [List.drop_left' (by rw [Array.length_toList, Array.size_map]; exact size)]

theorem Accepted.expands (h : Accepted O key inputs bytes params s) :
    (describe params.witnessWords s.switched).expand params.witnessWords =
      s.switched.packed.weights.toList := by
  obtain ⟨setup, hs, left⟩ := Key.of_ringSwitchUsing h.reductions.switched
  rw [witnessWords_eq h.parameters hs]
  apply expand_of_pack
  · rw [left.point_length]
    exact (RingSwitch.Packing.fits_of_ringSwitchSetup? hs).witnessWords
  have run := h.reductions.switched
  rw [Key.ringSwitch, Key.runTables_ringSwitchUsing O hs, Option.some.injEq,
    RingSwitch.runTables_run] at run
  split at run
  · cases run
  split at run
  · cases run
  rename_i _ _ switched
  rw [← Except.ok.inj run]
  exact congrArg RingSwitch.Packed.weights (RingSwitch.of_switch switched).2.2.2.1

private theorem field_inj : Function.Injective Bitz.fieldBytes :=
  Function.LeftInverse.injective Bitz.fieldOfBytes_fieldBytes

theorem Description.eq_of_messages {d d' : Description}
    (hp : d.point.length = d'.point.length) (hc : d.coefficients.length = d'.coefficients.length)
    (h : d.messages = d'.messages) : d = d' := by
  cases d
  cases d'
  simp only [messages, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.append_nil,
    List.cons.injEq] at h
  obtain ⟨p, rest⟩ := List.append_inj h.2 (by rw [List.length_map, List.length_map]; exact hp)
  obtain ⟨c, rest⟩ := List.append_inj (List.cons.inj rest).2
    (by rw [List.length_map, List.length_map]; exact hc)
  have inj := List.map_injective_iff.mpr field_inj
  rw [inj p, inj c, inj (List.cons.inj rest).2]

theorem Accepted.description_lengths (h : Accepted O key inputs bytes params s)
    (hs : key.ringSwitchSetup? = some setup) :
    let d := describe params.witnessWords s.switched
    d.point.length = setup.grid.logBits - 7 ∧ d.coefficients.length = 128 ∧
      d.masks.length = setup.masks.affineWords + 2 * setup.grid.logBits + 130 := by
  obtain ⟨_, hs', left⟩ := Key.of_ringSwitchUsing h.reductions.switched
  cases Option.some.inj (hs.symm.trans hs')
  have fits := (RingSwitch.Packing.fits_of_ringSwitchSetup? hs).witnessWords
  simp only [describe, List.length_drop, left.point_length, RingSwitch.packingCoefficients,
    Array.length_toList, Array.size_map, Array.size_range, left.weights_size,
    witnessWords_eq h.parameters hs, min_eq_left fits, true_and]
  omega

/-- In any two accepted runs at the same key, equality of opening
transcript histories, even with different trailing messages, fixes the
entire packed claim. In particular the extended weights are fixed before
the opening's first sample. -/
theorem Accepted.header_fixes_claim (h : Accepted O key inputs bytes params s)
    {O' inputs' bytes' s'} (h' : Accepted O' key inputs' bytes' params s')
    {trail trail' : List Transcript.Entry}
    (eq : (openingHeader params s.switched).map Transcript.Entry.absorbed ++ trail =
      (openingHeader params s'.switched).map Transcript.Entry.absorbed ++ trail') :
    s.switched.packed = s'.switched.packed := by
  obtain ⟨_, setup, _, hs⟩ := h.layouts
  obtain ⟨p, c, m⟩ := h.description_lengths hs
  obtain ⟨p', c', m'⟩ := h'.description_lengths hs
  have hp := p.trans p'.symm
  have hc := c.trans c'.symm
  have hm := m.trans m'.symm
  obtain ⟨headers, -⟩ := List.append_inj eq (by
    simp [openingHeader, policyHeader, descriptor_eq, Description.messages, hp, hc, hm])
  have raw := List.map_injective_iff.mpr
    (fun a b (hab : Transcript.Entry.absorbed a = .absorbed b) => by injection hab) headers
  unfold openingHeader at raw
  obtain ⟨front, target⟩ := List.append_inj' raw rfl
  simp only [policyHeader, descriptor_eq, List.cons_append, List.nil_append, List.cons.injEq,
    true_and, and_true] at front target
  obtain ⟨root, seed, values, context, desc⟩ := front
  have weights := h.expands.symm.trans ((congrArg (fun d : Description =>
    d.expand params.witnessWords) (Description.eq_of_messages hp hc desc)).trans h'.expands)
  have w := Array.toList_inj.mp weights
  have t := field_inj target
  simp only [Vector.toList_inj] at root seed values context
  generalize s.switched.packed = x, s'.switched.packed = y at root seed values context w t ⊢
  cases x
  cases y
  simp_all only

end PQZcash.Hinoki.Common
