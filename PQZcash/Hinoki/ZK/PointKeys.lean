module

public import PQZcash.Hinoki.ZK.KeyOpeningHiding
public import PQZcash.Hinoki.ZK.ClaimTables
public import PQZcash.Hinoki.ZK.KeyProfiles
public import PQZcash.Hinoki.ZK.RecoveryStops

@[expose] public section

/-!
# The two keys with one Pallas product, with the layers checked at one point

`zakura-core/common` pull request 1474 checks the products of a reduction together at one point
of an interpolation, when the reduction has at least two. `Profile.pointwise` is the flag of the
profile for it, and `Recovery.schedule` reads the flag in the product trees
(`Profile.pointTrees`). At a key with one product of terminal factors the Pallas reduction has
nothing to batch, so there the list with the flag is the whole step list of the pull request:
the key switch authorization and SaplingRecovery. This file states the facts at these two
profiles.

## What is proved

* `Profile.atPoint`: a profile with the flag set.
* `keySwitchKey_atPoint_pointTrees`, `saplingRecovery_atPoint_pointTrees`: the layers of the
  two profiles are checked at the point. `keySwitchKey_atPoint_scheduleWith`,
  `saplingRecovery_atPoint_scheduleWith`: the step list is the whole variant.
* `keySwitchKey_atPoint_dataWords`, `saplingRecovery_atPoint_dataWords`: the committed words
  for the witness words of today's keys, 27 and 31 fewer than without the flag.
* `keySwitchKey_atPoint_stopCounts`, `saplingRecovery_atPoint_stopCounts`: the values of a
  challenge of `F128` on which a step stops, 32 and 36 where the lists without the flag have
  16 and 18.
* `KeyNumbers.atPoint`, `keySwitchKey_atPoint_keyNumbers`,
  `saplingRecovery_atPoint_keyNumbers`: the integers asked of a key do not read the flag.
* `keySwitch_atPoint_successOnly_checked_hvzk_capstone`,
  `saplingRecovery_atPoint_successOnly_checked_hvzk_capstone`: hiding given the check for the
  clear prover with tables, conditional on `TableFacts`. They are
  `keySwitch_successOnly_checked_hvzk_capstone` and
  `saplingRecovery_successOnly_checked_hvzk_capstone`, which are stated for every profile, at
  the step facts that `TableFacts.stepFacts` proves for every profile. So they are for the
  table model only, where those theorems take `StepFacts` for any prover model.

## What is not proved

* That the step list, the layout of the mask words or the three forms at the point are those
  of the Rust of the pull request. They are a reading of it at `3d36b750e`, and no trace of
  that Rust is compared.
* That what the capstones publish at the two evaluations is the pair of the Rust. The record
  of `gkrEvals` is the pair `(u, v)` divided by the weight `l_M(ρ)` of the last node at the
  point `ρ` (`GkrProducts.evals`, `Interpolated.announce_eq_smul_normal`), and the published
  view holds that record; the Rust sends `(u, v)`. The map between them needs `ρ`, and is
  invertible past the point (`Interpolated.weight_last_ne_zero_of_pointRule`), but no
  statement applies it to the published view. The statements in the random-oracle model
  (`PointKeysRom.lean`) differ: they go through `Decoder.rounds` (`RecoveryRom.lean`), whose
  rounds send the weight times the record. The capstones of this file do not go through it
  and still publish the record.
* `TableFacts` without hypotheses. `pallas_tableFacts_of_data` proves it for every profile from
  `KeyNumbers` and facts on the circuit. `keySwitchKey_atPoint_keyNumbers` and
  `saplingRecovery_atPoint_keyNumbers` give `KeyNumbers` at the pad addresses of today's keys;
  the facts on the circuit stay assumed, as without the flag. `TablesMiniPoint.tableFacts`
  is an instance of `TableFacts` with the flag, at a miniature.
* Any numeral of SaplingRecovery with the change applied: its witness words are those of
  today's key. At the key switch authorization the committed words, the pad addresses and the
  searches were printed by probes in a scratch copy of the pull request
  (`PointKeysRom.lean`, `notes/what-if.md`).
* Any game in the random-oracle model in this file. `PointKeysRom.lean` has the
  zero-knowledge statement at the key switch authorization; SaplingRecovery has none.
* The other five keys. With the flag their list is a hybrid: the pull request also checks
  their Pallas products at one point, and `Recovery.schedule` does not.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Prune

namespace Profile

/-- The profile `p` with the products of a reduction checked at one point. -/
def atPoint (p : Profile) : Profile := { p with pointwise := true }

end Profile

/-! ## The two profiles -/

/-- The layers of the key switch authorization are checked at the point: it has 15 layers. -/
theorem keySwitchKey_atPoint_pointTrees (slackBits : ℕ) :
    (Profile.keySwitchKey slackBits).atPoint.pointTrees = true :=
  (by decide : (Profile.keySwitchKey 0).atPoint.pointTrees = true)

/-- The layers of SaplingRecovery are checked at the point. -/
theorem saplingRecovery_atPoint_pointTrees (slackBits : ℕ) :
    (Profile.saplingRecovery slackBits).atPoint.pointTrees = true :=
  (by decide : (Profile.saplingRecovery 0).atPoint.pointTrees = true)

/-- **At the key switch authorization the list with the flag is the whole variant**: its one
product of terminal factors is not batched. -/
theorem keySwitchKey_atPoint_scheduleWith (slackBits : ℕ) :
    scheduleWith (Profile.keySwitchKey slackBits).atPoint =
      schedule (Profile.keySwitchKey slackBits).atPoint :=
  scheduleWith_of_not_pointPallas rfl

/-- **At SaplingRecovery the list with the flag is the whole variant**: its one product of
terminal factors is not batched. -/
theorem saplingRecovery_atPoint_scheduleWith (slackBits : ℕ) :
    scheduleWith (Profile.saplingRecovery slackBits).atPoint =
      schedule (Profile.saplingRecovery slackBits).atPoint :=
  scheduleWith_of_not_pointPallas rfl

/-- **With the flag the key switch authorization commits `3665` words** for the `2941` witness
words of today's key: 594 mask words, 27 fewer than the 621 with a sacrifice for each layer,
and 130 words of trace packing. A probe of the pull request at `3d36b750e` printed the same
`3665` committed words and `2941` witness words on one honest proof of this key
(`notes/what-if.md`); no theorem relates the two. -/
theorem keySwitchKey_atPoint_dataWords (slackBits : ℕ) :
    dataWords (Profile.keySwitchKey slackBits).atPoint 2941 = 3665 := by
  have h0 : (Profile.keySwitchKey 0).atPoint.maskWords = 594 := by decide +kernel
  have h : (Profile.keySwitchKey slackBits).atPoint.maskWords =
      (Profile.keySwitchKey 0).atPoint.maskWords := rfl
  rw [dataWords, h, h0]
  rfl

/-- **With the flag SaplingRecovery commits `51901` words** for the `51037` witness words of
today's key: 734 mask words, 31 fewer than the 765 with a sacrifice for each layer, and 130
words of trace packing. The count of the pull request was not measured. -/
theorem saplingRecovery_atPoint_dataWords (slackBits : ℕ) :
    dataWords (Profile.saplingRecovery slackBits).atPoint 51037 = 51901 := by
  have h0 : (Profile.saplingRecovery 0).atPoint.maskWords = 734 := by decide +kernel
  have h : (Profile.saplingRecovery slackBits).atPoint.maskWords =
      (Profile.saplingRecovery 0).atPoint.maskWords := rfl
  rw [dataWords, h, h0]
  rfl

/-- **With the flag the step list of the key switch authorization stops on 32 values of a
challenge of `F128`**: the 31 nodes of the point of its 15 layers, and the zero challenge of
the sacrifice of the binary gates. Without the flag it stops on 16 (`keySwitchKey_stopCounts`).
The one sacrifice with a Pallas challenge stays. -/
theorem keySwitchKey_atPoint_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.keySwitchKey slackBits).atPoint = 1 ∧
      f128StopCount (Profile.keySwitchKey slackBits).atPoint = 32 := by
  have h : pallasStopCount (Profile.keySwitchKey 0).atPoint = 1 ∧
      f128StopCount (Profile.keySwitchKey 0).atPoint = 32 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.keySwitchKey 0).atPoint slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **With the flag the step list of SaplingRecovery stops on 36 values of a challenge of
`F128`**: the 35 nodes of the point of its 17 layers, and the zero challenge of the sacrifice
of the binary gates. Without the flag it stops on 18. -/
theorem saplingRecovery_atPoint_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.saplingRecovery slackBits).atPoint = 1 ∧
      f128StopCount (Profile.saplingRecovery slackBits).atPoint = 36 := by
  have h : pallasStopCount (Profile.saplingRecovery 0).atPoint = 1 ∧
      f128StopCount (Profile.saplingRecovery 0).atPoint = 36 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.saplingRecovery 0).atPoint slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-! ## The integers of the two keys -/

/-- **The integers asked of a key do not read the flag.** `KeyNumbers` for a profile is
`KeyNumbers` for the profile with the flag, at the same pad addresses: no field reads the mask
words of the product trees, which follow the witness words and the pads in the committed
vector. -/
theorem KeyNumbers.atPoint {Ad : PadAddresses} {p : Profile} {active limbBits digits : ℕ}
    (N : KeyNumbers Ad p active limbBits digits) :
    KeyNumbers Ad p.atPoint active limbBits digits where
  lanes := N.lanes
  fits := ⟨N.fits.folds_eq, N.fits.columns_eq, N.fits.logBits_eq, N.fits.foldBits_le,
    N.fits.columnBits_le, N.fits.quotientBits_le, N.fits.data_le, N.fits.end_le⟩
  pad := N.pad
  folds := N.folds
  active_le := N.active_le
  log := N.log
  pallas_count := N.pallas_count
  fold := N.fold
  count := N.count
  fold_le := N.fold_le
  fingerprint := N.fingerprint
  coordinate := N.coordinate
  shaped := ⟨N.shaped.group_pos, N.shaped.products_le⟩
  degree_pos := N.degree_pos
  group_le := N.group_le
  digits := N.digits

/-- **The integers of the key switch authorization with the flag**, at the pad addresses of
today's key. With them `pallas_tableFacts_of_data` proves `TableFacts` for the prover built at
these addresses from the facts on the circuit that it asks without the flag. A probe of the
pull request at `3d36b750e` printed, on one honest proof of this key, the same witness words,
pad addresses and `31` Pallas pad words as at its base (`notes/what-if.md`); that the bits of
the witness are those of today's key is a reading, and no theorem relates the probe to this
statement. -/
theorem keySwitchKey_atPoint_keyNumbers (slackBits : ℕ) :
    KeyNumbers keySwitchKeyAddresses (Profile.keySwitchKey slackBits).atPoint 16 20 13 :=
  (keySwitchKey_keyNumbers slackBits).atPoint

/-- **The integers of SaplingRecovery with the flag**, at the pad addresses of today's key.
That the pull request leaves the witness bits and the Pallas pad words of this key as they
are is a reading; nothing was measured at this key with the change applied. -/
theorem saplingRecovery_atPoint_keyNumbers (slackBits : ℕ) :
    KeyNumbers saplingRecoveryAddresses (Profile.saplingRecovery slackBits).atPoint 98 20 13 :=
  (saplingRecovery_keyNumbers slackBits).atPoint

/-! ## Hiding given the check -/

section Endpoints

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **Hiding given the check at the key switch authorization, with the layers checked at one
point.** For the profile of the key with the flag, whose step list is the whole variant
(`keySwitchKey_atPoint_scheduleWith`), for the clear prover with tables and for every
satisfying witness, what the retrying prover publishes has the law of `retrySimulator`, which
takes no witness.

Named assumptions: `hwords`, at most `3712` committed words; `TF`, the facts on the circuit
tables (`TableFacts`), which the hashed statements of the keys also rest on and which are open
for every circuit of Hinoki; `hall`, every header is possible. The theorem is narrower than
`keySwitch_successOnly_checked_hvzk_capstone`, which takes `StepFacts` for any prover model:
it fixes the table model and is that theorem at `TF.stepFacts`. No fact on the new steps is
assumed: `TableFacts` does not mention them, and `TableFacts.stepFacts` proves theirs.

It does not cover the hash layer, the probability that an attempt fails, a view that contains
a failed attempt, that the list is the order of the Rust, or that the published record of the
two evaluations is the pair of the Rust: it is that pair divided by the weight of the last
node at the point (module docstring; the statements of `PointKeysRom.lean` send the pair). -/
theorem keySwitch_atPoint_successOnly_checked_hvzk_capstone {slackBits : ℕ}
    {P : Compiled (Profile.keySwitchKey slackBits).atPoint Fp Fq2 Stmt Hd
      (Fin Geometry.keySwitch.pins → F128)}
    {C : Committed (Profile.keySwitchKey slackBits).atPoint P.witnessWords Fp Fq2 Stmt Wit}
    {S : Source (Profile.keySwitchKey slackBits).atPoint Fp Fq2 Stmt Hd
      (Fin Geometry.keySwitch.pins → F128)}
    {M₀ : ProverModel (sorts Fp Fq2) (kind (Profile.keySwitchKey slackBits).atPoint) Stmt Wit Hd
      (Fin Geometry.keySwitch.pins → F128)
      (Data (Profile.keySwitchKey slackBits).atPoint P.witnessWords)}
    {Part : FinalPub (Profile.keySwitchKey slackBits).atPoint Fp Fq2 Stmt Hd Geometry.keySwitch
      OC → Type*}
    (hwords : dataWords (Profile.keySwitchKey slackBits).atPoint P.witnessWords ≤ 3712)
    (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (TF : TableFacts P C S M₀ (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub (Profile.keySwitchKey slackBits).atPoint Fp Fq2 Stmt Hd Geometry.keySwitch
        OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw (tableModel P C S M₀) (replay (Why := Why) P header)
        (tapes ν (schedule (Profile.keySwitchKey slackBits).atPoint))
        (keySwitchLayout _ P.witnessWords hwords) F piv ν'
        (checkOf (keySwitchLayout _ P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout _ P.witnessWords hwords)
        F piv ν'
        (checkOf (keySwitchLayout _ P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c) :=
  keySwitch_successOnly_checked_hvzk_capstone hwords F piv ν' TF.stepFacts hall part c

/-- **Hiding given the check at SaplingRecovery, with the layers checked at one point.** For
the profile of the key with the flag, whose step list is the whole variant
(`saplingRecovery_atPoint_scheduleWith`), for the clear prover with tables and for every
satisfying witness, what the retrying prover publishes has the law of `retrySimulator`, which
takes no witness.

Named assumptions: `hblocks`, the committed words fill 406 blocks; `TF`, the facts on the
circuit tables (`TableFacts`), open for every circuit of Hinoki; `hall`, every header is
possible. As at the key switch authorization, the theorem fixes the table model, where
`saplingRecovery_successOnly_checked_hvzk_capstone` takes `StepFacts` for any prover model.
What it does not cover is listed at `keySwitch_atPoint_successOnly_checked_hvzk_capstone`. -/
theorem saplingRecovery_atPoint_successOnly_checked_hvzk_capstone {slackBits : ℕ}
    {P : Compiled (Profile.saplingRecovery slackBits).atPoint Fp Fq2 Stmt Hd
      (Fin Geometry.saplingRecovery.pins → F128)}
    {C : Committed (Profile.saplingRecovery slackBits).atPoint P.witnessWords Fp Fq2 Stmt Wit}
    {S : Source (Profile.saplingRecovery slackBits).atPoint Fp Fq2 Stmt Hd
      (Fin Geometry.saplingRecovery.pins → F128)}
    {M₀ : ProverModel (sorts Fp Fq2) (kind (Profile.saplingRecovery slackBits).atPoint) Stmt Wit
      Hd (Fin Geometry.saplingRecovery.pins → F128)
      (Data (Profile.saplingRecovery slackBits).atPoint P.witnessWords)}
    {Part : FinalPub (Profile.saplingRecovery slackBits).atPoint Fp Fq2 Stmt Hd
      Geometry.saplingRecovery OC → Type*}
    (hblocks :
      (dataWords (Profile.saplingRecovery slackBits).atPoint P.witnessWords + 127) / 128 = 406)
    (F : Frame F128 Geometry.saplingRecovery Hd OC)
    (piv : Fin Geometry.saplingRecovery.pins → saplingRecoveryS.PadIdx) (ν' : PMF OC)
    (TF : TableFacts P C S M₀ (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.saplingRecovery.pins → F128)
      (pub : FinalPub (Profile.saplingRecovery slackBits).atPoint Fp Fq2 Stmt Hd
        Geometry.saplingRecovery OC),
      (Fin Geometry.saplingRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw (tableModel P C S M₀) (replay (Why := Why) P header)
        (tapes ν (schedule (Profile.saplingRecovery slackBits).atPoint))
        (saplingRecoveryLayout _ P.witnessWords hblocks) F piv ν'
        (checkOf (saplingRecoveryLayout _ P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (saplingRecoveryLayout _ P.witnessWords hblocks) F piv ν'
        (checkOf (saplingRecoveryLayout _ P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c) :=
  saplingRecovery_successOnly_checked_hvzk_capstone hblocks F piv ν' TF.stepFacts hall part c

end Endpoints

end PQZcash.Hinoki.ZK.Recovery
