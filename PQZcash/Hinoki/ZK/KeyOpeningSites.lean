module

public import PQZcash.Hinoki.ZK.RecoveryPolicyBits
public import PQZcash.Hinoki.ZK.KeyOpeningRust

@[expose] public section

/-!
# The schedule of the searches at a key opening, as sizes

`RecoverySites.lean` defines the layout `keyWorkChains` for a geometry, caps and the sites of
a step list, and proves what it needs from two predicates: `OpenSized`, on the sites of the
opening at a geometry, and `StepSites.Sized`, on the sites of the step list. This file proves
`OpenSized` at the four Recovery keys and the key switch of `KeyOpening.lean`, and records the
sizes of the step lists of the production keys.

## What is a reading and what is a size

At `2 ^ 15` words the sites of the step list are a table read off the Rust site by site
(`labelSites`, `recoverySteps`), at the revision `aebabca8`. At the other key openings **no
table of sites is given**. A step list is a parameter `T : StepSites` of the theorems, and a
key fixes only its sizes: `StepSites.Sized T r cb nc` with `cb.length` and `nc` the numbers of
`KeySizes`. So the schedule at the production keys is **not a site-by-site reading of the
Rust**: nothing here says in which order the searches and the squeezes of a production proof
come, nor in which transcript. The sites of the opening are those of `openSites₁`,
`openSites₂`, `openSites₃`, a reading of `pcs/beep/mod.rs` at `aebabca8` that takes the
geometry as a parameter.

The numbers of `KeySizes` are measurements of one honest proof per key of the Rust: the data
words, the searches of the compact proof and the searches of the circuit transcript. Those of the
four Recovery keys are at the revision `9e958c4c` (`notes/key-profiles-tz.md`, section 2), those
of the key switch at `8fd5d966` (`notes/rust-drift.md`, section 2). The probe of
`notes/key-profiles-3072.md` (section 2) ran on a local branch of the Rust on top of `9193b6fe`,
whose relations and policies are those of `9193b6fe`, and measures the same numbers at all five
keys. They are not derived from a key in this file. The key probe of common `a71b2fe4`
(`notes/fixed-placement.md`, section 3) measured the data words and the opening policy of
OrchardRecovery, SaplingRecovery and JS5 again, not these counts of searches.
`KeyProfiles.lean` has the measured profiles of the five keys, and `KeyProfilesRom.lean` proves
`StepSites.Sized` with these numbers for the sites `StepSites.ofProfile` of each profile. Review 9
(`notes/review9.md`) compared the order of those sites with one measured honest proof of the Rust at
`8fd5d966` for each key. They agree after two listed differences, by a script outside the Lean and
not by a theorem (`KeyProfilesRom.lean`, "What is fixed, and where it comes from").

## Results

* `joinSplit2_openSized`, `orchardRecovery_openSized`, `saplingRecovery_openSized`,
  `joinSplit5_openSized`, `keySwitch_openSized`: the sizes of the opening, by evaluation.
* `KeySizes` and its five values.
* `keyBlocks`: an upper bound on the blocks that an attempt reads from the transcript oracle,
  from sizes; and its value at each key with the cap `128` of the model
  (`joinSplit2_keyBlocks`, `orchardRecovery_keyBlocks`, `saplingRecovery_keyBlocks`,
  `joinSplit5_keyBlocks`, `keySwitch_keyBlocks`).
* `keyBlocks_mono`: `keyBlocks` grows with each number of searches and with the squeezes.

| Key | Squeezes of the opening | Searches | `keyBlocks` at `n + s` |
| --- | --- | --- | --- |
| IronwoodJoinSplit, two inputs | `35 + 66 + 119` | `357 + 18 + 40` | `3 * n + 130614409` |
| OrchardRecovery | `35 + 66 + 124` | `369 + 18 + 41` | `3 * n + 111346855` |
| SaplingRecovery | `35 + 66 + 127` | `370 + 18 + 43` | `3 * n + 111674551` |
| IronwoodJoinSplit, five inputs | `35 + 66 + 124` | `394 + 18 + 44` | `3 * n + 113378505` |
| key switch | `35 + 130 + 203` | `300 + 18 + 34` | `3 * n + 32900602` |

`s` is the squeezes of the opening and the two binding points: `222`, `227`, `230`, `227` and
`370`.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures RustDecoder

/-! ## The sizes of the opening -/

/-- **The sizes of the opening of IronwoodJoinSplit with two inputs**, with the caps `64` and a wide
challenge of `64` blocks: `35`, `66` and `119` squeezes in the three stages, and 18 searches. -/
theorem joinSplit2_openSized : OpenSized Geometry.joinSplit2 64 64 64 35 66 119 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (joinSplit2_squeezes n).1
  sum₂ := (joinSplit2_squeezes 0).2.1
  sum₃ := (joinSplit2_squeezes 0).2.2.1
  width := (joinSplit2_squeezes 0).2.2.2

/-- **The sizes of the opening of OrchardRecovery**, with the caps `64` and a wide challenge of `64`
blocks: `35`, `66` and `124` squeezes in the three stages, and 18 searches. -/
theorem orchardRecovery_openSized : OpenSized Geometry.orchardRecovery 64 64 64 35 66 124 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (orchardRecovery_squeezes n).1
  sum₂ := (orchardRecovery_squeezes 0).2.1
  sum₃ := (orchardRecovery_squeezes 0).2.2.1
  width := (orchardRecovery_squeezes 0).2.2.2

/-- **The sizes of the opening of SaplingRecovery**, with the caps `64` and a wide challenge of `64`
blocks: `35`, `66` and `127` squeezes in the three stages, and 18 searches. -/
theorem saplingRecovery_openSized : OpenSized Geometry.saplingRecovery 64 64 64 35 66 127 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (saplingRecovery_squeezes n).1
  sum₂ := (saplingRecovery_squeezes 0).2.1
  sum₃ := (saplingRecovery_squeezes 0).2.2.1
  width := (saplingRecovery_squeezes 0).2.2.2

/-- **The sizes of the opening of IronwoodJoinSplit with five inputs**, with the caps `64` and a
wide challenge of `64` blocks: `35`, `66` and `124` squeezes in the three stages, and 18 searches.
-/
theorem joinSplit5_openSized : OpenSized Geometry.joinSplit5 64 64 64 35 66 124 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (joinSplit5_squeezes n).1
  sum₂ := (joinSplit5_squeezes 0).2.1
  sum₃ := (joinSplit5_squeezes 0).2.2.1
  width := (joinSplit5_squeezes 0).2.2.2

/-- **The sizes of the opening of the key switch**, with the caps `128` and a wide challenge
of `128` blocks: `35`, `130` and `203` squeezes in the three stages, and 18 searches. -/
theorem keySwitch_openSized : OpenSized Geometry.keySwitch 128 128 128 35 130 203 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (keySwitch_squeezes n).1
  sum₂ := (keySwitch_squeezes 0).2.1
  sum₃ := (keySwitch_squeezes 0).2.2.1
  width := (keySwitch_squeezes 0).2.2.2

/-! ## The sizes of a key -/

/-- **The sizes of a key that the statements fix**: the number of data words of its witness,
the number of searches of the compact proof and the number of searches of the circuit
transcript of one proof. A profile is not part of it. -/
structure KeySizes where
  /-- The data words. -/
  dataWords : ℕ
  /-- The searches of the compact proof. -/
  compact : ℕ
  /-- The searches of the circuit transcript. -/
  circuit : ℕ

namespace KeySizes

/-- IronwoodJoinSplit with two inputs, `2 ^ 16` words: `30916` data words and `415` searches,
`357` of the compact proof, 18 of the opening and `40` of the circuit transcript. -/
def joinSplit2 : KeySizes := ⟨30916, 357, 40⟩

/-- OrchardRecovery, `2 ^ 16` words: `34525` data words and `428` searches, `369` of the compact
proof, 18 of the opening and `41` of the circuit transcript. -/
def orchardRecovery : KeySizes := ⟨34525, 369, 41⟩

/-- SaplingRecovery, `2 ^ 16` words: `51932` data words and `431` searches, `370` of the compact
proof, 18 of the opening and `43` of the circuit transcript. The data words are those at upstream
`18b3a519` (`51931` at `9e958c4c`; the public withdrawal limit of upstream `dfe5dda7` adds one
witness word); the searches were measured at `9e958c4c`. -/
def saplingRecovery : KeySizes := ⟨51932, 370, 43⟩

/-- IronwoodJoinSplit with five inputs, `2 ^ 17` words: `69332` data words and `456` searches,
`394` of the compact proof, 18 of the opening and `44` of the circuit transcript. -/
def joinSplit5 : KeySizes := ⟨69332, 394, 44⟩

/-- The key switch, `2 ^ 13` words: `3692` data words and `352` searches, `300` of the compact
proof, 18 of the opening and `34` of the circuit transcript. Measured at `8fd5d966`
(`notes/rust-drift.md`): `352 = 300 + 18 + 34`. -/
def keySwitch : KeySizes := ⟨3692, 300, 34⟩

end KeySizes

/-! ## The blocks of an attempt -/

/-- **An upper bound on the blocks that an attempt reads from the transcript oracle**, from
sizes: one block for each of its `n` squeezes, and `keySearchBlocks`, the lead blocks and the
blocks of the searches. It counts two lead blocks for every block of a stream, also for the
second block of a sample of 64 bytes, which has none. -/
def keyBlocks (ncb nc nb m : ℕ) (bb : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + keySearchBlocks ncb nc nb m bb n

/-- `keyBlocks` grows with the number of searches of the compact proof, the number of searches
of the circuit transcript and the number of squeezes. -/
theorem keyBlocks_mono {ncb ncb' nc nc' n n' : ℕ} (nb m : ℕ) (bb : ℕ → ℕ) (h₁ : ncb ≤ ncb')
    (h₂ : nc ≤ nc') (h₃ : n ≤ n') :
    keyBlocks ncb nc nb m bb n ≤ keyBlocks ncb' nc' nb m bb n' := by
  have e₁ := Nat.mul_le_mul_right (1 + 2 ^ 16) h₁
  have e₂ := Nat.mul_le_mul_right (1 + 2 ^ 10 * m) h₂
  unfold keyBlocks keySearchBlocks
  omega

/-- The 18 JS2 opening searches consume 101974034 blocks at cap 128. -/
theorem joinSplit2_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ joinSplit2Bits i * 128).sum = 101974034 := by
  decide +kernel

/-- At cap 128, the 18 searches of the OrchardRecovery and SaplingRecovery openings consume
`81788946` blocks with the widths `recovery16Bits`. -/
theorem recovery16_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = 81788946 := by
  decide +kernel

/-- The 18 searches of the opening at `2 ^ 17` words consume `81788946` blocks at the cap
`128` and the bits `recovery17Bits`. -/
theorem recovery17_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ recovery17Bits i * 128).sum = 81788946 := by
  decide +kernel

/-- The 18 searches of the opening of the key switch consume `8781842` blocks at the cap
`128` and the bits `keySwitchBits`. -/
theorem keySwitch_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ keySwitchBits i * 128).sum = 8781842 := by
  decide +kernel

/-- **An attempt at the sizes of IronwoodJoinSplit with two inputs reads at most `3 * n + 130614409`
blocks**, for `n` squeezes of the header reading and the step list (the two binding points and the
`220` squeezes of the opening are the `222`); `130613663` are blocks of the 415 searches at the cap
`128`. -/
theorem joinSplit2_keyBlocks (n : ℕ) :
    keyBlocks 357 40 18 128 joinSplit2Bits (n + 222) = 3 * n + 130614409 := by
  have h := joinSplit2_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ joinSplit2Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of OrchardRecovery reads at most `3 * n + 111346855` blocks**, for `n`
squeezes of the header reading and the step list (the two binding points and the `225` squeezes of
the opening are the `227`); `111346092` are blocks of the 428 searches at the cap `128`. -/
theorem orchardRecovery_keyBlocks (n : ℕ) :
    keyBlocks 369 41 18 128 recovery16Bits (n + 227) = 3 * n + 111346855 := by
  have h := recovery16_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of SaplingRecovery reads at most `3 * n + 111674551` blocks**, for `n`
squeezes of the header reading and the step list (the two binding points and the `228` squeezes of
the opening are the `230`); `111673775` are blocks of the 431 searches at the cap `128`. -/
theorem saplingRecovery_keyBlocks (n : ℕ) :
    keyBlocks 370 43 18 128 recovery16Bits (n + 230) = 3 * n + 111674551 := by
  have h := recovery16_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of IronwoodJoinSplit with five inputs reads at most
`3 * n + 113378505` blocks**, for `n` squeezes of the header reading and the step list (the two
binding points and the `225` squeezes of the opening are the `227`); `113377736` are blocks of the
456 searches at the cap `128`. -/
theorem joinSplit5_keyBlocks (n : ℕ) :
    keyBlocks 394 44 18 128 recovery17Bits (n + 227) = 3 * n + 113378505 := by
  have h := recovery17_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery17Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of the key switch reads at most `3 * n + 32900602` blocks**, for
`n` squeezes of the header reading and the step list and the caps `128` of the loops of the
positions (the two binding points and the `368` squeezes of the opening are the `370`);
`32899424` are blocks of the 352 searches at the cap `128`. -/
theorem keySwitch_keyBlocks (n : ℕ) :
    keyBlocks 300 34 18 128 keySwitchBits (n + 370) = 3 * n + 32900602 := by
  have h := keySwitch_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ keySwitchBits i * 128).sum = S at h ⊢
  subst h
  ring

end Recovery

end PQZcash.Hinoki.ZK
