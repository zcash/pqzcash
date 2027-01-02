# Review 12: the degree count and completeness at the key switch

Written 2026-12-26. Independent, read-only, focused review of the snapshot
(a scratch copy, not in this PR): `DegreeCount.lean`, `CoinFreeDegreeStep.lean`, `CoinFreeDegree.lean`,
`KeyOpeningSwitchDegree.lean`, `KeyProfilesSwitchDegree.lean`, the S94 block of
`TrustBoundary.lean`, the docstring changes of six files, and the prose that reports them
(`notes/keyswitch-completeness.md`, `notes/generic-geometry.md` §9.4 and §9.5,
`generic.draft` [15], the working plan, the progress log; these three are not in this PR). Nothing was built and nothing was run in
Lean. Lean line numbers are those of the snapshot; note, working-plan and progress-log line numbers
are those of the live files on this date. Scripts and log, scratch files not in this PR:
`arith.py`, `arith2.py`, `wide.py`, `log.md`.

Result: **1 blocker, 4 should fix, 9 notes.** No Lean statement is false or vacuous as far as I
checked. The blocker is a blocker only by the second clause of the brief ("a status claim that
is the reverse of the truth"): sentences that still say the key switch has no completeness
statement or no proved `pS`. They understate what is proved. If the bar for "blocker" is a
false or vacuous Lean statement, read B1 as a should fix.

What holds, in one paragraph. `coinFreeBadPruned_degree_prob_le` bounds the same set, under the
same `patternLaw`, that `keySwitch_attempt_fail_struct_prob_le` takes as `Struct`; its
hypotheses are honest and jointly satisfiable at many geometries; the intermediate statements
say what the argument needs; the right-hand side is the formula of the docstring. Every
constant of the key switch recomputes exactly. The exhaustion endpoints have the hypotheses of
the conditional theorem minus the positional one plus the base field, the same game as the
zero-knowledge endpoint, and the shape of the endpoints of the other keys. Every use of
`CoinFreeIndepPruned` is a hypothesis and is marked CONDITIONAL.

The finding I rate highest is S1: **the instance at the key switch takes `d = 31`, and the
theorem it instantiates holds for `d = 15` with a bound of `0.2797`, not `0.5779`.** The same
generic theorem gives `2^-128` from 70 attempts, not 162.

## Findings

### B1. blocker (by the brief's second clause), class (b): status sentences that still deny what S94 proved

Each of these is now the reverse of the truth. None is in a statement; each fix is a sentence.

Lean, snapshot (unchanged in the live tree when I looked):

- `KeyOpeningRom.lean:75-76`, module docstring, in bold: "**No unconditional completeness bound
  is stated for the key switch.**" The same file says the opposite at `1075-1077`, `1153-1154`
  and `1218`. This file is one of the six that S94 edited. Fix: "Completeness at the key
  switch is in `KeyOpeningSwitchDegree.lean`, with no hypothesis on the positions and a weak
  constant."
- `KeyOpeningRomComplete.lean:88-91`, "What is not shown": "**Nothing for the key switch.**
  `GoodProb.CheckRoom` fails at its opening (`keySwitch_not_checkRoom`), and no bound on the
  positions at which its pruned check fails is proved. `KeyOpeningSwitchRom.lean` has the chain
  of this file there with that bound as a hypothesis." "No bound … is proved" is false since
  `Prune.keySwitch_coinFreeBadPruned_degree_prob_le`. Fix: "Nothing for the key switch in this
  file. … a bound on the positions is proved by another count (`KeyOpeningSwitchDegree.lean`,
  `289 / 500`), and the chain of this file there is in `KeyOpeningSwitchRom.lean` and
  `KeyOpeningSwitchDegree.lean`."
- `KeyProfilesRom.lean:32`, the results table of a file titled "Zero knowledge and completeness
  at the five production keys": `| Key switch authorization | 2 ^ 13 | 1 / 2 ^ 152 | **no
  statement** |`. Lines `101-104` of the same docstring say where the statement is, so this one
  is qualified further down; the table read alone is wrong. Fix: put
  `(5781 / 10 ^ 4) ^ c + 1 / 2 ^ 152` (`KeyProfilesSwitchDegree.lean`) in the cell.

Prose:

- The working plan, lines 877-883, status paragraph, in bold: "**The key switch has no unconditional
  completeness statement:** … the statement is conditional on a bound `pS` for that set". The
  same paragraph says "**The key switch now has unconditional completeness of the retry
  policy**" at `911-912`. Fix: put 877-883 in the past tense or delete it. Also the working plan, line 888:
  "`…_exhaustion_prob_le` for the four Recovery keys": the key switch now has one too, in
  another file.
- `notes/key-profiles.md:13-14` ("Four of the five have a completeness statement; the key
  switch has none."), `:22` (table: "**none** (only the CONDITIONAL
  `keySwitch_rom_exhaustion_prob_le_of`, not restated at the profile)"), `:129-133` ("**No
  completeness statement** … CONDITIONAL on a bound `hatt` … that is not proved … and it is not
  restated with the profile fixed"), `:141-142` ("None at the key switch, where no bound on one
  attempt is proved"), `:650-651` ("Not done: **Completeness at the key switch**, in any
  unconditional form"). S94 did not touch this note.
- `notes/keyswitch-completeness.md`: the title ("where the Lean has no proof") and line 3
  ("nothing in Lean") are dated S88 and can stand as history, but §0 item 4 (`:54`, "It is not
  in Lean."), §11 OPEN (`:541`, "§9 is on paper. Until it is in Lean the key switch has no
  proved `pS`."; `:546`, "`67/10^6` … is arithmetic here, not a Lean theorem": it is
  `Prune.keySwitch_extraWide_prob_le`) and §9.3 (`:511`, "Not attempted here.") are the open
  list and the result list of the note and are now false. The one dated line at `:392` covers
  §9 only. Fix: the same dated line under §0 item 4 and under §11.

### S1. should fix, class (b) and question E: the key switch instance takes the largest admissible `d`; the smallest gives half the bound

Lean. `CoinFreeDegree.lean:541-555`: `d` is a free argument of
`coinFreeBadPruned_degree_prob_le`. Its hypotheses on `d` are `hdn`, `hdq`,
`hdm : d + G.queries₁ ≤ G.finalWords`, `hN` and `hroom : G.queries₀ * 2 ≤ d * 2 ^ G.lanes₁`.
The right-hand side grows with `d`. `KeyOpeningSwitchDegree.lean:79-82` applies it with
`(d := 31)`.

At the key switch every one of these holds for `d = 15`:

- `hroom`: `58 * 2 = 116 ≤ 15 * 8 = 120`.
- `hdm`: `15 + 33 = 48 ≤ 64`; `hdn`, `hdq`: numerals below `2 ^ 128`.
- `hN`: `keySwitchS.blockBlocks = finalWords - laneEnd = 64 - 64 = 0`
  (`LayoutSFamily.lean:177`, `KeyOpening.lean:181-189`), so `lowFinal keySwitchS` is everything
  and `hN` holds for every `d`: `fun u _ => Family.keySwitch.lowFinal_of_low u fun i hi =>
  absurd i.isLt (Nat.not_lt.mpr hi)`.

The bound is then (`arith2.py`, exact)

    33 * (15 * 4) / 8160 + 1653 / 8135 * (33 * (15 * 3) / 8160)
      = 1980/8160 + (1653/8135)(1485/8160) = 1237467/4425440 = 0.27963 ≤ 7/25

against `0.57789 ≤ 289/500` at `d = 31`. With `7/25 + 2/10^30 ≤ 2801/10^4`,
`(2801/10^4)^70 + 1/2^152 ≤ 1/2^128` holds (the first term is `0.698 / 2^128`) and fails at 69.
So the theorem already in the tree gives a cap of **70**, not 162. I did not build this
instance (the brief forbids it); every hypothesis above is a closed numeral fact or the
one-line `hN`.

Why it is right on paper: with `d < finalWords − queries₁` the rows at infinity are the
coordinates `d, …, d + q₁ − 1`, the argument runs on the vectors supported on the first
`d + q₁` coordinates (`lowSub`), and independence on a subspace gives independence on the
space (`linearIndependent_domRestrict_mono`, used at `CoinFreeDegree.lean:263-266`). Each row
then costs `2^L · d` positions, so the least `d` with room for the singles is the best:
`d = ⌈q₀ / 2^(lanes₁−1)⌉`. The note's formula at `d = 15` is `0.267`. This is consistent with
the floor the notes state for any count that ignores the basis, `q₀ q₁ / N₁ = 0.234`
(`generic-geometry.md` §9.4 (d) 5): `4 · 15 = 60` is just above `q₀ = 58`.

What says otherwise:

- `CoinFreeDegree.lean:17-18`: "with `d` the number of those final words minus `queries₁`, it
  needs `queries₀ ≤ d · 2 ^ (lanes₁ - 1)`". This describes one choice of `d`, the worst one,
  as if it were the theorem.
- `KeyOpeningSwitchDegree.lean:307-309`: "`162` attempts are what the proved bound needs";
  `KeyProfilesSwitchDegree.lean:354-356`: "`162` attempts are what the proved bound on the
  positions needs". The bound proved in `CoinFreeDegree.lean` needs 70.
- `KeyOpeningSwitchDegree.lean:46-49` and `generic-geometry.md:817-819` compare `289/500` with
  the note's `0.5521` and say the sharper count "would change the cap from 162 to 150 and
  nothing else". Both numbers are above what `d = 15` gives with the count that is formalized.
- The progress log, lines 3970-3972, and its open question 8 (lines 4062-4067) put "a cap of 162" to the
  designers as what the proved `2^-128` needs.

Smallest fix: `(d := 15)` and the `hN` above in
`keySwitch_coinFreeBadPruned_degree_prob_le`, with `e1 = 1980`, `e5 = 1485` and the constants
`7/25`, `2801/10^4`, 70 through the two new files and their prose. If the constants are kept,
say in the docstrings that `d` is free, that `d = 31` is a choice, and that `d = 15` gives
`0.28` and a cap of 70; and correct the three sentences on "what the proved bound needs". For
the other sizes the least `d` is 10 and gives `0.0172`, `0.0086`, `0.0043` at `2^15`, `2^16`,
`2^17`: no improvement on the bounds they have (this answers `generic-geometry.md:854`).

### S2. should fix, class (b): the note's constants `0.553` and 150 appear as results without the caveat

- The progress log, line 130, status table: "S94 | Lean: the degree count at the key switch
  (`pS ≤ 0.553`, unconditional) … | **done**, verified". The Lean has `289/500 = 0.578`. Fix:
  `pS ≤ 289/500`.
- `notes/keyswitch-completeness.md:48-54` (§0 item 4: "`pS ≤ 0.553`", "`(0.553 + 2/10^30)^c +
  1/2^152`, below `2^-128` from `c = 150` attempts") and `:63-64` ("instantiate the conditional
  theorems with `pS = 0.553`. Completeness at the key switch is then unconditional."). The
  dated line at `:392` says `0.5521` and 150 are not proved, but only a reader of §9 sees it.
  §0 is the result list. Fix: repeat the dated line under §0 item 4.

Where the caveat is present: `KeyOpeningSwitchDegree.lean:46-49`, `TrustBoundary.lean:4768-4770`,
`generic-geometry.md:817-819`, the progress log (lines 3964-3966), `generic.draft:430-440`. No Lean
file quotes `0.553` or 150.

### S3. should fix, class (b): "this key has what the four other production keys have"

`KeyProfilesSwitchDegree.lean:14-16`: "So this key has what the four other production keys have
in `KeyProfilesRom.lean`: completeness of the retry policy of the designed prover";
`:354` and `KeyOpeningSwitchDegree.lean:307`: "as the four other production keys have", "as the
other sizes have"; `TrustBoundary.lean:4777-4779`.

The four other keys have, in `KeyProfilesRom.lean`, three things the key switch does not:

1. `<key>_profile_sim_view_exists` (`:684`, `:914`, `:1149`, `:1400`): the simulator returns a
   view for some randomness. There is none at the key switch and no `keySwitch_sim_view_exists`
   below it. "What is not covered" (`KeyProfilesSwitchDegree.lean:34-39`) does not say so.
   `KeyProfilesRom.lean:36-38` still gives the old reason: "at the four keys with a
   completeness statement". The reason is gone: `keySwitch_attempt_fail_degree_prob_le` with
   `key_sim_attempt_fail_prob_le` bounds one attempt of the simulator by `5781/10^4 < 1`, which
   is what `recovery16_sim_view_exists` uses at the other sizes.
2. `<key>_instance_exhaustion_prob_le` and its place in `exists_<key>_profile_instance`. This
   one is said (`KeyProfilesSwitchDegree.lean:38`, `KeyProfilesRom.lean:2107-2109`,
   `KeyOpeningInstance.lean:68-70`).
3. The forms of `KeyProfilesOrder.lean`. Said, and not needed at a key with one product.

Not a vacuity: the hypotheses of `keySwitchKey_profile_exhaustion_prob_le` are those of
`keySwitchKey_profile_rom_finite_security` without `hpost` and `hQ₃` (I diffed the two
signatures, `KeyProfilesRom.lean:1505-1535` against `KeyProfilesSwitchDegree.lean:285-317`), and
`keySwitchKey_instance_rom_finite_security` shows that those hold together.

Smallest fix: add "no `_profile_sim_view_exists` at this key" to "What is not covered", and
"the statement of completeness" in place of "what the four other production keys have". Better:
add the theorem; it has no new mathematics.

### S4. should fix, class (b): "unconditional" without "on the positions" in the status prose

The Lean docstrings say "unconditional on the positions" or "no hypothesis on the positions"
everywhere I looked, and "unconditional" alone only of the number `289/500`
(`KeyOpeningSwitchDegree.lean:17`, `KeyOpeningSwitch.lean:49`), which has no hypothesis. The
status prose drops the qualifier:

- The working plan, lines 911-912: "**The key switch now has unconditional completeness of the retry policy,
  with a weak constant**".
- The progress log (lines 3932-3934), `generic-geometry.md:590-592` ("the key switch has an unconditional
  completeness statement"), `TrustBoundary.lean:4248` ("the unconditional completeness
  statement at the key switch").

`keySwitchKey_profile_exhaustion_prob_le` assumes the facts on the compiled circuit (`hshape`,
`hread`, `hcirc`, `hrel`, the limbs), proved for no circuit of Hinoki, a trace-dual basis, the
header and the encodings, and it is about the modelled prover with caps. The working plan (lines 871-872)
says of the other sizes "no positional hypothesis". Fix: the same words here.

### Notes

- **N1, (b).** The number of differences from the paper proof is given as three
  (`TrustBoundary.lean:4764`), four (`keyswitch-completeness.md:392`), five
  (`generic-geometry.md:783`) and seven (`generic.draft:419-430`). The lists are
  compatible; the counts are not.
- **N2, (b).** `CoinFreeDegree.lean:28-31`: "A bound that ignores the basis cannot be small …
  and this one is not: it is below `1`". The generic bound is below 1 only at some geometries;
  the sentence is about the key switch.
- **N3, (a) none, edge cases.** At `lanes₁ = 0` the right-hand side is `E · 1` (`2 ^ (0 - 1) =
  1` in `ℕ`), where the event is empty (`CoinFree` at `L = 0` is `True`): sound and not sharp.
  There the docstring's room condition "`queries₀ ≤ d · 2 ^ (lanes₁ - 1)`"
  (`CoinFreeDegree.lean:412`) is `q₀ ≤ d` and the hypothesis `hroom` is `2 q₀ ≤ d`. At
  `lanes₁ = 1` the second term is `0`, as it should be. At `queries₀ = 1`, `P₂ = 0`.
  `queries₀ * (queries₀ - 1) / 2` is an exact division. `N + 1 - q ≥ 1` by `q ≤ N`.
- **N4, (c) none.** `hq₀ : 0 < G.queries₀` is used (for `Nonempty (Fin N₀)` and `0 < d`) and is
  not needed mathematically; `h1n` follows from `hL` when `lanes₁ ≥ 1`. The docstring of
  `coinFreeBad_degree_prob_le` lists the conditions without `hq₀` and `hdm`.
- **N5, (b).** `KeyOpeningSwitchDegree.lean:43-45`: "they are not restated for the fixed
  profile of the key switch authorization". They are, in `KeyProfilesSwitchDegree.lean`.
- **N6.** `KeyProfilesSwitchDegree.lean:54-57` declares `G`, `S`, `R₀`, `fq2`, `k`, `h₁`, `h₂`,
  `K₀`, `K₁`, `hq₀`, `hq₁`, `Why`; lines `59-60` declare `R₀`, `fq2`, `Why` again at the key
  switch. The first line is dead (nothing in the section mentions `G`).
- **N7, (b).** `keyswitch-completeness.md` §9.1 and §9.3 say "for every basis" (`:421`, `:450`);
  the Lean needs `β 0, …, β (n − 1)` independent over `ZMod 2`. The dated line and every Lean
  docstring say so.
- **N8, (b).** True in the scope of the file, with no pointer: `KeyOpeningComplete.lean:63`
  ("The key switch has no bound here"), `KeyOpeningRomPallas.lean:54` ("None at the key
  switch.").
- **N9, (b).** `generic-geometry.md` §9.5, table: the row of
  `keySwitch_pallas_rom_exhaustion_degree_prob_le` gives "facts on the compiled circuit" as its
  only condition; it also has `hT`, `hcb`, `hnc`, `hcbits`, `hsp`, `hsf` and the base field
  (the profile is a parameter there).

## Checked and sound (d)

**A. The generic theorem.**

- The event. `coinFreeBad β S N₀ N₁ = {s | ¬ CoinFree (lowFinal S) (rows₁ β G (posOf β s.2))
  (fixedSingles β G (posOf β s.1))}` (`GoodProbLevelRecovery.lean:34-37`);
  `coinFreeBadPruned_subset` (`PruneComplete.lean:518-520`) is by `coinFree_mono` on
  `prune_subset`. `keySwitch_attempt_fail_degree_prob_le` passes
  `Struct := coinFreeBadPruned Novel.beta128 keySwitchS (2 ^ 13) (2 ^ 13)` with `subset_rfl`, so
  it is the set of the chain, and `patternLaw (2 ^ 13) (2 ^ 13)` is the law of `hstruct`
  (`KeyOpeningSwitchRom.lean:133-137`).
- `patternLaw = prodLaw (posLaw N₀ q₀) (posLaw N₁ q₁)`, uniform sets. `prodLaw_prob_le_mix` is
  applied with the first factor the positions of level 0 and `A` the sets holding two positions
  with one value of `Shat β 1`.
- `hβ`, `hN₀`, `hN₁`: `bitsPoint` is injective below `2 ^ n` and `X_i` has degree `i`. `hdn`:
  interpolation in the basis twisted `k + 1` times needs `d · 2 ^ L ≤ 2 ^ (n − k − 1)`. `hdq`,
  `hdm`: `d + q₁` coordinates exist and have polynomials of their degree. `hroom`: the base
  case needs at most `d · 2 ^ (lanes₁ − 1)` singles; the later rounds follow by
  `ncard_carryFixed_le_half`. `hN`: `lowSub (d + q₁) ≤ lowFinal S`; at the family of placements
  it is `d + q₁ ≤ laneEnd`; at the key switch it has no content (S1). The module `ZMod 2` on a
  field of characteristic 2 is unique, so `[Module (ZMod 2) B]` as a variable hides nothing.
- The hypotheses hold together at the four geometries (`d` from `⌈q₀/4⌉` to `laneEnd − q₁`).
- The right-hand side is `E · 2 ^ (lanes₁ − 1) + P₂ · E · (2 ^ (lanes₁ − 1) − 1)` as rationals;
  edge cases in N3.

**B. The skeleton.**

- `stage_zero`: for every `x`, stage 0 with `Φ = tabEv γ L m τ`, `τ` in a set `T` of at most
  `d · 2 ^ L` points, is independent on `cube (lowSub m (d + q)) L`. No row enters.
- `stage_step`: `Bad` is chosen after `x`, `s`, `Φ`, `R` and before `y`;
  `|Bad| + 2 ^ L |R| ≤ 2 ^ L (d + s)`; the conclusion is stage `s + 1` at `update x s y`. A `y`
  equal to an earlier point outside `R` is a root, so it is in `Bad`.
- `stageFam` at stage `q` is the lanes of the rows `evalFun β m (x k)` and `Φ`; the last step of
  `posLaw_not_round_le` (`:256-276`) maps `fixedUppers (fun a => typeVal β 0 m (posOf β s a)) S`
  into its range (`typeVal_zero`, `evalPt_shiftPoint_eq_tabEv`) and widens the domain from
  `lowSub` to `N`. So the last stage is the family of `CoinFree`, on a smaller space, which is
  the right direction.
- `Good` in `posLaw_not_round_le` is "some `x` lists the points of `Q` in its first `|Q|` slots
  and stage `|Q|` is independent". It is not the round's independence for `Q`, and need not be:
  it holds for `∅`, is kept outside `Bad`, and at `|Q| = q` implies the round.
- `card_not_good_le`: `#bad_s · (N + 1 − q) ≤ (Σ_{t<s} D t) · C(N, s)` for `s ≤ q`;
  `posLaw_not_good_le` divides by `C(P, q)`. The event is `{s | ¬ Good s.1}` under the uniform
  law on sets. No sequence appears.
- `posLaw_not_coinFree_le`: `q d 2^L + q d (2^L − 1) = q d (2^(L+1) − 1)`; `7 q d` at
  `lanes₁ = 3`. `posLaw_not_coinFree_le_of_no_pair`: `carryFixed S = ∅` when no two singles have
  one value of `Shat β 1` (`:357-374`: equal upper functionals on the table with one entry at
  lane 1 give equal `Shat β 1`; `p'.1 0 ≠ p.1 0` gives `a ≠ a'`), and then the later rounds are
  `coinFree_empty`. This is "round 1 has singles only if `Y` holds a complete pair".
- The mix: `ε₀ = 4E`, `ε₀ + ε₁ = 7E`, so `4E + P₂ · 3E`: `4 + 3 P₂` at the key switch, with
  `P₂ ≤ 1653/8135` from the same double count (`D t = t`; three points with one value of a
  polynomial of degree 2 are excluded). The pruning is not used.

**C. The key switch.**

- `arith.py`: `4092/8160 + (1653/8135)(3069/8160) = 12787159/22127200 = 0.577893 ≤ 289/500`;
  `289/500 + 2/10^30 ≤ 5781/10^4`; `(5781/10^4)^162 + 2^-152 ≤ 2^-128` (first term
  `0.94694 / 2^128`), false at 161; the measured `1.9/10^6` needs 7; `68/10^6` needs 10.
  `2/10^30` is `keySwitchAttemptRest ≤ 1/10^30` plus the searches `≤ 1/10^30`.
- `wide.py`: `Σ_{k=1..5} wideBound 3 (58/2^13) (33/2^13) k = 6.694 · 10^-5 ≤ 67/10^6`; block 5
  is `6.5 · 10^-5` of it. `67/10^6 + 2/10^30 ≤ 68/10^6`.
- `keySwitch_rom_exhaustion_degree_prob_le` is `keySwitch_rom_exhaustion_prob_le_of` without
  `hatt`, with `q`, `hK`, `hlo`, `hhi`. It and the Pallas form have, numeral for numeral, the
  shape of `recovery16_rom_exhaustion_tier2_prob_le` and
  `recovery16_pallas_rom_exhaustion_tier2_prob_le`. The profile form has the hypotheses of
  `joinSplit2_profile_exhaustion_prob_le` with the numbers of this key.
- The game is `keySwitchKeyProfileRealGame`, the game of
  `keySwitchKey_profile_rom_finite_security`, with `post := fun o _ => pure o.isSome`. `o` is
  the proof of the first attempt that passed or `none`, so `{some false}` is "the game ran and
  the observer got no proof". The attempt is that of `key_attempt_fail_prob_le`: pin solve,
  `HeaderBad`, the pruned check, the zero-coin rule (`104 / 2^128`), the two loops at the cap
  128, the stops; the retry is capped at `c ≤ 2^10`.
- `hindep : CoinFreeIndepPruned Novel.beta128 keySwitchS (2 ^ 13) (2 ^ 13) 5` is a hypothesis of
  `keySwitch_attempt_fail_indep_prob_le`, `keySwitch_rom_exhaustion_indep_prob_le` and
  `keySwitch_pallas_rom_exhaustion_indep_prob_le`, and of nothing else. All three docstrings
  begin with CONDITIONAL; the module docstrings and the pin comment say it. The law of the note
  (§0 item 2) is inside `extraWide 5`: I checked the three cases of `wide` against it, and that
  no block `k ≥ 6` can meet the law at these query counts.
- The S94 block has 52 pins and the five files have 52 declarations (8 + 17 + 12 + 11 + 4).

**D. Prose that is right.** "For every basis" is qualified by independence over `ZMod 2` in
every Lean docstring and in §9.5. The measured rate is called measured and "in no theorem" each
time it stands next to the proved one; `119 / 62.5 · 10^6 = 1.90 · 10^-6`. The §9.5 statement
of the theorem is the Lean's.

## Not checked (e)

- Tactic bodies. The kernel checked them; I read them where a definition decides the meaning
  (B) and recomputed the numeric lemmas outside Lean.
- The instance of S1 at `d = 15` was not built.
- Whether `CoinFreeIndepPruned` holds at the key switch. The evidence is the measurement.
- The mass of the outcome `none` of the game (an oracle computation that fails). The endpoints
  bound `{some false}` only, as those of the four other keys do; this is the construction that
  reviews 3 to 8 read.
- The chain below `keySwitch_attempt_fail_struct_prob_le` and
  `keySwitch_rom_exhaustion_prob_le_of` (Phase C, review 8), and that the trees of `2^13` and
  `2^13` positions, the caps and the check are those of the Rust.
- §1 to §8 of `keyswitch-completeness.md`: no measurement was rerun.
- The scratch generators (`degree/gen/`).
