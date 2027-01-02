# Dropping the leaf salts of level 0: what the Lean has

> Historical snapshot. See the [notes guide](README.md) for the current branch,
> layout and relationship to the Rust recorder.

This note goes with the proposal to drop the Merkle leaf salts (`ideas.md`, §A). It lists the
Lean statements for the algebraic part at level 0 (Lemma A of the proposal), the corrections that
reading the paper proof against the Lean gave, the view of the designed prover and the average
over its field coins, the statements at the endpoints' reading, and what is not shown.

**Scope.** §1–§6 are linear algebra about the designed prover; no statement there is about a
hash. §7 has the real game with an unsalted first tree (`fsPlainRealGame`) and its random-oracle
steps. §8 has the BLAKE2s format without salts at level 0, the two inputs of the game at each key,
and the per-key endpoints: **the per-key zero-knowledge endpoints are on the game whose first tree
has no salts, as at zakura-core `18b3a519`**, with the numbers of the salted model (`1/2^149`,
`1/2^152` at the key switch). §9 lists what is still assumed or idealized.

**Placements of `LayoutS.lean` only.** The weights must vanish on the cube words (`hℓ'`). That
holds for `DataLayout.extend` of every placement of the family of `LayoutS.lean`
(`DataLayout.extend_apply_of_mem_cubeWords`): the placement S, and the placement S′, which is the
same family on the occupied prefix of the zero-suffix layout (`s-trailing-zero.md`). The seeded
witness masking of the Rust, which the production keys select (at `8fd5d966`, and on the zero-suffix
layout at `9e958c4c`), puts weight on the pad words; `hℓ'` fails there and nothing here applies to
it.

Files: `PadFibre.lean`, `LeafRank.lean`, `LeafRankNovel.lean`, `LeafRankMembers.lean` (§1–§3),
`LeafView.lean`, `CoinHits.lean`, `LeafViewRust.lean` (§5), `LeafViewEndpoints.lean` (§6). Pins:
`TrustBoundary.lean`, blocks "Hinoki ZK: a closed column of level 0", "Hinoki ZK: the view of the
prover in rounds and a closed column of level 0" and "Hinoki ZK: a closed column of level 0 at
the endpoints' reading".

## 1. The fibre lemma (`PadFibre.lean`, namespace `Fibre`)

No protocol content. `F` a finite field, `p` uniform in a finite `F`-space.

* `guess_prob_le_of_coset_fibres`: a view `W` (any function) whose fibres are cosets,
  `W q = W p ↔ q − p ∈ K (W p)`; an event `E` of the view; `L` linear with rank at least `t` on
  `K (W p)` whenever `E (W p)`. Then for every guess `g`,
  `Pr[E (W p) ∧ L p = g (W p)] ≤ |F|^-t · Pr[E (W p)]`.
* `linear_guess_prob_le`, `linear_fibre_prob_le`: the view is linear, `t ≤ rank of L on ker V`:
  `Pr[L p = g (V p)] ≤ |F|^-t` and `Pr[L p = y ∧ V p = v] ≤ |F|^-t · Pr[V p = v]`.
* `affine_guess_prob_le`, `affine_fibre_prob_le`, `affine_value_prob_le`: the same for a word
  `w₀ + P p` with the data `w₀` fixed and the pads `p` uniform. This is the form of the
  application.
* `staged_guess_prob_le`: the view is `J` of the word and then `Lt h` of the word, where `h` is
  the value of `J` (`stagedView`). Relative to an event `E` of the view.
* `value_prob_le`: no view; `finrank_map_ker_mono`: a view that shows less leaves no smaller
  rank.

`Uniform.lean` has push-forwards of the uniform law under linear maps; the count on cosets by
rank is here.

## 2. The rank of a closed column of level 0

`leafColumn ρ` is the column with value functional `ρ`, `columnAt β x` the column at the field
element `x` in the novel basis (the opened columns of `Disclosures.openColumns₀` are
`columnAt β (raw.pos₀ a)`, `columnAt_pos₀`). `view κ ℓ' = (J κ).prod (Lmap κ ℓ')` is the map of
`Prune.coversSPruned`.

* `LeafRank.leaf_rank` (abstract points). For every `κ : Coins B G`, every `ℓ'` that vanishes on
  `cubeWords S`, a message `b ∈ cubeMid S` with `ρ b = 1` and `b = 0` at every opened position
  of level 0, and every linear `A` with `ker (view κ ℓ') ⊓ ker (fold₀ κ) ≤ ker A`:

  `2^(lanes₀−1) ≤ #{pins i : pinMid i does not vanish on b} + #{DEEP points m of round 0 :
  mid₀ 0 m does not vanish on b} + rank of (leafColumn ρ ∘ P S) on ker (A ∘ P S)`.

* `LeafRank.leaf_rank_novel_capstone` (Lemma A). Coins `novelCoins β raw`. Hypotheses:
  `β 0..β (n−1)` independent over `ZMod 2`; cube blocks first
  (`∀ s, cubeBlocks ≤ blk (inr s)`); `queries₀ + pins + deep₀ 0 + 1 ≤ 2^lanes₁ · cubeBlocks ≤
  2^n`; `ℓ'` vanishes on the cube; `x` is not an opened position (`∀ a, raw.pos₀ a ≠ x`).
  Conclusion, for every `A` as above:

  `2^(lanes₀−1) ≤ coinHits raw 0 x + rank of (columnAt β x ∘ P S) on ker (A ∘ P S)`,

  `coinHits raw 0 x = #{i : pinPoint i ^ 2^lanes₀ = x} + #{m : deepPoint₀ 0 m ^ 2^(lanes₀−1) =
  x}`.

* Probability (fixed data `w₀`, uniform pads):
  * `leaf_fibre_prob_le`: `Pr[columnAt x = y ∧ view = v] ≤ |B|^-(2^(lanes₀−1) − coinHits) ·
    Pr[view = v]`.
  * `leaf_guess_prob_le`: `Pr[columnAt x = g (view)] ≤ |B|^-(2^(lanes₀−1) − coinHits)`.
  * `leaf_staged_guess_prob_le`: the view of the compact game, `stagedView J₀ (fun h => LmapC
    (novelCoins β (raw h)) (ℓ' h))`: the pins, then the rows for coins and weights that the pins
    choose (`hJ : ∀ h, J (novelCoins β (raw h)) = J₀`). For an event `E` of the view on which
    `x` is closed and `coinHits (raw h) 0 x ≤ j`:
    `Pr[E ∧ columnAt x = g (view)] ≤ |B|^-(2^(lanes₀−1) − j) · Pr[E]`.
  * `leaf_value_prob_le`: nothing conditioned on, `Pr[columnAt x = y] ≤ |B|^-(2^lanes₀)`; needs
    only one cube coefficient and the cube blocks first; no hypothesis on `β`.
  * `leaf_pair_prob_le`: `x ≠ x'`, `Pr[columnAt x = columnAt x'] ≤ |B|^-(2^lanes₀)`; `β` independent,
    two cube coefficients.
  * `coin_hit_prob_le`: `Pr_z[z ^ 2^k = x] ≤ 1/|B|` for a uniform `z` (characteristic two).

* The openings (`LeafRankMembers.lean`). `LeafRoom G S`: `lanes₀ = 4`, cube first, the room, two
  cube coefficients, `2^lanes₁ · cubeBlocks ≤ 2^128`. It holds at six openings:

  | Opening | Placement | Room |
  | --- | --- | --- |
  | `2 ^ 15` words | `recoveryS` (S) | 46 of 64 |
  | IronwoodJoinSplit with two inputs | `joinSplit2S` (S′) | 41 of 64 |
  | OrchardRecovery | `orchardRecoveryS` (S′) | 42 of 64 |
  | SaplingRecovery | `saplingRecoveryS` (S′) | 45 of 64 |
  | IronwoodJoinSplit with five inputs | `joinSplit5S` (S′) | 42 of 64 |
  | key switch | `keySwitchS` (S on the full message) | 66 of 80 |

  The production key switch keeps the seeded witness masking; `keySwitchS` is the placement S on its
  full message (`KeyOpeningFull.lean`), and the statements at the key switch are about it. Over
  `F128` with `beta128`: `LeafRoom.leaf_rank_capstone` (`8 ≤ coinHits + rank`),
  `LeafRoom.leaf_guess_prob_le` (`|F128|^-(8 − j)`), `LeafRoom.leaf_value_prob_le`,
  `LeafRoom.leaf_pair_prob_le` (`|F128|^-16`); and at each opening `<opening>_leafRoom`,
  `<opening>_leaf_rank_capstone`, `<opening>_leaf_guess_prob_le`, for the prefixes
  `recovery15`, `joinSplit2`, `orchardRecovery`, `saplingRecovery`, `joinSplit5`, `keySwitch`.

## 3. Corrections to the paper proof

The paper proof of Lemma A holds. Reading it against the Lean gave these.

1. **The bound is `8 − u(x)`, not 8, for all coins.** A statement "`t_0 ≥ 8` for every unopened
   leaf, for all coins" is false when a field coin falls on `x` (`u(x)` can reach
   `pins + d_1 = 8`, and the bound is then 0). The Lean has `coinHits`.
2. **The view is not one linear map.** The rows after the pins have weights `ℓ' = D.extend
   (ℓ pub)` that the prefix computes from the pins (`CompactS.layout`: `L pub := LmapC …`); the
   coins `F.coins hd oc` do not depend on the pins. So "`Pr[row = y | view] ≤ |F|^-t`: the
   fibre of a linear map" is the fibre of a map that is linear once the pins are fixed. The
   fibres are still cosets; the fibre lemma is proved in that form. Lemma A holds for every `ℓ'`
   that vanishes on the cube, so nothing is lost. One stage is the order of the coins-first game
   and of the programmed random-oracle game, in which the coins do not depend on the pads. In the
   Rust most coins are hashes of values disclosed after the pins (the fold challenge after the
   round's DEEP values, `pcs/beep/mod.rs:861`; the positions of level 0 after the switch values,
   `:938`, at `8fd5d966`); a statement for those coins as hashes would need a view in many
   stages (§5). The claim value `ℓ' w` is not in the view; for `ℓ' = D.extend ℓ` the pads do not
   reach it (`ℓ' ∘ P S = 0`), so it is data.
3. **The exceptional points are conditions on `σ`, as the proof says, not on `τ`.** At a pin
   with `x_1 + z + z x_1 = 0` the pin row vanishes on all of `T`, while `c_(1,0)` and `c_(1,2)`
   need not; the one functional `Σ_a z^(2a) σ_a` covers all three. The Lean imposes it on `σ`
   (`exists_first_fold_kernel`).
4. **Rows of the disclosure map.** `mem_laterRows` splits `laterRows` in six, and the Lean proof
   goes through all six; none is missing from the paper's list. Beyond the paper: (a) the game
   shows `LmapC`, a sub-list (`LmapC_eq_zero_of_Lmap`), so the bound transfers; (b) the bound
   holds modulo the **whole** message of level 1 (`ker (fold₀ κ)` in `hA`), so it does not
   depend on what the tree of level 1 hides, with or without salts; (c) the public check and the
   retry decision are functions of the view and the public coins, so they are events `E` of the
   view; (d) the Pallas side sees the word through the data and the pins only (the type of
   `PrefixGame.real`), and its pad words are data.
5. **The fold.** `Fold.foldPair x v = (1 + x) • v 0 + x • v 1` is the paper's fold. `T` is
   `range (spread x)` and `fold1 x ∘ spread x = 0` for every `x` in characteristic two
   (`fold1_spread`), `x = 0` and `x = 1` included; `spread x` is injective for every `x`.
6. **Lemma N** is `Novel.exists_interpolant`: `β 0..β (n−1)` independent over `ZMod 2`,
   `m ≤ 2^n`, at most `m` points, characteristic two. The indexing "coefficient `i < m_0`" also
   needs the cube blocks to be the first blocks of the final index (`cube_first`), which the
   family has.
7. **The bad event for two leaves** should read "two leaves of one tree with the same column, at
   least one of them unopened"; `OpenTrace.Bad` has it for all pairs.
8. **With nothing conditioned on the rank is 16**; the Lean needs no hypothesis on the basis for
   it (`X_0 = 1`). For a discarded attempt the event to bound is joint with its failure,
   `Pr[row = y ∧ failed] ≤ Pr[row = y]`, so the unconditional bound is the right one. It also
   covers the columns that a discarded attempt **opened** before it failed, whose leaf entries stay
   in the cache and are no longer protected by a salt.
9. **The closed form.** With `u(x)`, `Σ_x |F|^-(8 − u(x))` is not `N_0 |F|^-8` pointwise. For
   independent uniform field coins its expectation is at most `2^(pins + d_1) N_0 |F|^-8`. The
   crude alternative, an added `(pins + d_1) N_0 / |F| ≈ 2^-106`, would be the largest term of
   the whole bound (the endpoints are at `2^-149`), so the form relative to an event `E` is the
   one to use. The sum over positions and the expectation over coins are in §5, and §6 states
   them at the endpoints' reading.

## 4. What §1–§3 do not show

* Any statement for columns of level 1.
* The step in the random-oracle model, the game without salts, and any bound that contains a
  number of queries.
* That the coins of a game are `novelCoins β (raw …)` for some `raw` and that its weights are
  `D.extend`: the frames of the endpoints are parameters there. `hℓ'` holds for every
  `D.extend ℓ`. §5 discharges the coins for the decoder of the Rust (`rustFrame_coins` in
  `rust_leaf_expect_prob_le`), and §6 states it at the endpoints' arguments.
* The measured values (16, and 15 on a few leaves) are not proved; 8 is a lower bound.

## 5. The view of the designed prover, and the average over the coins

Files `LeafView.lean`, `CoinHits.lean`, `LeafViewRust.lean` (namespace `LeafView`). No existing
statement, definition or endpoint is changed.

* **The identification.** `realRunChecked_congr`: in the compact game of `CompactS.layout`,
  with fixed header coins, prover's tape and verifier's coins, two pad vectors with the same
  `compactStaged` view give the same view, for any disclosure. `compactStaged` is
  `stagedView (F.J hd) (fun h => LmapC (F.coins hd oc) (resultWeights D Γ.query (Γ.real x w hd h
  s v))) (P S) (D.E (Γ.data x w s))`; `resultWeights` is `D.extend (query pub)` after a completed
  prefix and `0` after an abort, and vanishes on the cube. `roundsProver_msg_congr`,
  `roundsProver_last_congr`, `roundsProver_view_congr`, `roundsProver_view_staged_capstone`: the
  same for every message and the final response of `CompactS.roundsProver`, the prover in rounds
  of `Recovery.romLayout`, for a frame read in rounds and all challenges fixed: its view is a
  function of the staged view. The endpoints' hashed prover `workProver₃` squeezes this prover
  and also publishes the columns of the two trees (read from `wideRows₁` and `sqRows₂`, not from the
  messages), the roots, the salts of level 1 and the nonces; the opened columns equal values of the
  view only on a passing run (`wideLayout_open_rows`, `placementS_rows`). The messages of a
  failed attempt are included: each is a slice of the later rows at the full coins
  (`stage_congr`).
* **Columns.** `column₀_eq_map_columnAt`: column `j` of the first tree (`rows₁`) lists
  `columnAt β (pt j)` of the word over the lanes, when symbol `j` of the code is the evaluation at
  `pt j`. `rustCode_ev₀`: `rustCode` is such a code, with `pt = bitsPoint β`.
* **One leaf, for the prover in rounds.** `roundsProver_leaf_guess_prob_le`: fixed statement,
  witness, prover's tape and challenges `f`; uniform pads; coins `novelCoins β raw` at `f`
  (`hκ`); `pt j` not opened; `coinHits raw k₀ (pt j) ≤ t`. For every event `E` of the view and
  every guess `g` of the column from the view,
  `Pr[E ∧ rows₁ j = g] ≤ |B|^-(2^(lanes₀-1) - t) · Pr[E]`. `hJ`, `hℓ'` and the shape
  `novelCoins β (raw h)` of §2 are discharged (`raw` constant in `h`).
* **The average over the coins (item 9 of §3).** `expect_hits_le`: for `u` independent uniform
  coins, `E[|B|^-(T - #hits)] ≤ 2^u |B|^-T` (each coin gives a factor at most `2`).
  `coinHits_eq_hits`, `expect_coinHits_le`, `sum_expect_coinHits_le`: the same for `coinHits`
  under any law of challenges for which the hit coins (binding points, then the DEEP points of
  round `k₀`) are uniform (`hunif`), and summed over `N₀` positions.
  `roundsProver_leaf_expect_prob_le`: uniform pads and challenges, any injective encoding `enc`:
  `Σ_j E_f Pr_p[E ∧ row j closed ∧ str j = enc (row j)] ≤ m₁ 2^(pins + deep₀ k₀)
  |B|^-(2^(lanes₀-1))`. `rust_leaf_expect_prob_le`: the same for the decoder and the code of the
  Rust and `ByteCodec.encodeList` (the 256-byte leaves), with the frame, the coins and the code
  discharged (`groupFrame_inRounds`, `rustFrame_coins`, `rustCode_ev₀`, `encodeList_injective`).
  At the Recovery openings (`2^(pins + deep₀ 0) = 2^8`, `T = 8`) the sum is
  `m₁ · 2^8 · 2^-1024`.

**When each coin is drawn.** The challenges are arguments of the run (`Rounds.Prover`,
`PlacementSRounds.lean`). The coins of the opening are `F.coins hd oc`, with `hd` from the header
challenges and `oc` the challenges of the opening (`CompactS.lean`, `PlacementSRounds.lean`). The
prefix reads the pads only through the pins (`Interactive.lean`, `Ideal.lean`). In the
random-oracle game an attempt draws its state and three uniform tapes independently after the
programming step (`FiatShamirOpen.lean`), and the leaf step of the design is evaluated there. So
one stage is the staging of the model. This reverses the order of the existing chain:
`fsOpenRealGame_views_error_bound` does the leaf step (`honestLoop₃_twoPhase_error_bound`)
before `programQueries_error_bound`. The route for the step without salts is to define the bad
event in the delayed game and to apply the programming step again, to the delayed loop with the
observer extended to return its leaf queries, at a second `c · εB`. That route is design text,
not Lean. In the Rust the coins are hashes of the transcript; that dependence is what the
programming step removes. The stop rules of the endpoint read the transcript of the prover in
rounds (`PositionsLoop.lean`), which is a function of the staged view.

**What is hypothesis.** `hunif`, in the generic statements: the binding points `R.z hd` are
given by a parameter (`HeaderReading`), the first-round DEEP points are read from the blocks of
group 0. At the endpoints' reading `R₀.withPoints` it is proved (§6, `withPoints_hunif`); it is
false only for readings with constant binding points (the miniatures), where the statements are
vacuous. `hβ`, `hS`, `hroom`, `hn` (they hold at the six openings, `LeafRoom`). Uniform pads:
the Rust expands them from a 32-byte seed by an XOF, so the step without salts needs a term for
the seed.

**Not shown in this section.** The squeeze, loop and hash layers above the prover in rounds
(`SqueezeRounds.lean`, `RecoveryRomFull.lean`); a view in many stages for coins hashed from the
transcript; the honest and delayed attempts, the loop and the forgetting step of the design. The
game without salts and its endpoints are §7 and §8.

## 6. The endpoints' reading

File `LeafViewEndpoints.lean` (namespace `LeafView`). No existing statement is changed.

* **`hunif` holds at `R₀.withPoints`** (`withPoints_hunif`), for every statement and every
  number of challenges of the step list, when `1 + pins + deep₀ 0 ≤ k`. Binding point `i` is
  `f128OfBlock` of block 0 of header challenge `R₀.nh + i`; DEEP point `m` of round 0 is
  `f128OfBlock` of block `1 + pins + m` of the first challenge of the opening. The map from the
  challenges to these `pins + deep₀ 0` blocks is a restriction to distinct coordinates, so it
  sends uniform to uniform (`map_uniform_comp_injective`), and `map_f128OfBlock` does the rest.
  `hitSlots_le_64`: `1 + pins + deep₀ 0` is 9 at `2 ^ 15` words and at the four Recovery keys,
  and 8 at the key switch.
* **Column `j` not opened, by index.** `rustRawAt_pos₀_ne_iff`: for `h₁ ≤ n` and
  `β 0 … β (n-1)` independent, "`bitsPoint β j` is not an opened point" is "the loop does not
  open `j`" (`bitsPoint_fin_injective`, from `bitsPoint_inj`). At `beta128`, `h₁ ≤ 128`.
* **Any law of the challenges.** `roundsProver_leaf_law_prob_le`:
  `roundsProver_leaf_expect_prob_le` for any law `ν` under which the hit coins are uniform.
* **The endpoints' arguments.** `rust_withPoints_view_staged_capstone`: the view of
  `(romLayout (rustDecoder R₀.withPoints …) D M piv Sat).prover` (which `wideLayout` is at the
  table model, and which `workProver₃` squeezes) is a function of the staged view.
  `rust_withPoints_leaf_expect_prob_le`: `rust_leaf_expect_prob_le` at `game M (replay P …)`,
  `Decoder.rounds`, the decoder's frame, `rustCode`, `Decoder.good`, `blindSq`, `beta128`,
  under `LeafRoom` and `h₁ ≤ 128`, with no `hunif`: `Σ_j E_f Pr_p[E ∧ row j not opened ∧ str j =
  encodeList (row j)] ≤ 2^h₁ · 2^(pins + deep₀ 0) · |F128|^-(2^(lanes₀-1))`. Its geometry and
  placement are parameters; `LeafRoom` holds at the six openings of §2, so it applies at the four
  Recovery keys with S′.

**Not shown in this section.** The hashed prover's extra outputs (tree columns, roots, salts,
nonces) are outside the view; the transfer from uniform challenges to the law of the real game
(default shadows, tapes cut at the stops), which belongs to the random-oracle step. Both are in §8
(`PlainColumnWork.lean`, `PlainColumnCoins.lean`, `PlainColumnKey.lean`).

## 7. The game without salts at level 0: what is done

The model of the leaves follows zakura-core from `e10e6383` (and at `18b3a519`): the tree of
level 0 hashes each column without a salt (`hash_leaf(row, None)`, `LEAF_PERSONAL` = `HinokiL1`, 256
bytes for 16 elements) and the tree of level 1 keeps its salts (`hash_leaf(row, Some(salt))`,
`SALTED_LEAF_PERSONAL` = `HinokiA1`, salt then column; `pcs/commitment.rs:957-971` at `18b3a519`).

* **One leaf oracle, two kinds** (`Blake2s.lean`). `merkleLeaf` takes a `LeafKind` (`plain`,
  `salted`) and the bytes; `blake2sCall` maps the kind to its personalization
  (`LeafKind.personal_injective`, `blake2sCall_injective`). This is one random function on the
  disjoint union of the two domains, which is two independent random functions. It keeps the
  leaf layer, written for one leaf oracle, usable for both trees. `saltedLeafBytes` is the salted
  kind; `plainLeafBytes` (`Trees.lean`) is the plain kind, injective, and never a salted input.
* **The route.** A plain leaf cannot be delayed: its input is the column. So the plain columns of
  the first tree are hashed by the first stage of the attempt, as ordinary leaf queries, and only
  the salted columns of the second tree go through `LeavesOpen.lean`, with an empty first batch
  (`m₁ = 0` there). The first opening reveals no salt, so it opens the empty set in that machinery;
  the last opening opens the positions of the second tree.
* **`LeavesPlain.lean`.** `honestLoop₃_twoPhase_error_bound_of_asks`: the loop theorem without
  the condition that the stages avoid the leaf oracle, with the extra term
  `c * c * m * (qa ℓ + qb ℓ + qc ℓ) / |Salt|`. `plainLeaves_fail_prob_le`: the plain columns of a
  state drawn from `μ` fail to be fresh and distinct with probability at most
  `m * k * δv + C(m, 2) * δp` (`k` leaf entries in the cache): a plain column whose leaf input is
  already a key of the cache, or two plain columns with one input. This is the bad event of level 0
  without the guess of a closed column, which `PlainColumnGuess` bounds; `δv`, `δp` are
  `|F128| ^ -16` by `leaf_value_prob_le`, `leaf_pair_prob_le` (`LeafRankMembers.lean`) for uniform
  pads.
* **`FiatShamirPlain.lean`.** `fsPlainRealGame` is the real game with retries for an
  `FSFormat₃` and a plain encoding `leaf₀` of the first tree (`plainChoose₁/₂/₃`,
  `plainOutput`: no salt at a position of the first tree). `fsPlainRealGame_hybrid_error_bound`:
  it is within `(c m₂ (q₁ℓ + q₃ℓ) + C(c m₂, 2) + C(c, 2) m₂² + c² m₂ (m₁ + qT₁ℓ + qT₂ℓ)) / |Salt|
  + c εB` of the loop of `fsPlainHybrid`: salted leaves delayed, transcript and plain leaf
  queries programmed. `PlainPassFail` (failure on average over the state) and the footprint of
  an attempt are hypotheses. `expect_retryLoop_fail_le` is the loop's failure for a bound that
  holds only on average over the states.

* **`FiatShamirPlainRun.lean`.** `run_fsPlainHybrid`: on every cache `fsPlainHybrid` draws the
  digests `d₁` of the first tree, programs every plain column at its digest (`plainEntries`, column
  `0` first) and runs `fsOpenHybrid` of `plainProver P d₁` in `plainFormat F d₁`.
  `run_fsPlainHybrid_attempt` and `plainGame_attempts_eq`: the loop of `fsPlainHybrid` over
  states is the loop of `plainAttempt` over draws `x = (ω, tapes, d₁)` (`plainDraw`).
  `fsPlainHybrid_footprint` discharges the footprint (`plainFootprint` = `fsFootprint₃` with
  `m₁ = 0`, plus `m₁` leaf entries). `plainPassFail_of_split`: `PlainPassFail` from the freshness
  of the plain columns (`plainLeaves_fail_prob_le`) and `PlainTreeFail` (the rest of the attempt
  once the plain columns are installed, on average over the draw).
* **`FiatShamirPlainForget.lean`.** The simulator draws `d₁` itself and programs only the plain
  columns that the view opens, read from the view (`plainOpenedEntries`, `plainPass`,
  `plainSimAttempt`); `fsPlainSimGame` is its game (a new trusted game). The programmed attempt
  programs every plain column in column order, and the attempt of the forget step programs the
  closed columns and then the opened ones: `RunEquiv` (runs whose outcomes agree once every cache is
  replaced by its lookups; `runEquiv_programAll_perm`, `RunEquiv.twoPhase_eq`) makes these one game.
  `junk_loop_twoPhase_eventClose` then takes as junk the closed plain columns of an attempt that
  passes and all plain columns with `fsJunk₃` of a failed one; `plainJunkGuessMix` is its
  `JunkGuessMix` from `PlainColumnGuess` (a closed plain column given the view, for any cache law
  that reads the view) and `PlainJunkGuess` (on average over the state, the tapes and `d₁`).
  `fiatShamir_plain_forget_error_bound`: the real game and `fsPlainSimGame` are within
  `c εint + Λ + 2 c εB + c ε₁ + c (εg + εd)`,
  `Λ = (c m₂ (q₁ℓ + q₃ℓ) + C(c m₂, 2) + C(c, 2) m₂² + c² m₂ m₁) / |Salt|`, with `PlainPassFail`
  (`εB`), `PlainSimFail` (`ε₁`), `PlainColumnGuess` (`εg`), `PlainJunkGuess` (`εd`) as inputs.
  `fsPlainSimGame_exhaust_prob_le` is the completeness of the retry policy for it.

* **`FiatShamirPlainRoot.lean`.** `fiatShamir_plain_root_error_bound` discharges
  `PlainPassFail`, `PlainSimFail` and `PlainJunkGuess` from the freshness of the first root on
  average over its digests `d₁` (the first tree never asks the leaf oracle, so the plain columns in
  the cache do not change the law of its root, `runRandom_frame`), and adds the terms of the
  plain columns `m₁ k δv + C(m₁, 2) δp`. `hint` and `PlainColumnGuess` stay inputs.

## 8. The format, the two inputs at a key, and the endpoints

* **The format** (`Blake2sPlainOpen.lean`, `WorkChainsPlain.lean`, `FiatShamirPlainSeed.lean`,
  `Blake2sPlainBound.lean`). Trusted definitions: `PlainOpening`, `Merkle.Opening.toPlain`,
  `plainOpeningEntries` (the fields of the opened columns, then the siblings, no salt),
  `Blake2sPlainProof₃`, `keepRows`, `plainFirstOpening`,
  `blake2sPlainLayoutFormat₃` (the third stage reads the first opening with every opened column,
  and the proof publishes it without salts), `plainLayoutProver`, `WorkChainLayout.tail₃E`,
  `q₃E`, `plainRules`, and `fsPlainSeededGame` with `plainSeedInput`, `plainSaltExpand`: one
  seed per attempt, for the salts of the second tree only. `blake2s_plain_seeded_shape_close`:
  the game of a prover of the shape `OpenShape` with derived salts is within
  `blake2sPlainSeedBound + blake2sPlainBound` of `fsPlainSimGame`, given `hint`, the laws of the
  plain leaves (`hv`, `hp`) and `PlainColumnGuess`.
* **The games at a key** (`RecoveryPlainRom.lean`, `KeyPlainRom.lean`). `keyPlainRealGame` and
  `keyPlainSimGame`: the prover of `keyRealGame` in that format. Only the salts are those of
  `18b3a519`; every other difference from the Rust listed at
  `recovery_final_rom_successOnly_finite_security` stays. The seed of the second tree is drawn at
  the start of an attempt, and the Rust draws it at the commitment of level 1
  (`pcs/beep/mod.rs:1261` at `18b3a519`). That the two agree is a modelling reading, not a
  theorem: the seed is drawn independently of everything before that commitment, so drawing it
  earlier does not change the joint law of what is published; no Lean statement proves the
  equivalence. `key_plain_rom_close_of_columnGuess`: the two games are within `keyPlainBound` given
  `KeyPlainLeafLaw` and `KeyPlainColumnGuess`.
* **The two inputs at a key** (`PlainGuessView.lean`, `PlainColumnWork.lean`, `PlainColumnCoins.lean`,
  `PlainColumnKey.lean`, `PlainColumnKeys.lean`). `plainColumnGuess_of_view`: a cache drawn from a law
  that reads only the view guesses a closed column whose value is spread given the view.
  `workProver₃_forget_view`: the view of the hashed prover with searches is read from its view in
  rounds, on each value of the randomness. `hitCoins_regroup_uniform`: its hit coins are
  squeezed blocks of the first stage, so they are uniform. `key_plainLeafLaw`: `δv = δp =
  |F128|^-16` for `h₁ ≤ 128` under `LeafRoom`. `key_plainColumnGuess_holds`: `PlainColumnGuess` with
  `εg = (q₁ℓ + 2^h₁ + 2·2^h₂ + q₃ℓ) · 2^h₁ · 2^(pins + deep₀ 0) · |F128|^-(2^(lanes₀-1))`. At each
  key `<key>_plain_rom_close` has no input hypothesis.
* **The closed form** (`PlainWorkBound.lean`). `plain_error_bound_le`: `blake2sPlainSeedBound +
  blake2sPlainBound ≤ c X (A + 8 T) / 2^256`, `X = Q₁ + Q₃ + c (T + M)`, under
  `9 (2^h₁ + 2^h₂) + 21 ≤ A`, where the salted closed form `work_error_bound_le` needs `+ 18`. The
  laws of the plain leaves and the guess of a closed column are each at most `X / 2^256` per
  attempt when `2^h₁ 2^h₁ |F128|^-16 ≤ 2^-256` and `2^h₁ 2^(pins + deep₀ 0)
  |F128|^-(2^(lanes₀-1)) ≤ 2^-256` (`plainLeafLaw_small`, `columnGuess_small`); at the Recovery keys
  these quantities are at most `2^-2010` and `2^-997`. The seed term is `3 c` units of
  `X / 2^256`, where the two seeds of the salted game cost `8 c`.
* **The endpoints** (`KeyOpeningRomPlain.lean` and the files on top of it). The names are those
  of the salted model, and they mean the plain game:
  `key_rom_successOnly_finite_security`, `opening_rom_successOnly_finite_security`,
  `<key>_rom_successOnly_finite_security`, `<key>_rom_numeric_successOnly_finite_security`, the
  Pallas forms (`KeyOpeningRomPallas.lean`), the instances (`KeyOpeningInstance.lean`), the
  orders (`KeyOpeningRomOrder.lean`, `KeyProfilesOrder.lean`), the profiles
  (`Recovery.<key>_profile_rom_finite_security`, `KeyProfilesRom.lean`), completeness
  (`key_rom_exhaustion_prob_le`, `<key>_profile_exhaustion_prob_le`), and the wide caps
  (`keyUncap_rom_successOnly_finite_security`, `KeyProfilesUncapped.lean`). For `c ≤ 2^10`
  attempts and `2^64` queries to each oracle before and after the proof:

  | Key | `A` | ε, plain game | ε, salted game |
  | --- | --- | --- | --- |
  | IronwoodJoinSplit, two inputs | `2^22` | `1/2^149` | `1/2^149` |
  | OrchardRecovery | `2^22` | `1/2^149` | `1/2^149` |
  | SaplingRecovery | `2^22` | `1/2^149` | `1/2^149` |
  | IronwoodJoinSplit, five inputs | `2^23` | `1/2^149` | `1/2^149` |
  | key switch | `2^18` | `1/2^152` | `1/2^152` |
  | SaplingRecovery, wide caps | `2^22` | `1/2^140` | `1/2^140` |
  | key switch, wide caps | `2^18` | `1/2^144` | `1/2^144` |

  The literal is the same because `9 (2^h₁ + 2^h₂) + 21` is below `A` at every key (for example
  `3538965 ≤ 2^22` at the trees of `2^18` and `2^17` columns): the extra terms change the closed
  form by `3 c X / 2^256`, and the rounding to a power of two absorbs them. The leaf budget counts
  the queries of both kinds, with and without a salt.
* **What stays with two salted trees.** `keyRealGame`, `keySimGame` (`KeyOpeningRom.lean`), the
  salted chain (`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`,
  `work_error_bound_le`) and the statement at `2^15` words (`RecoveryFinal.lean`, `1/2^150`): that
  geometry exists only at the revisions with two salted trees, so the statement stays on their
  game.

## 9. What is still assumed or idealized

* **The pads are exactly uniform.** The Rust expands them from a 32-byte seed by an XOF; a
  statement about the Rust's pads needs a term for that seed, and no theorem has it.
* **The seeded witness masking is not covered.** The weights must vanish on the cube words (`hℓ'`,
  §1); the seeded witness masking of the Rust puts weight on the pad words, and nothing here applies
  to it. The placements are those of `LayoutS.lean`: S′ at the four Recovery keys and S on the full
  message at the key switch.
* **The facts on the compiled circuit** (`TF`, or `hshape`, `hread`, `hcirc`, `hrel` and the
  limbs at the profiles) and the sizes `hT` of the step sites at the generic statements are
  hypotheses. The basis `D` is trace-dual by hypothesis.
* **Everything else that `recovery_final_rom_successOnly_finite_security` lists**: BLAKE2s as
  independent random oracles, the weights of the cell bindings that ask no oracle, the caps of the
  model, the binding points as header samples, the transcript of the binding points, the region of
  the placement S′, the free functions `hdr` and `frame`, and the last opening, which publishes a
  lane that the Rust omits.
* **The closed-column reserve** of the Rust (`closed_row_reserve`, `view_count + 16 ≤ PAD_WORDS`) is
  in no statement; the argument rests on `LeafRoom` and the counts of the disclosed values.
* **Completeness** at the four Recovery keys has forms with no hypothesis on the positions; the
  sharp forms (`…_indep_prob_le`) rest on `CoinFreeIndepPruned`, which is not proved.
