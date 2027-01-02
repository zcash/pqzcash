# Review 13: Lemma A in Lean (unsalted leaves of level 0)

Reviewed: Lemma A, the closed-column work: `guess_prob_le_of_coset_fibres` (`PadFibre.lean`),
`leaf_rank` (`LeafRank.lean`), `leaf_staged_guess_prob_le` (`LeafRankNovel.lean`) and `LeafRoom`
(`LeafRankMembers.lean`), with their pins. Later commits of this branch address its should-fix
items on the files of this PR.

Reviewer: fresh agent, read-only. Snapshot of the work as left (290 modules).
Files under review: `PadFibre.lean`, `LeafRank.lean`, `LeafRankNovel.lean`, `LeafRankMembers.lean`,
the block "Hinoki ZK: a closed column of level 0" of `TrustBoundary.lean`. Rust read at `8fd5d966`
(zakura-core `common`), and the uncommitted `placement_s.rs` of a local Rust branch. Not built; no
tool run on the Lean. Lean line numbers are those of the reviewed snapshot. `drop-salts.md`, the
draft (D1–D7), the working plan and the progress log are not in this PR.

**Counts: 0 blockers, 5 should-fix, 9 notes; 14 items checked and sound; 6 not checked.**

No Lean statement is false or vacuous. The rank lemma says what §5.1 of `drop-salts.md` says, for
the disclosure map of `Disclosures.lean`, every coin value, and every `A` with
`ker view ⊓ ker fold₀ ≤ ker A`. The should-fix items concern what the view is and what the
staging is. (1) The published claim value `ℓ'(w)` is not in the view for the general `ℓ'` that
the lemmas quantify over. (2) The one-stage staging is the coins-first game, not the
Fiat–Shamir order of the Rust. (3) The statements cover placement S only; production keys use
the seeded witness masking. (4)–(5) Two status lines still say "8" or "with a proof".

---

## (a) Errors

None found in the Lean. Every hypothesis was read against the definitions (B below). The
`hW` of the fibre lemma is proved for `stagedView`, not assumed (`PadFibre.lean:367-389`).

## (b) Overclaims in prose, and (c) hidden content

### SF-1 (should fix; c). The view omits the published claim value `ℓ'(w)`

`LeafRank.lean:315-331` (`leaf_rank`), `LeafRankNovel.lean:160-178`, and the same in the
member capstones. Text: "Let `A` be any linear map of the words that vanishes where the view and
the message of level 1 both do (`hA`)". `drop-salts.md:11-12`: "the view map (every published
field, exactly the matrix of the coverage theorem)".

The prover publishes the target `ℓ'(w)`. It is absorbed at `pcs/beep/mod.rs:796` at
`8fd5d966`, and with the two sumcheck coefficients it fixes the first round polynomial. It is not
a row of `laterRows`. It is not in `ker view ⊓ ker fold₀` in general. So for a weight `ℓ'` that
only satisfies `hℓ'` (vanishes on the cube), an `A` that reads `ℓ'(w)` does not satisfy `hA`,
and `ℓ'(w₀ + P p)` depends on the pads off the cube. The lemma then says nothing about an
observer who knows the claim.

It is harmless where the lemma is meant to be used. There `ℓ' = D.extend ℓ`, and
`DataLayout.extend_comp_P` gives `ℓ' ∘ P = 0`: the claim is a function of the data. The Lean
model also has the target in the prefix (`PrefixGame.target`), as data. But the lemmas are
stated for every `ℓ'` with `hℓ'`, and the prose says "every published field".

Smallest fix: allow `ker ℓ'` in `hA`, as
`ker (view κ ℓ') ⊓ ker (fold₀ κ) ⊓ ker ℓ' ≤ ker A`. The proof is unchanged, because
`ℓ' (outer b τ) = 0` by `hℓ'` and `outer_mem_cubeWords`. Or require `ℓ' ∘ₗ P S = 0` and say
so. Or at least say in the docstrings and in `drop-salts-lean.md` §2 that the claim value is
outside the view and is covered only through `ℓ' ∘ P = 0`.

### SF-2 (should fix; b). The staging is the coins-first order, not the Fiat–Shamir order

`LeafRankNovel.lean:258-263` and `:37-39` ("the view of the compact game: the pins, then the rows
`CompactS.LmapC` for coins and weights that the pins choose"). `PadFibre.lean:37-41`.
`drop-salts-lean.md:92-97` (item 2: "coins that the prefix computes from the pins
(`CompactS.layout` …) … nothing is lost"). `drop-salts.md:34-35` ("The view is staged (later
rows depend on the pins) … nothing is lost"). `TrustBoundary.lean:4907` ("coins and weights
chosen by the pins"). Draft D6 ("Yes, in the form of `leaf_staged_guess_prob_le`").

What the Rust does (`prove_or_verify`, `pcs/beep/mod.rs:769-1000` at `8fd5d966`). The binding
points are `binding_points(root, mixer_seed)`. The batching scalars come after the pin values
are absorbed. The DEEP points of round `k` come after all earlier DEEP values and sumcheck
coefficients. The fold challenge `x` of a round comes **after** that round's DEEP values and its
two coefficients (`:861`). The scalars after a round come after `x`. The switch binding
points come after the root of level 1. The positions of level 0 come after the switch-pin values
(`:938`). The scalars at the switch come after the opened columns. Everything of level 1 comes after
that. So under Fiat–Shamir, `x₀`, `scale₀`, `coeff₀`, the DEEP points of rounds `≥ 1`, the
switch points, `pos₀` (and with it the event "`x` is closed"), `columnCoeff` and all coins of
level 1 are hashes of later disclosed values. That is a dependence in many stages.
`leaf_staged_guess_prob_le` allows coins `raw h` that depend on the pin values `h` only.

Where the one stage is right, it is right in the development's own model. In
`CompactS.layout` the coins are `F.coins hd oc`: the header and the verifier's coins `OC`
(`PrefixGame.withCoins`). They do not depend on the pins at all. Only the weights
`D.extend (ℓ pub)` depend on `h`, through the prefix. With the header coins, the tape `s` and
the verifier's coins fixed, `realRun` shows a function of `(h, LmapC(h) word)`, with
`lateCheck` and aborts included. So `stagedView` with `raw` a function of `h` contains the
compact game, and more. The same holds in the programmed Fiat–Shamir game of draft D1/U3, where
"the three tapes of an attempt … are uniform and independent of its state". So the statement is
enough for the route the design takes: program first, then bound the leaves. It is not a
statement about Fiat–Shamir coins as hashes of the transcript.

Item 2 of `drop-salts-lean.md` is inaccurate in two ways. In `CompactS.layout` the prefix does
not compute the coins; it computes the weights. And the real order has more than one stage.

Smallest fix, prose only. Say that the one-stage form is the coins-first order of `CompactS`
and the order of the programmed game, where coins are independent of the pads. Say that coins
computed by Fiat–Shamir from the transcript would need a view in many stages. Correct "coins that
the prefix computes" to "weights that the prefix computes".

What a version in many stages needs (if the ROM step ever bounds the leaf before programming):

1. A view `W p = (v₁, v₂, …, v_r)` with `v_k = L_k(v_<k)(w₀ + P p)`, each `L_k` linear and
   chosen by the earlier values. Any independent randomness (oracle, random digests, the
   observer's coins) is fixed outside the probability over the pads.
2. `hW` for it, by induction on `k`. The fibre of a value is the coset of
   `⋂_k ker (L_k(v_<k) ∘ P)`. Then `guess_prob_le_of_coset_fibres` applies as it stands.
3. The identification: at the final value `ω`, the rows of all stages are the rows of
   `J × LmapC` at the coins `κ(ω)` (a sub-list of `laterRows`). Then `leaf_rank_novel_capstone`
   at `κ(ω)` gives `ht`, since it holds for all coins.
4. `E` an event of the whole view, since `pos₀` is known only at the end.

This is small (perhaps 100–200 lines), because the rank lemma is already for every coin value.

### SF-3 (should fix; b). Scope: placement S only; the shipped seeded witness masking is not covered

`drop-salts-lean.md` (whole note), the working plan, the progress log, and the module
docstrings of `LeafRank*.lean`.

At `8fd5d966` the Rust uses the seeded witness masking (`compact_mask.rs`). Its `extend_weights`
puts `scale · weight` on the pad words (`result[pad] += scale * weights[i]`). So `ℓ'` does not
vanish on any pure cube, and `hℓ'` fails. `placement_s.rs` is uncommitted in a local Rust
branch, and its own docstring says "No production key selects it". `drop-salts.md` §5.1 remark
(iii) says the seeded witness masking is not covered. None of the summaries of this work (the
note, the working plan, the progress log) or the Lean docstrings say so. Instead they say "the
designed prover" and "the four openings". A reader could take "the salts of level 0 can go" for
the keys in production.

Smallest fix: one sentence in `drop-salts-lean.md` §Scope, the working plan and the progress log.
"Placement S only (not selected by any production key at `8fd5d966`); for the seeded mixer `hℓ'`
fails and Lemma A does not apply."

### SF-4 (should fix; b). The progress log still says "8 field elements of entropy"

The progress log says: "the fibre lemma and Lemma A (level-0 leaves keep 8 field elements of
entropy given the view)". This is the overclaim that this work corrected elsewhere. The bound is
`8 − u(x)`, which is 0 when 8 field coins fall on `x`. It holds for uniform pads, fixed data and
the view of `Disclosures`, without the hashes. Fix: "keep `8 − u(x)` field elements … (`u(x)`
the field coins on `x`)".

### SF-5 (should fix; b). `drop-salts.md` keeps three uncorrected claims

The dated correction (`drop-salts.md:26-35`) names the sentence at `:37-39` and the table row
`:58`. These are left:

* `:37`: "**Level 0: the salts can go at all four members, with a proof.**" Only the algebraic
  part is proved. The ROM step is a text design (draft D1–D7), and no game without salts exists.
* `:98-99`: "Route A … Proved by Lemma A with no hypothesis on the coins." The bound is
  `8 − u(x)`. Using it needs the expectation over the field coins. Draft D5 says this "needs the
  u field coins of an attempt to be independent and uniform", and the alternative crude term
  `≈ 2^-106` would dominate the endpoint. So a hypothesis on the coins is needed.
* `:513`, table of §7: "level 0 | none: `t_0 ≥ 15` measured, `≥ 8` proved". The bound is
  `≥ 8 − u(x)`.

Smallest fix: extend the dated box to these three lines, or edit them in place.

### Notes (b/c)

* **N-1 (note). The view excludes hash outputs, by design; say it where "the view" is used.**
  The level-0 root, the multiproof siblings (`commitment.rs` `regenerate`/`open`: digests of
  unopened neighbouring leaves and subtrees), the level-1 root and the proof-of-work nonces are
  hash outputs. They are not in `view`. That is right for Lemma A: they are what the ROM step
  handles, and the pin points (`binding_points(root, …)`) depend on the root too. The Lean
  docstrings say "no statement here is about a hash". The notes' phrase "every published field"
  (`drop-salts.md:12`) should read "every published field element, other than hash outputs and the
  data-only messages of the prefix".
* **N-2 (note). Pads are an XOF of a 256-bit seed.** `random_fields` (`pcs/beep/mod.rs`, after
  `random_seed`) expands a 32-byte system seed. Lemma A gives `128 · (8 − u)` bits of min-entropy
  for **uniform** pads. An observer without a bound on its work learns the seed from the ~1,700
  disclosed linear values, so for real pads the statement holds only computationally (XOF as a
  random oracle or PRG). The development takes these pads uniform everywhere (`Sampling.lean`), so
  this is not new. But the ROM step that counts leaf-oracle queries should carry a term for the
  seed (or the XOF), as `seed_salts_error_bound` does for the salts.
* **N-3 (note).** `LeafRankMembers.lean:42`: "`coinHits` can be as large as
  `pins + deep₀ 0 = 8`". It is 7 at the key switch (`deep₀ 0 = 5`).
* **N-4 (note). Edge cases are not said at the general statements.** `j > 2^(lanes₀−1)` makes the
  bound of `leaf_staged_guess_prob_le` trivial through natural subtraction. This is said in
  `LeafRankMembers` and in the pin comment, not at `LeafRankNovel.lean:258`. For `lanes₀ = 0` there
  is no `k₀`, so `leaf_rank` and everything after it are vacuous. That is harmless, since
  `LeafRoom` fixes `lanes₀ = 4`.
* **N-5 (note). Endpoint disconnection is said in the pin comment and in `drop-salts-lean.md` §4,
  not in the module docstrings.** `LeafRankNovel.lean:46-53` and `LeafRankMembers.lean:38-43` say
  that no game or endpoint without salts exists. They do not say that `novelCoins β raw`,
  `stagedView` and `w₀` are not identified with any endpoint's `Frame.coins` and `realRun` (draft
  D6 calls this "the main risk"). One sentence each.
* **N-6 (note). `hA` could be stronger at no cost.** The proof puts `τ ⊗ b` in `ker` of the
  **first** fold (`fold1_spread`), and `ker (fold1 …) ≤ ker fold₀`. So the lemma holds modulo the
  whole message after the first fold, not only modulo the message of level 1. This is not needed.
  It would make "does not depend on what level 1 hides" a corollary of a stronger statement.
* **N-7 (note). `hA` is stated on words, not on pads.** Disclosures that depend on the data only
  (the prefix, the Pallas messages, the target when `ℓ' ∘ P = 0`) cannot be put into `A`. They are
  covered because `w₀` is fixed and `g` may read them. The probability statements say "fixed data",
  so this is correct. A form with `ker (view ∘ P) ⊓ ker (fold₀ ∘ P) ≤ ker (A ∘ P)` would make it
  explicit.
* **N-8 (note). `drop-salts-lean.md` item 4, "none is missing from the paper's list".** This is
  true against `Disclosures.laterRows`, all six parts of which the proof goes through. Both lists
  leave out the claim value `ℓ'(w)` (SF-1) and the hashes (N-1).
* **N-9 (note).** `LeafRank.lean:28-29` says that the tables the first fold kills "are those with
  halves `x • σ` and `(1 + x) • σ`". The Lean proves inclusion and injectivity
  (`fold1_spread`, `spread_injective`), which is all the bound uses. Equality is true but not
  stated.

## (d) Checked and sound

1. **Rows after level 0 go through `fold₀`, in the definitions.** `switchRows`
   (`evalPt ∘ fold₀`), the rounds of level 1 (`map (· ∘ₗ fold₀ κ)`), `finalRows`
   (`proj ∘ fold₁ ∘ fold₀`) and `openColumns₁` (`openColumn ∘ fold₀`) all read the word only through
   `fold₀` (`Disclosures.lean:199-221`). `fold₀ = foldN κ.x₀` is the message of level 1, which
   matches the Rust `bind_low` four times and `commit(new_params, &state.message)`. The rounds 2–4
   of level 0 read it through `fold1 (x₀ 0)` and are in `view`, not in `fold₀`
   (`Level.lean:217-222`). So "the bound stays if all of level 1 is shown" is right, the salted
   level-1 tree included.
2. **Disclosures that read the level-0 word are in `view`.** `hash_row` hashes the 16 lane values
   at one position (`commitment.rs:392-402`). An opening discloses every lane of the column
   (`transcript.fields(queries * width, …)`), which is `openColumns₀` with `lanes G.lanes₀`.
   Neighbouring leaves are disclosed only as digests (`regenerate` returns columns at the asked
   positions only). The pins are `J`. The first round is `roundRows`: two DEEP values per point
   (`sums[0]`, `sums[1]` on pairs) and the coefficients `Σ f₀w₀` and `Σ (f₀+f₁)(w₀+w₁)`, which
   match `coeffRow0` and `coeffRow2`. One `beep::prove` per commitment (`pcs/mod.rs:394`).
3. **Weights.** At placement S, `extend_weights` (`placement_s.rs:303-320`) is zero on the cube,
   and so is `DataLayout.extend` (`extend_apply_of_mem_cubeWords`). The only disclosed inner
   products whose weights do not vanish on the cube are the pins, the DEEP values and the opened
   columns. These are exactly the conditions imposed on `b`, or else they factor through the first
   fold. The Pallas pads are data words whose only reader is the opening with the data query
   (`notes/pivot-pallas.md`). In the model the prefix sees the word only through `h`
   (`Interactive.realRun`).
4. **`coinHits` is the right count for the Lean's points, and for the Rust's.** `pinMid` is
   `shiftPoint … (z^(2^lanes₀))` and `mid₀ 0 m` is `shiftPoint … (ζ^(2^(lanes₀−1)))`
   (`NovelCoins.lean:191-210`). `columnAt` is `shiftPoint … x`, and
   `evalPt_shiftPoint_cubeTable` makes all three the value of one polynomial at a field element.
   The Rust `interleaved_factors` raises `z` to `2^lanes_log`: 16 for the pins and 8 for the first
   DEEP round (`lanes_log − 1`). Switch pins and later DEEP points go through a fold. With
   multiplicity, the count is an upper bound on what `leaf_rank` subtracts.
5. **`leaf_rank`.** The proof covers all six parts of `mem_laterRows` and the pins. The
   conditions on `σ` (not on `τ`) for `Ep` and `Ed` are correct (`exists_first_fold_kernel`).
   `fold1_spread` holds for every `x`, `0` and `1` included. For an opened position, `hρ` and
   `hrow` contradict each other, so the statement is about closed columns only, as it should be.
6. **`columnAt`.** `columnAt_pos₀` is `rfl`: the opened columns are `columnAt` at the positions.
   For an `x` that is not a position of the domain, `columnAt β x` is still a well-defined
   functional. The statement is true of it and says nothing harmful. `beta128` is the bit basis,
   matching `F::from_bits`.
7. **The fibre lemma** (`PadFibre.lean:146-212`). The guess `g` may be any function of the view.
   `E` is any event of the view. The bound is joint (`Pr[E ∧ right] ≤ |F|^-t Pr[E]`), which is the
   form needed to sum over `j`. `hW` is satisfiable (linear views) and proved for `stagedView`.
8. **`leaf_staged_guess_prob_le`.** `hJ` and `hE` are satisfiable. Going from `Lmap` to `LmapC`
   (`LmapC_eq_zero_of_Lmap`) is sound. `omega` gets `t` from `2^(lanes₀−1) ≤ coinHits + rank` and
   `coinHits ≤ j`.
9. **Room numbers.** `37+2+6+1 = 46`, `38+2+6+1 = 47` (twice), `58+2+5+1 = 66`, against
   `2^3 · 8 = 64` and `2^3 · 10 = 80` (`KeyOpening.lean:59-94`, `Disclosures.lean:70-79`).
   `lanes₀ = 4` gives 8 and 16.
10. **`leaf_value_prob_le`, `leaf_pair_prob_le`.** The pads are uniform. The data `w₀`, the
    positions `x`, `x'` and the value `y` are fixed. There are no coins and no view, and the leaf
    need not be closed. The first needs only `X_0 = 1`. The second needs the basis independent and
    two cube coefficients. Item 8 of `drop-salts-lean.md` is right that a discarded attempt needs
    the joint event `row = y ∧ failed`, which this bounds.
11. **The expectation in item 9.** For `k` independent coins, each falling on `x` with
    probability at most `1/|F|`, `E[|F|^u] = Π (1 + (|F|−1) p_i) < 2^k`. That gives
    `2^(pins+d_1) N_0 |F|^-8` as stated.
12. **The pin comment** (`TrustBoundary.lean:4875-4924`). It agrees with the Lean apart from SF-2
    ("coins … chosen by the pins"). It states `8 − coinHits`, "no expectation over the field
    coins", and that no game or endpoint without salts exists.
13. **The working plan's paragraph.** It is accurate apart from SF-3: it says `8 − u(x)` and "no
    game, hash statement or endpoint without salts".
14. **Pins.** 64 `assert_*` lines in the block. I did not cross-check them one by one against the
    declarations of the four files, and I did not run the scripts.

## (e) Not checked

* That `NovelCoins`' reading of the Rust vectors (novel basis, positions as `from_bits`, tensor
  directions `z^(2^b)`) is exact. This is pre-existing (reviewed before), and only the exponents
  in 4 were re-read.
* The geometries against `Policy` (pre-existing).
* The coverage theorems and `GoodSPruned` (not used by Lemma A).
* The ROM design D1–D7, beyond its claims about the proved statements (SF-2 on D6; D5's
  independence hypothesis in SF-5).
* Whether the outer protocol (GKR, BitZ) reads the compact pads anywhere other than commit and
  prove. I saw only `prepare_message` → `commit`, and `beep::prove`.
* Level 1, which is not in the Lean.
