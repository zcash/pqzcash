module

public import PQZcash.Hinoki.ZK.KeyOpeningRomComplete

@[expose] public section

/-!
# The searches without the caps of the model, for the opening of any key

The model caps every search: a search that has not found a nonce after its cap makes the
attempt fail. The Rust caps only one kind, and only at some keys. This file builds the layout
in which each search has the cap of the Rust where the Rust has one, and elsewhere a cap so
large that it is reached with negligible probability. It states zero knowledge and the bound
on a failed attempt for that layout, at every opening.

## The caps of the Rust and of the model

Rust paths are under `zakura-core/common/crates/hinoki/src` at `8fd5d966`.

* **A search of the compact proof** (`Exchange::challenge`, `pcs/mod.rs:546-569`). With compact
  work the prover gives up on a nonce of `2 ^ 16` or more (`:556`), so the cap `2 ^ 16` of
  `Site.step` is that of the Rust. Compact work is on exactly when the relation has a selection
  (`compact_opening_work`, `circuit/relation/mod.rs:710-712`; `proof/mod.rs:196`). Without it
  the nonce runs over all of `u64` (`transcript/mod.rs:95-120`).
* **A search of the opening** (`pcs/beep/mod.rs:689-709`) and **a search of the circuit
  transcript** (`proof/reductions/sumcheck.rs:59-64`) run over all of `u64` at every key. Their
  caps `2 ^ bits * m` and `2 ^ 10 * m` are of the model alone.

In the Rust a search that exhausts the `2 ^ 64` nonces panics (`transcript/mod.rs:106-111`); the
search of the circuit transcript overflows its `u64` counter. No search gets there in practice.

## The layout with wide caps

`Site.stepWide m bb` is `Site.step m bb` except that a search of the compact proof with `b` bits
has the cap `2 ^ b * m` of the other searches. The layout is `keyWorkChains` on the sites
`T.uncap nb` and the bits `uncapBits nb bb`: a search of the compact proof with `b` bits becomes
the search `nb + b` of the opening, whose bits are `b`. `keyUncap_st₁`, `keyUncap_st₂`,
`keyUncap_st₃` prove that the three schedules are the schedules of `keyWorkChains` with
`Site.stepWide` in place of `Site.step`; the bytes of the samples and the bits of the searches
are those of the sites `T` (`keyUncap_bitsAt`). So no definition of the model changes: the games
are `keyPlainRealGame` and `keyPlainSimGame` at other arguments.

A search with `b ≤ 64` bits and the cap `2 ^ b * m` rejects all its answers with probability at
most `2 ^ (-m)` (`blake2s_work_modelCap_prob_le`). At `m = 2 ^ 16` that is `2 ^ (-65536)`.

## Results

* `keyUncap_rom_successOnly_finite_security`: the real and the simulated game of the layout
  with wide caps are within `c * X * (A + 8 * Tt) / 2 ^ 256`, for every bound `Tt ≤ 2 ^ 64` on
  the blocks of an attempt (`uncapBlocks`).
* `keyUncap_sim_attempt_fail_prob_le`: one attempt of its simulator returns no view with
  probability at most `pA + (nb + cbits.length + nc) / 2 ^ m`.

Every statement holds for every head `head` of the witness-binding chain and the opening chain,
so in both orders of the transcript ("Both orders of the transcript", `KeyOpeningRom.lean`).

## What is not shown

* The simulated game is that of the layout with wide caps, not the one of the layout with the
  caps of the model. A statement against the latter needs the two simulators coupled until a
  search reaches a cap of the model, through formats that read the caps; it is not here.
* A search still has a cap, `2 ^ b * m` nonces. The Rust's is `2 ^ 64`. The prover of the Rust
  is in no theorem.
* The loops of the positions keep the caps `K₀`, `K₁` of the model. The Rust loops until it has
  enough distinct positions (`pcs/beep/mod.rs:715-721`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## Sites with wide caps -/

namespace Site

/-- A search of the compact proof with `b` bits becomes the search `nb + b` of the opening.
Every other site is kept. With `uncapBits nb bb` its step is `stepWide` (`step_uncap`). -/
def uncap (nb : ℕ) : Site → Site
  | compact b => beep (nb + b)
  | s => s

/-- The step of a site with wide caps: a search of the compact proof with `b` bits has the cap
`2 ^ b * m`; every other site has its step `Site.step m bb`. -/
def stepWide (m : ℕ) (bb : ℕ → ℕ) : Site → WStep Block
  | compact b => .work 0 (blake2sWorkOk b) (2 ^ b * m)
  | s => s.step m bb

/-- `uncap` keeps whether a site is a sample: the schedules with wide caps have the same `coin`
rounds (`keyUncap_coinCount`). -/
theorem isSample_uncap (nb : ℕ) (s : Site) : (s.uncap nb).isSample = s.isSample := by
  cases s <;> rfl

/-- `uncap` keeps the lead blocks of a site, so the lead blocks with wide caps are those with
the caps of the model (`keyUncap_leadBlocks`). -/
theorem lead_uncap (nb : ℕ) (s : Site) : (s.uncap nb).lead = s.lead := by
  cases s <;> rfl

/-- `uncap` keeps a site good: a search of the compact proof with at most 64 bits becomes a
search of the opening, which is good. Gives the hypothesis of `keyWorkChains_valid` in
`keyUncap_valid`. -/
theorem good_uncap (nb : ℕ) {s : Site} (h : s.good = true) : (s.uncap nb).good = true := by
  cases s <;> first | rfl | exact h

end Site

/-- The bits of the searches with wide caps: `bb i` for a search `i < nb` of the opening, and
`b` for the search `nb + b` that a search of the compact proof with `b ≤ 64` bits became. -/
def uncapBits (nb : ℕ) (bb : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < nb then bb i else min (i - nb) 64

/-- Below `nb`, the bits with wide caps are the bits `bb` of the searches of the opening. -/
theorem uncapBits_of_lt {nb : ℕ} (bb : ℕ → ℕ) {i : ℕ} (h : i < nb) : uncapBits nb bb i = bb i :=
  by simp [uncapBits, h]

/-- The search `nb + b` that a search of the compact proof with `b ≤ 64` bits became has `b`
bits. -/
theorem uncapBits_add {nb b : ℕ} (bb : ℕ → ℕ) (h : b ≤ 64) : uncapBits nb bb (nb + b) = b := by
  simp [uncapBits, Nat.min_eq_left h]

/-- The bits with wide caps fit 4 bytes when the bits `bb` do: the bits condition of
`keyWorkChains_valid` in `keyUncap_valid`. -/
theorem uncapBits_lt {bb : ℕ → ℕ} (hbb : ∀ i, bb i < 2 ^ 32) (nb i : ℕ) :
    uncapBits nb bb i < 2 ^ 32 := by
  unfold uncapBits
  split_ifs
  · exact hbb i
  · exact lt_of_le_of_lt (Nat.min_le_right _ _) (by norm_num)

namespace Site

variable (m : ℕ) (bb : ℕ → ℕ) {nb : ℕ}

/-- **A site has the step with wide caps after `uncap`.** For a good site whose searches of the
opening are below `nb`. -/
theorem step_uncap {s : Site} (hs : s.good = true) (hb : ∀ i, s = .beep i → i < nb) :
    (s.uncap nb).step m (uncapBits nb bb) = s.stepWide m bb := by
  cases s with
  | compact b =>
    simp only [good, decide_eq_true_eq] at hs
    simp only [uncap, step, stepWide, uncapBits_add bb hs]
  | beep i => simp only [uncap, step, stepWide, uncapBits_of_lt bb (hb i rfl)]
  | _ => rfl

/-- A site that is not a search of the compact proof, and whose searches of the opening are
below `nb`, has the same step with the bits `uncapBits nb bb`, and it is its step with wide
caps. -/
theorem step_uncapBits {s : Site} (hc : ∀ b, s ≠ .compact b) (hb : ∀ i, s = .beep i → i < nb) :
    s.step m (uncapBits nb bb) = s.stepWide m bb := by
  cases s with
  | compact b => exact absurd rfl (hc b)
  | beep i => simp only [step, stepWide, uncapBits_of_lt bb (hb i rfl)]
  | _ => rfl

/-- A good site whose searches of the opening are below `nb` has, after `uncap` and with the
bits `uncapBits nb bb`, the bits it has with `bb`. Feeds `keyUncap_bitsAt`. -/
theorem bits_uncap {s : Site} (hs : s.good = true) (hb : ∀ i, s = .beep i → i < nb) :
    (s.uncap nb).bits (uncapBits nb bb) = s.bits bb := by
  cases s with
  | compact b =>
    simp only [good, decide_eq_true_eq] at hs
    simp only [uncap, bits, uncapBits_add bb hs]
  | beep i => simp only [uncap, bits, uncapBits_of_lt bb (hb i rfl)]
  | _ => rfl

/-- A site whose searches of the opening are below `nb` has the same bits with `uncapBits nb bb`
as with `bb`. Feeds `keyUncap_bitsAt` for the sites that `uncap` leaves alone. -/
theorem bits_uncapBits {s : Site} (hb : ∀ i, s = .beep i → i < nb) :
    s.bits (uncapBits nb bb) = s.bits bb := by
  cases s with
  | beep i => simp only [bits, uncapBits_of_lt bb (hb i rfl)]
  | _ => rfl

/-- `uncap` keeps the bytes of a sample, so the samples of the layout with wide caps read as
many bytes (`keyUncap_bitsAt`). -/
theorem len_uncap (s : Site) : (s.uncap nb).len = s.len := by
  cases s <;> rfl

/-- `uncap` keeps the block number of a site (`keyUncap_bitsAt`). -/
theorem blk_uncap (s : Site) : (s.uncap nb).blk = s.blk := by
  cases s <;> rfl

end Site

/-- The sites of a step list with wide caps: `Site.uncap` on each site of the three
transcripts. -/
def StepSites.uncap (nb : ℕ) (T : StepSites) : StepSites where
  circuit := T.circuit.map (Site.uncap nb)
  reduction := T.reduction.map (Site.uncap nb)
  ringSwitch := T.ringSwitch.map (Site.uncap nb)

/-- The sites of a step list with wide caps are `uncap` of its sites, in order. -/
theorem StepSites.uncap_all (nb : ℕ) (T : StepSites) :
    (T.uncap nb).all = T.all.map (Site.uncap nb) := by
  simp only [StepSites.all, StepSites.uncap, List.map_append]

/-- **An upper bound on the blocks of an attempt with wide caps**, from sizes: one block for each
of its `n` squeezes, two lead blocks for each squeeze and each of the `nc` searches of the
circuit transcript, and a seed and `2 ^ b * m` answers for a search of `b` bits: the bits `cb`
of the compact proof, `bb i` for the `nb` searches of the opening and `10` for the circuit
transcript. -/
def uncapBlocks (cb : List ℕ) (nc nb m : ℕ) (bb : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + (2 * (n + nc) + ((cb.map fun b => 1 + 2 ^ b * m).sum +
    (((List.range nb).map fun i => 1 + 2 ^ bb i * m).sum + nc * (1 + 2 ^ 10 * m))))

/-! ## The layout with wide caps -/

section Layout

variable {G : Geometry} {K₀ K₁ : ℕ} {T : StepSites} (m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ)
  (stmt head : List (List UInt8))
  (post : Context → List (List UInt8) → List Block → List (List UInt8))
  (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8)) {k a₁ a₂ a₃ r nc : ℕ} {cb : List ℕ}

local notation "𝔫" => 2 * G.lanes₀ + 2 * G.lanes₁ + 4

local notation "𝔏" => keyWorkChains G K₀ K₁ T m bb n₀ stmt head post postO₁ postO₂ frame

local notation "𝔘" => keyWorkChains G K₀ K₁ (T.uncap 𝔫) m (uncapBits 𝔫 bb) n₀ stmt head post
  postO₁ postO₂ frame

/-- A site of the opening that is not a sample is a search `i < nb` of the opening. -/
theorem open_site_beep (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) {s : Site}
    (hs : s ∈ openSites₁ G K₀ K₁ ++ (openSites₂ G K₀ ++ openSites₃ G K₀ K₁))
    (hn : s.isSample = false) : ∃ i < 𝔫, s = .beep i := by
  have hmem : s ∈ ((openSites₁ G K₀ K₁).filter fun s => !s.isSample) ++
      (((openSites₂ G K₀).filter fun s => !s.isSample) ++
        ((openSites₃ G K₀ K₁).filter fun s => !s.isSample)) := by
    simp only [List.mem_append, List.mem_filter, hn, Bool.not_false, and_true] at hs ⊢
    exact hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hO.searches.mem_iff.mp hmem)
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- A site of the opening is no search of the compact proof, and its searches of the opening
are below `nb`. -/
theorem open_site_ok (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) {s : Site}
    (hs : s ∈ openSites₁ G K₀ K₁ ++ (openSites₂ G K₀ ++ openSites₃ G K₀ K₁)) :
    (∀ b, s ≠ .compact b) ∧ ∀ i, s = .beep i → i < 𝔫 := by
  cases hsm : s.isSample
  · obtain ⟨i, hi, rfl⟩ := open_site_beep hO hs hsm
    exact ⟨fun b h => Site.noConfusion h, fun j hj => by cases hj; exact hi⟩
  · refine ⟨fun b h => ?_, fun i h => ?_⟩ <;> (subst h; simp [Site.isSample] at hsm)

/-- A site of the step list is good and no search of the opening. -/
theorem step_site_ok (hT : T.Sized r cb nc) {s : Site} (hs : s ∈ T.all) :
    s.good = true ∧ ∀ i, s ≠ .beep i := by
  refine ⟨hT.good s hs, fun i h => ?_⟩
  subst h
  have hmem : Site.beep i ∈ T.all.filter fun s => !s.isSample :=
    List.mem_filter.mpr ⟨hs, rfl⟩
  rcases List.mem_append.mp (hT.searches.mem_iff.mp hmem) with h | h
  · obtain ⟨b, -, hb⟩ := List.mem_map.mp h
    exact Site.noConfusion hb
  · exact Site.noConfusion (List.eq_of_mem_replicate h)

/-- A search of the compact proof of the step list has at most 64 bits. -/
theorem compact_bits_le (hT : T.Sized r cb nc) {b : ℕ} (hb : b ∈ cb) : b ≤ 64 := by
  have hmem : Site.compact b ∈ T.all.filter fun s => !s.isSample :=
    hT.searches.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem hb))
  have hg := hT.good _ (List.mem_filter.mp hmem).1
  simpa [Site.good] using hg

/-- The sites of the first stage with wide caps are `uncap` of those of the first stage. -/
theorem stage₁SitesOf_uncap (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) :
    stage₁SitesOf G K₀ K₁ (T.uncap 𝔫) n₀ = (stage₁SitesOf G K₀ K₁ T n₀).map (Site.uncap 𝔫) := by
  have hid : ∀ l : List Site, (∀ s ∈ l, ∀ b, s ≠ .compact b) → l.map (Site.uncap 𝔫) = l :=
    fun l h => (List.map_congr_left (g := id) fun s hs => by
      cases s with
      | compact b => exact absurd rfl (h _ hs b)
      | _ => rfl).trans (List.map_id l)
  have hhead : (headerSitesOf G.pins n₀).map (Site.uncap 𝔫) = headerSitesOf G.pins n₀ :=
    hid _ fun s hs b h => by
      subst h
      simp [headerSitesOf] at hs
  have hopen : (openSites₁ G K₀ K₁).map (Site.uncap 𝔫) = openSites₁ G K₀ K₁ :=
    hid _ fun s hs => (open_site_ok hO (List.mem_append_left _ hs)).1
  simp only [stage₁SitesOf, StepSites.uncap, List.map_append, hhead, hopen]

/-- **The first stage with wide caps.** Its schedule is that of the sites of the first stage
with `Site.stepWide` for `Site.step`. -/
theorem keyUncap_st₁ (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized r cb nc) :
    (𝔘).st₁.steps = (stage₁SitesOf G K₀ K₁ T n₀).map (Site.stepWide m bb) := by
  rw [keyWorkChains_st₁, stage₁SitesOf_uncap n₀ hO, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  simp only [stage₁SitesOf, List.mem_append] at hs
  rcases hs with (((hs | hs) | hs) | hs) | hs
  · rw [Site.step_uncap _ _ (by simp [headerSitesOf] at hs; rcases hs with h | h <;>
      (rw [h.2]; rfl)) (fun i h => by subst h; simp [headerSitesOf] at hs)]
  all_goals first
    | (have hs' : s ∈ T.all := by simp only [StepSites.all, List.mem_append]; tauto
       exact Site.step_uncap _ _ (step_site_ok hT hs').1
         fun i h => absurd h ((step_site_ok hT hs').2 i))
    | (have ho := open_site_ok hO (List.mem_append_left _ hs)
       have hu : s.uncap 𝔫 = s := by
         cases s with
         | compact b => exact absurd rfl (ho.1 b)
         | _ => rfl
       rw [hu]
       exact Site.step_uncapBits _ _ ho.1 ho.2)

/-- The second stage with wide caps has the schedule of its sites with `Site.stepWide`. -/
theorem keyUncap_st₂ (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) :
    (𝔘).st₂.steps = (openSites₂ G K₀).map (Site.stepWide m bb) := by
  rw [keyWorkChains_st₂]
  refine List.map_congr_left fun s hs => ?_
  have ho := open_site_ok hO (List.mem_append_right _ (List.mem_append_left _ hs))
  exact Site.step_uncapBits _ _ ho.1 ho.2

/-- The third stage with wide caps has the schedule of its sites with `Site.stepWide`. -/
theorem keyUncap_st₃ (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) :
    (𝔘).st₃.steps = (openSites₃ G K₀ K₁).map (Site.stepWide m bb) := by
  rw [keyWorkChains_st₃]
  refine List.map_congr_left fun s hs => ?_
  have ho := open_site_ok hO (List.mem_append_right _ (List.mem_append_right _ hs))
  exact Site.step_uncapBits _ _ ho.1 ho.2

/-- **The bits of the searches with wide caps are those of the sites `T`.** At every step of the
first stage the bits of the search are those of the layout with the caps of the model; the
bytes of the samples and the numbers of the blocks are equal too. -/
theorem keyUncap_bitsAt (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized r cb nc) (t : ℕ) :
    bitsAt (uncapBits 𝔫 bb) (stage₁SitesOf G K₀ K₁ (T.uncap 𝔫) n₀) t =
        bitsAt bb (stage₁SitesOf G K₀ K₁ T n₀) t ∧
      lenAt (stage₁SitesOf G K₀ K₁ (T.uncap 𝔫) n₀) t = lenAt (stage₁SitesOf G K₀ K₁ T n₀) t ∧
      blkAt (stage₁SitesOf G K₀ K₁ (T.uncap 𝔫) n₀) t = blkAt (stage₁SitesOf G K₀ K₁ T n₀) t := by
  rw [stage₁SitesOf_uncap n₀ hO]
  simp only [bitsAt, lenAt, blkAt, List.length_map, List.getElem?_map]
  cases hs : (stage₁SitesOf G K₀ K₁ T n₀)[(stage₁SitesOf G K₀ K₁ T n₀).length - t]? with
  | none => simp
  | some s =>
    have hmem := List.mem_of_getElem? hs
    simp only [Option.map_some, Option.getD_some, Site.len_uncap, Site.blk_uncap, and_true]
    simp only [stage₁SitesOf, List.mem_append] at hmem
    rcases hmem with (((hm | hm) | hm) | hm) | hm
    · simp only [headerSitesOf, List.mem_append, List.mem_replicate] at hm
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    all_goals first
      | (have hs' : s ∈ T.all := by simp only [StepSites.all, List.mem_append]; tauto
         exact Site.bits_uncap _ (step_site_ok hT hs').1
           fun i h => absurd h ((step_site_ok hT hs').2 i))
      | (have ho := open_site_ok hO (List.mem_append_left _ hm)
         have hu : s.uncap 𝔫 = s := by
           cases s with
           | compact b => exact absurd rfl (ho.1 b)
           | _ => rfl
         rw [hu]
         exact Site.bits_uncapBits _ ho.2)

/-- The layout with wide caps is valid, as the layout with the caps of the model. -/
theorem keyUncap_valid (hT : T.Sized r cb nc) (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ x ∈ stmt, x.length < 2 ^ 64)
    (hhead : ∀ x ∈ head, x.length < 2 ^ 64)
    (hpost : ∀ k ms bs, ∀ x ∈ post k ms bs, x.length < 2 ^ 64)
    (hpostO₁ : ∀ ms bs, ∀ x ∈ postO₁ ms bs, x.length < 2 ^ 64)
    (hpostO₂ : ∀ ms bs, ∀ x ∈ postO₂ ms bs, x.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ x ∈ frame a, x.length < 2 ^ 64) : (𝔘).Valid :=
  keyWorkChains_valid m _ n₀ stmt head post postO₁ postO₂ frame
    (fun s hs => by
      rw [StepSites.uncap_all] at hs
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact Site.good_uncap _ (hT.good s' hs'))
    hO (uncapBits_lt hbb _) hstmt hhead hpost hpostO₁ hpostO₂ hframe

/-- The schedules with wide caps have one `coin` round for each squeeze, as with the caps of the
model. -/
theorem keyUncap_coinCount (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hr : T.all.countP Site.isSample = r) :
    coinCount (𝔘).st₁.steps = n₀ + G.pins + r + a₁ ∧ coinCount (𝔘).st₂.steps = a₂ ∧
      coinCount (𝔘).st₃.steps = a₃ :=
  keyWorkChains_coinCount m _ n₀ stmt head post postO₁ postO₂ frame hO
    (by rw [StepSites.uncap_all, List.countP_map]
        convert hr using 2
        funext s
        exact Site.isSample_uncap _ s)

/-- **The searches with wide caps.** The searches of the three stages are, in some order,
`searchSites [] nc m (cb ++ beepBits)`: every search, of the compact proof or of the opening or
of the circuit transcript, has the cap `2 ^ b * m` for its bits `b`. -/
theorem keyUncap_sites (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized r cb nc) :
    (workSteps (𝔘).st₁.steps ++ (workSteps (𝔘).st₂.steps ++ workSteps (𝔘).st₃.steps)).Perm
      (searchSites [] nc m (cb ++ (List.range 𝔫).map bb)) := by
  rw [keyWorkChains_st₁, keyWorkChains_st₂, keyWorkChains_st₃, workSteps_map_step,
    workSteps_map_step, workSteps_map_step, ← List.filterMap_append, ← List.filterMap_append,
    filterMap_work_filter]
  have hh : (headerSitesOf G.pins n₀).filter (fun s => !s.isSample) = [] := by
    simp [headerSitesOf, Site.isSample]
  have e : (stage₁SitesOf G K₀ K₁ (T.uncap 𝔫) n₀ ++ (openSites₂ G K₀ ++ openSites₃ G K₀ K₁)).filter
      (fun s => !s.isSample) = ((T.uncap 𝔫).all.filter fun s => !s.isSample) ++
        (((openSites₁ G K₀ K₁).filter fun s => !s.isSample) ++
          (((openSites₂ G K₀).filter fun s => !s.isSample) ++
            ((openSites₃ G K₀ K₁).filter fun s => !s.isSample))) := by
    simp only [stage₁SitesOf, StepSites.all, List.filter_append, hh, List.nil_append,
      List.append_assoc]
  have hu : ((T.uncap 𝔫).all.filter fun s => !s.isSample) =
      (T.all.filter fun s => !s.isSample).map (Site.uncap 𝔫) := by
    rw [StepSites.uncap_all, List.filter_map]
    congr 1
    refine List.filter_congr fun s _ => ?_
    simp only [Function.comp_apply, Site.isSample_uncap]
  have hs : ((T.uncap 𝔫).all.filter fun s => !s.isSample).Perm
      ((cb.map Site.compact).map (Site.uncap 𝔫) ++ List.replicate nc Site.circuit) := by
    rw [hu]
    refine (hT.searches.map _).trans ?_
    rw [List.map_append, List.map_replicate]
    rfl
  have hc : ((cb.map Site.compact).map (Site.uncap 𝔫)).filterMap
      (Site.work m (uncapBits 𝔫 bb)) = cb.map fun b => (blake2sWorkOk b, 2 ^ b * m) := by
    have : ∀ l : List ℕ, (∀ b ∈ l, b ≤ 64) → ((l.map Site.compact).map (Site.uncap 𝔫)).filterMap
        (Site.work m (uncapBits 𝔫 bb)) = l.map fun b => (blake2sWorkOk b, 2 ^ b * m) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons b l ih =>
        simp only [List.map_cons, List.filterMap_cons, Site.uncap, Site.work,
          uncapBits_add bb (hl b List.mem_cons_self)]
        rw [ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')]
    exact this cb fun b hb => compact_bits_le hT hb
  have hbeep : ((List.range 𝔫).map Site.beep).filterMap (Site.work m (uncapBits 𝔫 bb)) =
      ((List.range 𝔫).map bb).map fun b => (blake2sWorkOk b, 2 ^ b * m) := by
    rw [List.filterMap_map, List.map_map]
    refine (List.filterMap_eq_map_iff_forall_eq_some.mpr fun i hi => ?_)
    simp only [Function.comp_apply, Site.work, uncapBits_of_lt bb (List.mem_range.mp hi)]
  have hcirc : (List.replicate nc Site.circuit).filterMap (Site.work m (uncapBits 𝔫 bb)) =
      List.replicate nc (circuitWorkOk, 2 ^ 10 * m) :=
    List.filterMap_replicate_of_some rfl
  rw [e]
  refine ((hs.append hO.searches).filterMap _).trans ?_
  rw [List.filterMap_append, List.filterMap_append, hc, hcirc, hbeep, searchSites,
    List.map_nil, List.nil_append, List.map_append]
  simpa only [List.append_assoc] using
    List.Perm.append_left (cb.map fun b => (blake2sWorkOk b, 2 ^ b * m)) List.perm_append_comm

/-- The lead blocks with wide caps are those with the caps of the model. -/
theorem keyUncap_leadBlocks :
    leadBlocks (𝔘).st₁.steps + (leadBlocks (𝔘).st₂.steps + leadBlocks (𝔘).st₃.steps) =
      leadBlocks (𝔏).st₁.steps + (leadBlocks (𝔏).st₂.steps + leadBlocks (𝔏).st₃.steps) := by
  rw [keyWorkChains_st₁, keyWorkChains_st₂, keyWorkChains_st₃, keyWorkChains_st₁,
    keyWorkChains_st₂, keyWorkChains_st₃, leadBlocks_map_step, leadBlocks_map_step,
    leadBlocks_map_step, leadBlocks_map_step, leadBlocks_map_step, leadBlocks_map_step]
  have hl : Site.lead ∘ Site.uncap 𝔫 = Site.lead := funext (Site.lead_uncap _)
  simp only [stage₁SitesOf, StepSites.uncap, List.map_append, List.map_map, hl]

/-- **The blocks with wide caps that are not blocks of `coin` rounds** are at most those of
`uncapBlocks` without its squeezes: the lead blocks, and a seed and `2 ^ b * m` answers for each
search of `b` bits. -/
theorem keyUncap_searchBlocks_le (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized r cb nc) :
    searchBlocks (𝔘).st₁.steps + (searchBlocks (𝔘).st₂.steps + searchBlocks (𝔘).st₃.steps) ≤
      2 * (n₀ + G.pins + r + a₁ + a₂ + a₃ + nc) + ((cb.map fun b => 1 + 2 ^ b * m).sum +
        (((List.range 𝔫).map fun i => 1 + 2 ^ bb i * m).sum + nc * (1 + 2 ^ 10 * m))) := by
  have h₁ := keyWorkChains_leadBlocks_le m bb n₀ stmt head post postO₁ postO₂ frame hO hT
  rw [← keyUncap_leadBlocks m bb n₀ stmt head post postO₁ postO₂ frame] at h₁
  have h₂ : ((workSteps (𝔘).st₁.steps).map fun s => 1 + s.2).sum +
      (((workSteps (𝔘).st₂.steps).map fun s => 1 + s.2).sum +
        ((workSteps (𝔘).st₃.steps).map fun s => 1 + s.2).sum) =
      (cb.map fun b => 1 + 2 ^ b * m).sum +
        (((List.range 𝔫).map fun i => 1 + 2 ^ bb i * m).sum + nc * (1 + 2 ^ 10 * m)) := by
    rw [← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
      ((keyUncap_sites m bb n₀ stmt head post postO₁ postO₂ frame hO hT).map _).sum_eq,
      searchSites, List.map_nil, List.nil_append, List.map_append, List.map_append,
      List.sum_append, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, List.map_map, List.map_map, List.map_map, add_assoc]
    rfl
  rw [searchBlocks_eq_sum, searchBlocks_eq_sum, searchBlocks_eq_sum, ← h₂]
  omega

end Layout

/-! ## The games with wide caps, at every opening -/

section Generic

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔫" => 2 * G.lanes₀ + 2 * G.lanes₁ + 4

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝔘" =>
  keyWorkChains G K₀ K₁ (T.uncap 𝔫) cap (uncapBits 𝔫 bb) R₀.nh stmt head hdr hdrO₁ hdrO₂
    frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔘).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔘).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔘).st₃.steps

omit [Fintype Fp] [Fintype Fq2] in
/-- **The blocks of an attempt with wide caps are at most `uncapBlocks`**: the squeezes of the
three stages and the rounds that are not squeezes. -/
theorem keyUncap_blocks_le {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc) :
    (𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤
      uncapBlocks cbits nc 𝔫 cap bb
        (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) := by
  obtain ⟨s₁, s₂, s₃⟩ := key_stage_sums (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ (p := p) hO
  have hsb := keyUncap_searchBlocks_le cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT
  rw [s₁, s₂, s₃]
  unfold uncapBlocks
  omega

/-- **Zero knowledge of the designed prover with wide caps, in the random-oracle model, for
every geometry, placement and data layout.** `keyPlainRealGame` and `keyPlainSimGame`, in which
the first tree has no salts, on the sites `T.uncap nb` with the bits `uncapBits nb bb`: every
search of `b` bits has the cap `2 ^ b * cap` (`keyUncap_st₁`). The two games give every event
probabilities that differ by at most `c * X * (A + 8 * Tt) / 2 ^ 256`,
`X = Q₁ + Q₃ + c * (Tt + M)`, for a bound `Tt ≤ 2 ^ 64` on the blocks of an attempt with these
caps (`hTt`, through `uncapBlocks`).

`key_rom_successOnly_finite_security` at this layout, with the same hypotheses on the sites `T`
of the step list (`hT`), on the opening, on the first tree without salts (`L`, `h128`, `k₀`,
`hk₀`, `hkw`, `hg`) and on the relation; the proof is that of that theorem with the blocks
counted by `keyUncap_blocks_le`. -/
theorem keyUncap_rom_successOnly_finite_security
    (L : LeafRank.LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : uncapBlocks cbits nc 𝔫 cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
        (T.uncap 𝔫) cap (uncapBits 𝔫 bb) stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO (T.uncap 𝔫)
        cap (uncapBits 𝔫 bb) stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hN := (keyUncap_blocks_le (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr
    hdrO₁ hdrO₂ frame (p := p) hO hT).trans hTt
  have hu : UInt64.size = 2 ^ 64 := rfl
  have hleaf := key_plainLeafLaw R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    Src (T.uncap 𝔫) cap (uncapBits 𝔫 bb) stmt head hdr hdrO₁ hdrO₂ frame L h128 Cm M₀ Sat x w
  have hrow := key_plainColumnGuess_holds R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
    serO Src (T.uncap 𝔫) cap (uncapBits 𝔫 bb) stmt head hdr hdrO₁ hdrO₂ frame L h128 k₀ hk₀ hkw
    hq Cm M₀ Sat x w q₁ q₃
  refine (recovery_rust_plain_rom_close_of_columnGuess (P := P) R₀.withPoints fq2 Novel.beta128 k
    h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO 𝔘
    (keyUncap_valid cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hT hO hbb hstmt hhead hhdr hhdrO₁
      hhdrO₂ hframe) Cm M₀ Sat TF (withPoints_hall R₀ hall₀) hq hser hserO hO.width
    𝔍₁ 𝔍₂ 𝔍₃ (by omega) (by omega) (by omega) hw c hleaf.1 hleaf.2 hrow hpre hpost).mono ?_
  exact plain_key_error_bound_le h128 hg hN hh₁ hh₂ hM hA c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX

/-- **One attempt of the simulator with wide caps returns no view with probability at most
`pA + (nb + cbits.length + nc) / 2 ^ cap`**, for a bound `pA` on the failure of an attempt
without searches (`hA`). The second term is for the caps: each of the `nb` searches of the
opening, the `cbits.length` searches of the compact proof and the `nc` searches of the circuit
transcript rejects all its answers with probability at most `2 ^ (-cap)`
(`search_overflow_prob_le`).

`key_sim_attempt_fail_prob_le` at the layout with wide caps. It needs no bound on the bits of a
search of the compact proof beyond the `64` that `hT` gives. -/
theorem keyUncap_sim_attempt_fail_prob_le (x : Stmt) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc) (hbb : ∀ i, bb i ≤ 64)
    {pA : ℝ≥0∞} (hA : romFailProb (P := P) ℰ Why D piv x ≤ pA) :
    ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔘).st₁.steps (𝔘).st₂.steps
          (𝔘).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pA + ((𝔫 + cbits.length + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹ := by
  obtain ⟨s₁, s₂, s₃⟩ := key_stage_sums (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ (p := p) hO
  obtain ⟨c₁, c₂, c₃⟩ :=
    keyUncap_coinCount cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT.rounds
  have hov := search_overflow_prob_le (𝔘).st₁.steps (𝔘).st₂.steps (𝔘).st₃.steps [] nc cap
    (cbits ++ (List.range 𝔫).map bb) (fun b hb => absurd hb List.not_mem_nil)
    (fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · exact compact_bits_le hT hb
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
        exact hbb i)
    (keyUncap_sites cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT)
  rw [List.length_nil, Nat.cast_zero, zero_mul, zero_add, List.length_append, List.length_map,
    List.length_range] at hov
  refine (recovery_work_sim_fail_prob_le (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔘).st₁.steps (𝔘).st₂.steps (𝔘).st₃.steps _ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x
    (c₁.trans s₁.symm) (c₂.trans s₂.symm) (c₃.trans s₃.symm) le_rfl le_rfl le_rfl).trans
    (add_le_add ?_ ((add_assoc _ _ _).symm.trans_le (hov.trans_eq ?_)))
  · rw [sqSimView₃_none_prob]
    exact hA
  · -- The counts of the searches in another order; `congr` would unfold them.
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹) (by omega)

end Generic

end Recovery

end PQZcash.Hinoki.ZK
