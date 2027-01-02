module

public import PQZcash.Hinoki.ZK.PointKeysRomSpare

@[expose] public section

/-!
# The key switch authorization with the digest handed to the ring switch

The prover of the Rust takes the digest of the reduction transcript after its last message and
nonce, drops that transcript, and absorbs the digest in the ring-switch transcript after its
header strings (`pcs/mod.rs:406-407`, `:422` at common `2e9acf38a`; `digest` is
`transcript/mod.rs:88`, a finalize of the state that feeds nothing). The games of
`PointKeysRomSpare.lean` have no round that asks for that digest: the header of their
ring-switch chain is a function of the messages and the blocks before the chain, and no block
was the digest.

This file gives the games with spare blocks their instance for it, at the profile with the
flag `Profile.pointwise`:

* `keySwitchKeyPointDigestSites`: the sites `keySwitchKeyPointContextSites` with one more site,
  `Site.digest`, at the end of the reduction chain. Its round asks `Transcript.digestQuery` of
  the reduction chain (`WStage.queryC_digest`), and its block is a block of the game that no
  coin of the designed prover reads. The header `hdr .ringSwitch` of the statements reads the
  blocks before the ring-switch chain, of which this block is the last.
* `spareAt [354, 546]`: two spare blocks, one after round `354` of the step list, the last
  round of the circuit and of the reduction transcript (`keySwitchKeyPointDigest_before`), and
  one after the last round, for the context sample. The game then has `549` blocks before the
  groups of the opening.
* `keySwitchKeyPointDigest_last` (from `keySwitchKeyPointDigest_digAt` and
  `rustWorkChains_chainOf_ne_reduction`): in the layout `keyFirstChains` of these sites a digest
  round of the first stage is a step of the reduction chain, and no later step of the first
  stage is in that chain.
* `keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security`: zero knowledge at this
  record, the entries `rustRowsOpeningEntries` and one attempt, within `1 / 2 ^ 152`, the number
  of `keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security`.

## The entry that the model adds and the Rust does not

For the chain a digest round is a `coin` step as any other (`WorkChains.lean`, "The digest
round and the chain"): after its block the reduction chain of the model holds one more entry,
`.sampled` of the 32 bytes of the digest. The Rust adds nothing and drops the transcript. No
query of the games hashes that entry: the digest round is the last step of the reduction
chain, every later step of the first stage is in the ring-switch chain or in the opening chain,
and the rounds after the second commitment are in the opening chain
(`rustWorkChains`, `last`). So every query of the games is one that the Rust makes at this
place, and the state of the reduction chain after it is a state that the Rust does not have.

## What is by definition and what is compared

That the spare block after round `354` is the block of the new site is by the order of the
two lists, as for the context sample (`KeySwitchContext.lean`): the sites read the blocks of
the first stage in order, the decoder reads the first block of each round, and
`keySwitchKeyPointDigest_before` counts `355` blocks of streams in the sites before the new
one. No lemma says that the header of a game reads the block: `hdr` is a parameter.

## What is not claimed

That the prover of the Rust is the prover of these games. The differences that are left are
listed at the theorem. Nothing on completeness or soundness.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **No step from the first step of the ring-switch chain on is in the reduction chain**, in
the layout of the five chains. So a round that ends the reduction chain is its last. -/
theorem rustWorkChains_chainOf_ne_reduction (sW sC sR sS sO : List (WStep Block))
    (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8)) (len₁ bits₁ blk₁ : ℕ → ℕ) (st₂ st₃ : WStage) {i : ℕ}
    (hi : sW.length + sC.length + sR.length ≤ i) :
    (rustWorkChains sW sC sR sS sO stmt head post postO₁ postO₂ frame len₁ bits₁ blk₁ st₂
      st₃).chainOf i ≠ .fp64Reduction := by
  simp only [rustWorkChains]
  split_ifs <;> first | omega | exact Context.noConfusion

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## Where the digest round is -/

/-- A list of sites whose only digest round is the site after the sites `A` has its digest
round with as many steps left as there are sites after `A`. -/
theorem digAt_append_digest {A B : List Site} (hA : ∀ s ∈ A, s.dig = false)
    (hB : ∀ s ∈ B, s.dig = false) {t : ℕ} (h : digAt (A ++ .digest :: B) t = true) :
    (A ++ .digest :: B).length - t = A.length := by
  unfold digAt at h
  cases hs : (A ++ .digest :: B)[(A ++ .digest :: B).length - t]? with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    have hd : s.dig = true := h
    rcases Nat.lt_trichotomy ((A ++ .digest :: B).length - t) A.length with hlt | heq | hgt
    · rw [List.getElem?_append_left hlt] at hs
      rw [hA s (List.mem_of_getElem? hs)] at hd
      cases hd
    · exact heq
    · rw [List.getElem?_append_right hgt.le] at hs
      obtain ⟨k, hk⟩ : ∃ k, (A ++ .digest :: B).length - t - A.length = k + 1 :=
        ⟨(A ++ .digest :: B).length - t - A.length - 1, by omega⟩
      rw [hk, List.getElem?_cons_succ] at hs
      rw [hB s (List.mem_of_getElem? hs)] at hd
      cases hd

/-! ## The sites -/

/-- **The sites of the step list of the key switch authorization with the flag, the digest
handed to the ring switch and the context sample**: `keySwitchKeyPointUpperSites` with a digest
round at the end of the reduction chain and a sample of 32 bytes at the end of the ring-switch
chain. The Rust takes the digest there (`pcs/mod.rs:406` at common `2e9acf38a`). A table of the
model: that a run of the Rust has these sites in this order is compared on captures alone. -/
def keySwitchKeyPointDigestSites : StepSites where
  circuit := keySwitchKeyPointUpperSites.circuit
  reduction := keySwitchKeyPointUpperSites.reduction ++ [.digest]
  ringSwitch := keySwitchKeyPointUpperSites.ringSwitch ++ [.sample 32]

/-- The sites before the digest round have `355` blocks of streams: those of the circuit
transcript and of the reduction transcript. So the block of the digest round is block `355` of
the blocks of streams of the step list, counted from `0`, the one after round `354`. -/
theorem keySwitchKeyPointDigest_before :
    (keySwitchKeyPointUpperSites.circuit ++ keySwitchKeyPointUpperSites.reduction).countP
      Site.isSample = 355 := by
  decide +kernel

/-- The sites of the step list with the flag have no digest round. -/
theorem keySwitchKeyPointUpperSites_dig : ∀ s ∈ keySwitchKeyPointUpperSites.all, s.dig = false := by
  have h : keySwitchKeyPointUpperSites.all.all (fun s => !s.dig) = true := by decide +kernel
  exact fun s hs => by simpa using List.all_eq_true.mp h s hs

/-- **With a spare block after round `354` and one after the last round, the step list of the
key switch authorization with the flag has `549` blocks of streams**: one for each of its `547`
rounds at `upperCnt` and the two spare blocks. -/
theorem keySwitchPointDigest_roundBlocks : roundBlocks 128 (spareAt [354, 546]) 547 = 549 :=
  roundBlocks_spareAt [354, 546] 547 (by decide) (by decide)

/-- **The sizes of the sites `keySwitchKeyPointDigestSites`**: every site is good, the blocks
of streams are `549`, the `547` of `keySwitchKeyPointUpperSites`, the digest and the context
sample, and the searches are those of `keySwitchKeyPointUpperSites_sized`. -/
theorem keySwitchKeyPointDigestSites_sized :
    keySwitchKeyPointDigestSites.Sized 549 keySwitchKeyPointCompactBits 34 where
  good := by
    intro s hs
    simp only [StepSites.all, keySwitchKeyPointDigestSites, List.mem_append,
      List.mem_singleton] at hs
    have hg := (keySwitchKeyPointUpperSites_sized 0).good
    simp only [StepSites.all, List.mem_append] at hg
    rcases hs with (hs | hs | rfl) | hs | rfl
    · exact hg s (Or.inl (Or.inl hs))
    · exact hg s (Or.inl (Or.inr hs))
    · rfl
    · exact hg s (Or.inr hs)
    · rfl
  rounds := by
    have h := (keySwitchKeyPointUpperSites_sized 0).rounds
    rw [keySwitchKey_atPoint_upper_nRounds] at h
    simp only [StepSites.all, List.countP_append] at h
    simp only [StepSites.all, keySwitchKeyPointDigestSites, List.countP_append,
      List.countP_singleton, Site.isSample, ↓reduceIte]
    omega
  searches := by
    have h := (keySwitchKeyPointUpperSites_sized 0).searches
    simp only [StepSites.all, List.filter_append] at h
    have h₁ : ([Site.digest].filter fun s => !s.isSample) = [] := rfl
    have h₂ : ([Site.sample 32].filter fun s => !s.isSample) = [] := rfl
    simp only [StepSites.all, keySwitchKeyPointDigestSites, List.filter_append, h₁, h₂,
      List.append_nil]
    exact h

/-- **The only digest round of the first stage at the sites `keySwitchKeyPointDigestSites` is
the last step of the reduction chain**: with `t` steps of the first stage left at a digest
round, the steps before it are those of the header, of the circuit chain and of the reduction
chain of `keySwitchKeyPointUpperSites`, so the step is the one before the first step of the
ring-switch chain (`rustWorkChains`, `start`). With `rustWorkChains_chainOf_ne_reduction`, no
step after a digest round is in the reduction chain. -/
theorem keySwitchKeyPointDigest_digAt (K₀ K₁ n₀ : ℕ) {t : ℕ}
    (h : digAt (stage₁SitesOf Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites n₀) t =
      true) :
    (stage₁SitesOf Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites n₀).length - t =
      (headerSitesOf Geometry.keySwitch.pins n₀).length +
        keySwitchKeyPointUpperSites.circuit.length +
        keySwitchKeyPointUpperSites.reduction.length := by
  have hU := keySwitchKeyPointUpperSites_dig
  simp only [StepSites.all, List.mem_append] at hU
  have e : stage₁SitesOf Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites n₀ =
      (headerSitesOf Geometry.keySwitch.pins n₀ ++ keySwitchKeyPointUpperSites.circuit ++
          keySwitchKeyPointUpperSites.reduction) ++
        .digest :: (keySwitchKeyPointUpperSites.ringSwitch ++ [.sample 32] ++
          openSites₁ Geometry.keySwitch K₀ K₁) := by
    simp only [stage₁SitesOf, keySwitchKeyPointDigestSites, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [e] at h ⊢
  have hA : ∀ s ∈ headerSitesOf Geometry.keySwitch.pins n₀ ++
      keySwitchKeyPointUpperSites.circuit ++ keySwitchKeyPointUpperSites.reduction,
      s.dig = false := by
    intro s hs
    simp only [headerSitesOf, List.mem_append, List.mem_replicate] at hs
    rcases hs with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | hs) | hs
    · rfl
    · rfl
    · exact hU s (Or.inl (Or.inl hs))
    · exact hU s (Or.inl (Or.inr hs))
  have hB : ∀ s ∈ keySwitchKeyPointUpperSites.ringSwitch ++ [.sample 32] ++
      openSites₁ Geometry.keySwitch K₀ K₁, s.dig = false := by
    intro s hs
    rw [List.append_assoc, List.mem_append] at hs
    rcases hs with hs | hs
    · exact hU s (Or.inr hs)
    · have := stage₁SitesOf_dig Geometry.keySwitch K₀ K₁ 0 (T := ⟨[], [], [.sample 32]⟩)
        (fun s hs => by
          simp only [StepSites.all, List.nil_append, List.mem_singleton] at hs
          rw [hs]
          rfl) s
      exact this (by
        simp only [stage₁SitesOf, headerSitesOf, List.replicate_zero, List.nil_append,
          List.append_nil, List.mem_append] at hs ⊢
        tauto)
  rw [digAt_append_digest hA hB h, List.length_append, List.length_append]

/-- **In the layout of the games at the sites `keySwitchKeyPointDigestSites`, a digest round of
the first stage is in the reduction chain and is its last step**: with `t` steps of the first
stage left at a digest round, the step `steps.length - t` is in the chain `.fp64Reduction`, and
no later step is. So the entry that the round adds to the chain after its block is in no
query. For every cap, bits, headers and framers. -/
theorem keySwitchKeyPointDigest_last (K₀ K₁ m : ℕ) (bb : ℕ → ℕ) (n₀ : ℕ)
    (stmt head : List (List UInt8))
    (post : Context → List (List UInt8) → List Block → List (List UInt8))
    (postO₁ postO₂ : List (List UInt8) → List Block → List (List UInt8)) (f₁ f₂ f₃ : Framer)
    {t : ℕ}
    (h : (keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀ stmt head
      post postO₁ postO₂ f₁ f₂ f₃).st₁.dig t = true) :
    (keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀ stmt head post
        postO₁ postO₂ f₁ f₂ f₃).chainOf
          ((keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀ stmt
            head post postO₁ postO₂ f₁ f₂ f₃).st₁.steps.length - t) = .fp64Reduction ∧
      ∀ i, (keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀ stmt
          head post postO₁ postO₂ f₁ f₂ f₃).st₁.steps.length - t < i →
        (keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀ stmt head
          post postO₁ postO₂ f₁ f₂ f₃).chainOf i ≠ .fp64Reduction := by
  have hd : digAt (stage₁SitesOf Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites n₀) t =
      true := h
  have hlen := keySwitchKeyPointDigest_digAt K₀ K₁ n₀ hd
  have hsteps : (keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀
      stmt head post postO₁ postO₂ f₁ f₂ f₃).st₁.steps.length =
        (stage₁SitesOf Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites n₀).length := by
    have e : (keyFirstChains Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites m bb n₀ stmt
        head post postO₁ postO₂ f₁ f₂ f₃).st₁.steps =
          (stage₁SitesOf Geometry.keySwitch K₀ K₁ keySwitchKeyPointDigestSites n₀).map
            (Site.step m bb) := keyWorkChains_st₁ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [e, List.length_map]
  have hred : keySwitchKeyPointDigestSites.reduction.length =
      keySwitchKeyPointUpperSites.reduction.length + 1 := by
    simp only [keySwitchKeyPointDigestSites, List.length_append, List.length_singleton]
  have hcirc : keySwitchKeyPointDigestSites.circuit = keySwitchKeyPointUpperSites.circuit := rfl
  rw [hsteps, hlen]
  constructor
  · simp only [keyFirstChains, WorkChainLayout.atFirst, WorkChainLayout.withFrames,
      keyWorkChains, WorkChainLayout.withDig₁, rustWorkChains, List.length_map, hred, hcirc]
    split_ifs <;> first | rfl | omega
  · intro i hi
    simp only [keyFirstChains, WorkChainLayout.atFirst, WorkChainLayout.withFrames,
      keyWorkChains, WorkChainLayout.withDig₁]
    exact rustWorkChains_chainOf_ne_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by
      rw [List.length_map, List.length_map, List.length_map, hred, hcirc]
      omega)

/-! ## The statement -/

section KeySwitchKeyPoint

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits).atPoint PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
/-- **Zero knowledge at the profile of the key switch authorization with the layers checked at
one point, in the order of the Rust with the digest of the reduction transcript handed to the
ring switch, the context sample and the first opening absorbing its rows alone: within
`1 / 2 ^ 152`, for one attempt.** It is
`keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security` at the sites
`keySwitchKeyPointDigestSites`, the spare blocks `spareAt [354, 546]`, the entries
`rustRowsOpeningEntries` and one attempt. The games are those of
`keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security` with one more round at
the end of the reduction chain, which asks the digest of that chain
(`Transcript.digestQuery`, by `WStage.queryC_digest`) and whose block no coin reads; the header
`hdr .ringSwitch` reads the blocks before the ring-switch chain, of which it is the last. The
blocks of streams are `549` where that statement has `548`, so `hn` asks
`R₀.nh + 549 ≤ 2 ^ 16`. The bound and the other hypotheses are those of that statement.

**The digest handed to the ring switch is not a difference of the queries at this statement**:
the games ask it where the Rust does. The differences from the key switch authorization of
the Rust at `2e9acf38a` that are left, by reading both sources and not by a theorem, are four:
Fp64 sampling; prime sampling; the absorbs that are not messages (the headers, the framers and
the serialisations are parameters); and the search caps, which are of the model alone. The
two evaluations of the product trees at the point are no longer among them: the games publish
and hash the weight of the last node times their record (`Decoder.sendMap`,
`RecoveryRom.lean`; `Decoder.shown_evals`), the pair `(u, v)` that the Rust sends, where they
published and hashed the record. After the digest round the reduction chain
of the model holds one `.sampled` entry that the transcript of the Rust lacks (the module
docstring), which no later query reads (`keySwitchKeyPointDigest_last`).

Not claimed: what `keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security` does
not claim. That a header of the Rust is `hdr` at the digest is no theorem: `hdr` is a
parameter, and a statement for every `hdr` covers the one that absorbs the 32 bytes of the
last block before the ring-switch chain. The layout replay at the instance
`first-upper-point-rows-digest` of `scripts/hinoki_layout_shape.lean` compares these games
without the context sample with captures of `2e9acf38a`, by kind and length. -/
theorem keySwitchKey_atPoint_rustRowsDigest_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 549 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyPointFirstUpperSpareProfileRealGameChk (spareAt [354, 546])
        keySwitchKeyPointDigestSites rustRowsOpeningEntries slackBits R₀ fq2 Why coord basis dual
        rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
        hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre post)
      (keySwitchKeyPointFirstUpperSpareProfileSimGameChk (Wit := Wit) (spareAt [354, 546])
        keySwitchKeyPointDigestSites rustRowsOpeningEntries slackBits R₀ fq2 Why coord basis dual
        rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
        hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (1 / 2 ^ 152) := by
  have hT : keySwitchKeyPointDigestSites.Sized (roundBlocks 128 (spareAt [354, 546]) 547)
      keySwitchKeyPointCompactBits 34 := by
    rw [keySwitchPointDigest_roundBlocks]
    exact keySwitchKeyPointDigestSites_sized
  have hn' : R₀.nh + roundBlocks 128 (spareAt [354, 546]) 547 ≤ 2 ^ 16 := by
    rw [keySwitchPointDigest_roundBlocks]
    exact hn
  apply keySwitchKey_atPoint_firstUpperSpare_profile_rom_chk_finite_security (spareAt [354, 546])
    keySwitchKeyPointDigestSites rustRowsOpeningEntries
    WorkChainLayout.short_rustRowsOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case D => exact D
  case hslot => exact hslot
  case hpos => exact hpos
  case hwidth => exact hwidth
  case hlen => exact hlen
  case hlimb => exact hlimb
  case hshape => exact hshape
  case hread => exact hread
  case hcirc => exact hcirc
  case hrel => exact hrel
  case hall₀ => exact hall₀
  case hser => exact hser
  case hserO => exact hserO
  case hT => exact hT
  case hn => exact hn'
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hc => norm_num

end KeySwitchKeyPoint

end Recovery

end PQZcash.Hinoki.ZK
