module

public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedFirstUpper
public import PQZcash.Hinoki.ZK.TranscriptScriptSegment

@[expose] public section

/-!
# The circuit chain of an attempt at key switch authorization, as the run of a script

`ZK/TranscriptScriptChain.lean` states a step of a chain of the model as one operation of
`Transcript`, for blocks that are `WStage.Answered` and a chain at the start of the step.
`ZK/TranscriptScriptSegment.lean` composes the steps of a segment. This file derives the
hypotheses of both from a successful run of the model attempt of the games at key switch
authorization in the order of the Rust (`keySwitchKeyFirstUpperEncAttempt`, the attempt of
`keySwitchKeyFirstUpperEncProfileRealGameChk`), on one table.

## What is here

* `Chain.round`, `Chain.ended`: the blocks of a `Chain` are the answers of the table to the
  queries of the prover, the stop rule does not hold before a block, and the chain ends at
  its budget or at the stop rule.
* `keySwitchKeyFirstUpperEncAttempt_first`: the first stage of the attempt, read off its
  definition: the prover asks the query `q₁` of the layout `keyFirstChains` at its messages,
  which are the messages of its view; the stop rule is `stopWithAt` at the rounds `firstAt`,
  and the attempt goes on after the stage if `stageOkAt` and the stop rule without searches
  does not hold.
* `keyFirstChains_segment_run`: `WorkChainLayout.segment_run` for the circuit chain of the
  layout `keyFirstChains` of any geometry and sites.
* **`keySwitchKeyFirstUpperEncAttempt_circuit_script`**: on every table on which the attempt
  runs its three stages (`Steps`), for every first part `t` of the sites of the circuit
  chain that is a segment: the script of `t`, run on that table from the transcript of the
  circuit chain with its header, does not fail, and its transcript has the steps that the
  blocks of the first stage give the chain over `t`. The searches of the script have the cap
  of the model and the test of the circuit proof (`circuitWorkOk`).
* `keySwitchKeyUpperSites_circuit_seg`, `keySwitchKeyUpperSites_pallas_seg`: all `119` sites
  of the circuit chain of the key switch authorization are a segment, and so are its first
  `53`, the sites of the Pallas stage.

## What is not claimed

* Nothing about a byte prover or the Rust. The script is run at the messages of the framer
  of the layout, at the messages of the model prover; that these are the strings the Rust
  absorbs is not stated, and neither is that the header of the chain is the Rust's.
* Nothing about a table on which the attempt does not run its three stages: a search at the
  cap of the model, or a stage that ends out of order.
* The layout is assumed valid (`keyFirstChains_valid` gives it for short framers and
  headers).
* The other chains and stages are not covered.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Release
open PQZcash.Hinoki.ZK.Recovery PQZcash.Fields PQZcash.Hinoki.ZK.Schedule
  PQZcash.Hinoki.ZK.LayoutS PQZcash.Hinoki.ZK.Disclosures PQZcash.Hinoki.ZK.Interactive
  PQZcash.Hinoki.ZK.CompactS PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.RustDecoder
  PQZcash.Hinoki.ZK.Recovery.FinalInstance CompElliptic.Fields.Pasta
  PQZcash.Hinoki.ZK.GoodProb PQZcash.Hinoki.ZK.NovelCoins PQZcash.Hinoki.ZK.RelationModel
open scoped ENNReal

/-! ## The blocks of a chain -/

/-- **The blocks of a chain are the answers of the table.** Before each block the stop rule
does not hold, and the block is the answer of the table to the query of the prover at the
blocks before it. -/
theorem Chain.round {O : blake2s.Tables} {next : List Block → Context × List UInt8}
    {stop : List Block → Bool} {n : ℕ} {pre bs : List Block} (h : Chain O next stop n pre bs) :
    ∀ i (hi : i < bs.length), stop (pre ++ bs.take i) = false ∧
      bs[i] = O .transcript (next (pre ++ bs.take i)) := by
  induction h with
  | limit pre => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | halted _ => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | @query n pre bs b hs hb _ ih =>
    intro i hi
    rcases i with _ | i
    · rw [List.take_zero, List.append_nil]
      exact ⟨hs, hb.symm⟩
    · have h' := ih i (Nat.lt_of_succ_lt_succ hi)
      rw [List.append_assoc, List.singleton_append] at h'
      exact h'

/-- A chain ends at its budget or at the stop rule. -/
theorem Chain.ended {O : blake2s.Tables} {next : List Block → Context × List UInt8}
    {stop : List Block → Bool} {n : ℕ} {pre bs : List Block} (h : Chain O next stop n pre bs) :
    bs.length = n ∨ stop (pre ++ bs) = true := by
  induction h with
  | limit pre => exact Or.inl rfl
  | halted hs => exact Or.inr (by rw [List.append_nil]; exact hs)
  | @query n pre bs b _ _ _ ih =>
    rcases ih with h' | h'
    · exact Or.inl (by rw [List.length_cons, h'])
    · exact Or.inr (by rw [List.append_assoc, List.singleton_append] at h'; exact h')

/-! ## The circuit chain of the layout `keyFirstChains` -/

/-- **A first part of the circuit chain of `keyFirstChains`, as the run of its script**:
`WorkChainLayout.segment_run` at the circuit chain, whose steps are those of the sites
`T.circuit` after the header samples, for any geometry, caps and sites. -/
theorem keyFirstChains_segment_run {G : Geometry} {K₀ K₁ : ℕ} {T : StepSites} {m : ℕ}
    {bb : ℕ → ℕ} {n₀ : ℕ} {stmt head : List (List UInt8)}
    {hdr : Context → List (List UInt8) → List Block → List (List UInt8)}
    {hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8)} {f₁ f₂ f₃ : Framer}
    (hL : (keyFirstChains G K₀ K₁ T m bb n₀ stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃).Valid)
    (msg : List Block → List UInt8) (root : Digest) (O : blake2s.Tables) {b : List Block}
    {t u : List Site} (hT : T.circuit = t ++ u) (hseg : Seg t)
    (h : ∀ i (hi : i < b.length), b[i] = O .transcript
      ((keyFirstChains G K₀ K₁ T m bb n₀ stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃).q₁ root
        (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i)))
    (hdead : (wrun (keyFirstChains G K₀ K₁ T m bb n₀ stmt head hdr hdrO₁ hdrO₂ f₁ f₂
      f₃).st₁.steps b).dead = false)
    (hend : (wrun (keyFirstChains G K₀ K₁ T m bb n₀ stmt head hdr hdrO₁ hdrO₂ f₁ f₂
        f₃).st₁.steps b).todo.length ≤
      (u ++ T.reduction ++ T.ringSwitch ++ openSites₁ G K₀ K₁).length) :
    let L := keyFirstChains G K₀ K₁ T m bb n₀ stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    let s := u ++ T.reduction ++ T.ringSwitch ++ openSites₁ G K₀ K₁
    let H0 := absorbs (L.pre₁ .circuitProof (msgsFrom msg [] b) b) ++
      .absorbed root.toList :: absorbs (L.post₁ .circuitProof (msgsFrom msg [] b) b)
    ∃ r r' o H', r ≤ b.length ∧
      wrun L.st₁.steps (b.take r) = ⟨(t ++ s).map (Site.step m bb), none, false, r⟩ ∧
      (segScript (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b) (2 ^ 10 * m) t
          r).runAt O ⟨.circuitProof, H0⟩ = some ((r', o), ⟨.circuitProof, H0 ++ H'⟩) ∧
      crunH L.st₁.len L.st₁.blk L.circ₁ (L.gate .circuitProof) L.st₁.steps
          (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b) (b.take r') =
        (⟨s.map (Site.step m bb), none, false, r'⟩, H') := by
  intro L s H0
  have e : stage₁SitesOf G K₀ K₁ T n₀ = headerSitesOf G.pins n₀ ++ t ++ s := by
    simp only [stage₁SitesOf, hT, s, List.append_assoc]
  have hsteps : L.st₁.steps = (headerSitesOf G.pins n₀ ++ t ++ s).map (Site.step m bb) :=
    (keyWorkChains_st₁ G K₀ K₁ T m bb n₀ stmt head hdr hdrO₁ hdrO₂ fun a => [a]).trans
      (congrArg (List.map (Site.step m bb)) e)
  have hlen : L.st₁.len = lenAt (headerSitesOf G.pins n₀ ++ t ++ s) :=
    congrArg lenAt e
  have hblk : L.st₁.blk = blkAt (headerSitesOf G.pins n₀ ++ t ++ s) :=
    congrArg blkAt e
  have hstart : L.start .circuitProof = (headerSitesOf G.pins n₀).length :=
    List.length_map _
  have hcof : ∀ i, (headerSitesOf G.pins n₀).length ≤ i →
      i < (headerSitesOf G.pins n₀).length + t.length → L.chainOf i = .circuitProof := by
    intro i h1 h2
    have h1' : ¬ i < (headerSitesOf G.pins n₀).length := by omega
    have h2' : i < (headerSitesOf G.pins n₀).length + T.circuit.length := by
      rw [hT, List.length_append]
      omega
    simp only [L, keyFirstChains, WorkChainLayout.atFirst, WorkChainLayout.withFrames,
      keyWorkChains, WorkChainLayout.withDig₁, rustWorkChains, List.length_map, h1', h2',
      ↓reduceIte]
  exact WorkChainLayout.segment_run hL msg root .circuitProof O hsteps hlen hblk hstart hcof
    (decide_eq_true rfl) hseg h hdead hend

/-! ## The sites of the circuit chain at key switch authorization -/

/-- **All `119` sites of the circuit chain of the key switch authorization are a segment**:
searches of the circuit transcript, samples of at most 32 bytes, and samples of 64 bytes
with their second block. So `Seg.run` covers every step of this chain of the model. -/
theorem keySwitchKeyUpperSites_circuit_seg : Seg keySwitchKeyUpperSites.circuit :=
  seg_of_segOk (by decide +kernel)

/-- The sites of the Pallas stage at key switch authorization: the first `53` sites of the
circuit chain: the search and the 64-byte samples that batch the Pallas equations (sites 0
to 22, `labelSites .headerWork`), the 11 rounds of the gate sumcheck, and the three samples
after it with their two searches. -/
def keySwitchPallasSites : List Site := keySwitchKeyUpperSites.circuit.take 53

/-- The sites of the Pallas stage are a segment. -/
theorem keySwitchKeyUpperSites_pallas_seg : Seg keySwitchPallasSites :=
  seg_of_segOk (by decide +kernel)

/-- The sites of the circuit chain are those of the Pallas stage and `66` more. -/
theorem keySwitchKeyUpperSites_circuit_split :
    keySwitchKeyUpperSites.circuit =
      keySwitchPallasSites ++ keySwitchKeyUpperSites.circuit.drop 53 :=
  (List.take_append_drop 53 _).symm

/-- The reduction chain of the key switch authorization has a sample. -/
theorem keySwitchKeyUpperSites_reduction_sample :
    0 < keySwitchKeyUpperSites.reduction.countP Site.isSample := by decide +kernel

/-- **The squeezes of the first stage of a coded decoder with sampled binding points**: the
header samples of the base reading, the binding points, the samples of the step list at the
numbers `cnt`, and the `a₁` squeezes of the opening before the second commitment. Stated
for every geometry and profile, so that the sum is not evaluated. -/
theorem codedDecoder_stage₁_sum {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
    (R₀ : HeaderReading Stmt HC Hd header G) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ)
    (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂) (cnt : CoinCode → ℕ)
    (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c) (p : Profile)
    {k' a₁ a₂ a₃ : ℕ} (hO : OpenSized G K₀ K₁ k' a₁ a₂ a₃) :
    (stage₁ G K₀ K₁ (R₀.withPoints.nh +
      (codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec
        p).np)).sum =
      R₀.nh + G.pins + nRounds (kind p) cnt (schedule p) + a₁ :=
  hO.sum₁ _

section Attempt

variable (enc : PlainOpening → List Transcript.Entry)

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
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS]

local notation "𝔄" => keySwitchKeyFirstUpperEncAttempt enc slackBits R₀ fq2 Why coord basis dual
  rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
  hdrO₁ hdrO₂ f₁ f₂ f₃

local notation "𝔏" => keyFirstChains Geometry.keySwitch 128 128 keySwitchKeyUpperSites 128
  keySwitchBits R₀.nh stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃

set_option quotPrecheck false in
local notation "𝔫" => (stage₁ Geometry.keySwitch 128 128 (R₀.withPoints.nh +
  (codedDecoder (Fp := PallasBaseField) R₀.withPoints Novel.beta128 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le upperCnt (upperDec fq2)
    (Profile.keySwitchKey slackBits)).np)).sum

/-- **The first stage of the attempt, read off its definition.** There are messages `msg` of
the prover, a number `K` of blocks for the searches and a stop rule `stop₀` without
searches such that: the prover asks, at each round of the first stage, the query `q₁` of
the layout `keyFirstChains` at its messages so far; the messages of the first stage of its
view are these messages; the stage has `n + K` blocks, where `n` is the number of squeezes
of the first stage of the decoder; the stop rule is `stopWithAt` at the rounds `firstAt`;
and the attempt goes on after the stage if it ended in order (`stageOkAt`) and `stop₀` does
not hold at its coins. Every part is the definition of the attempt unfolded. The number `n`
is not evaluated here: its rules are unfolded by name. -/
theorem keySwitchKeyFirstUpperEncAttempt_first (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    ∃ (msg : (𝔄 Satisfies x w).Ω → List Block → List UInt8) (n K : ℕ)
      (stop₀ : (𝔄 Satisfies x w).Ω → List Block → Bool),
      (∀ ω root (bs : List Block), (𝔄 Satisfies x w).P.next₁ ω root bs =
        (𝔏).q₁ root (msgsFrom (msg ω) [] bs ++ [msg ω bs]) bs) ∧
      (∀ ω (b₁ b₂ b₃ : List Block),
        ((𝔄 Satisfies x w).P.view ω b₁ b₂ b₃).msgs₁ = msgsFrom (msg ω) [] b₁) ∧
      (𝔄 Satisfies x w).S.N₁ = n + K ∧
      (∀ ω (bs : List Block), (𝔄 Satisfies x w).S.stop₁ ω bs =
        stopWithAt (firstAt (𝔏).st₁.steps) (𝔏).st₁.steps n K (stop₀ ω) bs) ∧
      (∀ ω (b : List Block), (𝔄 Satisfies x w).S.go₁ ω b =
        (stageOkAt (firstAt (𝔏).st₁.steps) (𝔏).st₁.steps n K b &&
          !stop₀ ω (coinsOf (𝔏).st₁.steps b))) ∧ n = 𝔫 := by
  refine ⟨_, _, _, _, fun _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  unfold sqRulesChk₃ loopRules
  dsimp only

/-- **The circuit chain of a successful attempt at key switch authorization is the run of a
script.** On every table `O` on which the model attempt of the games in the order of the
Rust runs its three stages (`Steps`), and for every first part `t` of the sites of the
circuit chain that is a segment, with the rest `u`: there are rounds `r` and `r'` of the
first stage such that the schedule is at the start of the circuit chain after `r` blocks,
and the script of `t`, run on `O` from the transcript of the circuit chain with its header,
returns `r'` and values, and its transcript is the header with the steps that the first
`r'` blocks of the first stage give the circuit chain, whose schedule is then at the start
of `u`. The searches of the script have the test of the circuit proof and the cap
`2 ^ 10 * 128` of the model.

`ms` are the messages of the first stage of the view of the attempt and `root` its first
root; the header is the one the layout gives the circuit chain at them, and the script
absorbs what the framer of the layout gives at each round. Nothing says that these are the
strings of the Rust. The layout is assumed valid. -/
theorem keySwitchKeyFirstUpperEncAttempt_circuit_script (hL : (𝔏).Valid)
    (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) {t u : List Site}
    (hT : keySwitchKeyUpperSites.circuit = t ++ u) (hseg : Seg t) {O : blake2s.Tables}
    {ω : (𝔄 Satisfies x w).Ω} {s : Fin (0 + 2 ^ 13) → Digest} {b₁ b₂ b₃ : List Block}
    (h : Steps (𝔄 Satisfies x w).P (𝔄 Satisfies x w).S (𝔄 Satisfies x w).good O ω s b₁ b₂ b₃)
    {ms : List (List UInt8)} (hms : ms = ((𝔄 Satisfies x w).P.view ω b₁ b₂ b₃).msgs₁)
    {root : Digest} (hroot : root = treeRoot (firstTree (𝔄 Satisfies x w).P O ω)) :
    ∃ r r' o H', r ≤ b₁.length ∧
      wrun (𝔏).st₁.steps (b₁.take r) =
        ⟨(t ++ (u ++ keySwitchKeyUpperSites.reduction ++ keySwitchKeyUpperSites.ringSwitch ++
          openSites₁ Geometry.keySwitch 128 128)).map (Site.step 128 keySwitchBits), none,
          false, r⟩ ∧
      (segScript (frameAt (𝔏).frame₁ (𝔏).st₁.steps ms b₁) (2 ^ 10 * 128) t r).runAt O
          ⟨.circuitProof, absorbs ((𝔏).pre₁ .circuitProof ms b₁) ++
            .absorbed root.toList :: absorbs ((𝔏).post₁ .circuitProof ms b₁)⟩ =
        some ((r', o), ⟨.circuitProof, (absorbs ((𝔏).pre₁ .circuitProof ms b₁) ++
            .absorbed root.toList :: absorbs ((𝔏).post₁ .circuitProof ms b₁)) ++ H'⟩) ∧
      crunH (𝔏).st₁.len (𝔏).st₁.blk (𝔏).circ₁ ((𝔏).gate .circuitProof) (𝔏).st₁.steps
          (frameAt (𝔏).frame₁ (𝔏).st₁.steps ms b₁) (b₁.take r') =
        (⟨(u ++ keySwitchKeyUpperSites.reduction ++ keySwitchKeyUpperSites.ringSwitch ++
          openSites₁ Geometry.keySwitch 128 128).map (Site.step 128 keySwitchBits), none,
          false, r'⟩, H') := by
  obtain ⟨msg, n, K, stop₀, hnext, hview, hN, hstop, hgo, hn⟩ :=
    keySwitchKeyFirstUpperEncAttempt_first enc slackBits R₀ fq2 Why coord basis dual rho g
      data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
      hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w
  rw [hn] at hN hstop hgo
  rw [hms, hview ω b₁ b₂ b₃, hroot]
  have hround := h.first.round
  have hgo₁ := h.goFirst
  rw [hgo, Bool.and_eq_true, Bool.not_eq_true'] at hgo₁
  have hans : ∀ i (hi : i < b₁.length), b₁[i] = O .transcript
      ((𝔏).q₁ (treeRoot (firstTree (𝔄 Satisfies x w).P O ω))
        (msgsFrom (msg ω) [] (b₁.take i) ++ [msg ω (b₁.take i)]) (b₁.take i)) := by
    intro i hi
    have h' := (hround i hi).2
    rw [List.nil_append, hnext] at h'
    exact h'
  have hstops : ∀ i, i < b₁.length →
      stopWithAt (firstAt (𝔏).st₁.steps) (𝔏).st₁.steps 𝔫 K (stop₀ ω) (b₁.take i) = false := by
    intro i hi
    have h' := (hround i hi).1
    rw [List.nil_append, hstop] at h'
    exact h'
  have hfin : b₁.length = 𝔫 + K ∨
      stopWithAt (firstAt (𝔏).st₁.steps) (𝔏).st₁.steps 𝔫 K (stop₀ ω) b₁ = true := by
    rcases h.first.ended with h' | h'
    · exact Or.inl (h'.trans hN)
    · rw [List.nil_append, hstop] at h'
      exact Or.inr h'
  have hcoins := coins_of_stage_end (fun bs hb => (firstAt_laws _).running bs hb) hstops hfin
    hgo₁.1 hgo₁.2
  have hdead := dead_of_stageOkAt hgo₁.1
  have c₁ : coinCount (𝔏).st₁.steps = R₀.nh + Geometry.keySwitch.pins +
      nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
        (schedule (Profile.keySwitchKey slackBits)) + 35 :=
    (keyWorkChains_coinCount 128 keySwitchBits R₀.nh stmt head hdr hdrO₁ hdrO₂ (fun a => [a])
      keySwitch_openSized (keySwitchKeyUpperSites_sized slackBits).rounds).1
  have h𝔫 := codedDecoder_stage₁_sum (Fp := PallasBaseField) R₀ 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le upperCnt (upperDec fq2)
    (Profile.keySwitchKey slackBits) keySwitch_openSized
  have hcount : coinCount (𝔏).st₁.steps ≤ (coinsOf (𝔏).st₁.steps b₁).length :=
    (c₁.trans h𝔫.symm).le.trans hcoins
  have hsteps : (𝔏).st₁.steps = (stage₁SitesOf Geometry.keySwitch 128 128
      keySwitchKeyUpperSites R₀.nh).map (Site.step 128 keySwitchBits) :=
    keyWorkChains_st₁ Geometry.keySwitch 128 128 keySwitchKeyUpperSites 128 keySwitchBits
      R₀.nh stmt head hdr hdrO₁ hdrO₂ fun a => [a]
  have hsuf : (u ++ keySwitchKeyUpperSites.reduction ++ keySwitchKeyUpperSites.ringSwitch ++
      openSites₁ Geometry.keySwitch 128 128).map (Site.step 128 keySwitchBits) <:+
      (𝔏).st₁.steps := by
    refine ⟨(headerSitesOf Geometry.keySwitch.pins R₀.nh ++ t).map
      (Site.step 128 keySwitchBits), ?_⟩
    rw [hsteps, ← List.map_append]
    simp only [stage₁SitesOf, hT, List.append_assoc]
  have hcoin : 0 < coinCount ((u ++ keySwitchKeyUpperSites.reduction ++
      keySwitchKeyUpperSites.ringSwitch ++ openSites₁ Geometry.keySwitch 128 128).map
        (Site.step 128 keySwitchBits)) := by
    rw [coinCount_map_step]
    simp only [List.countP_append]
    have := keySwitchKeyUpperSites_reduction_sample
    omega
  have hend := wrun_past_of_coins hsuf hcoin hcount
  rw [List.length_map] at hend
  exact keyFirstChains_segment_run hL (msg ω) _ O hT hseg hans hdead hend

end Attempt

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
