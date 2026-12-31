module

public import PQZcash.Hinoki.ZK.ShadowFreeRust
public import PQZcash.Hinoki.ZK.Check.ShadowParts
public import PQZcash.Hinoki.ZK.Check.RecoveryRomRustPass

@[expose] public section

/-!
# `ShadowFreeRust.lean` for the check of a `PublicCheck`

Copies of declarations of `ShadowFreeRust.lean` with `Decoder.goodChk`, the check of a `PublicCheck`
(`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are the originals
with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

open Rounds (regroup RelFrom)

section SameRuns

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

set_option quotPrecheck false in
local notation "𝒲" => stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

variable [chk : PublicCheck S]

attribute [local irreducible] Decoder.np in
/-- `sq_loopParts_rust` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem sq_loopParts_rust_chk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    LoopParts (optSer ser) (optSer serO)
      (sqOpened₁ ℰ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) x)
      (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
      (((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
        ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒲)
      (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ 𝒦 x w ω.1)
      (sqRows₂ (P := P) ℰ Why D Src Cm M₀ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀)
        (stage₃ G K₀ K₁) x w)
      (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum
      Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) := by
  -- The game of the squeezes, and what it reads of two lists of blocks.
  let Gs := ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
    ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒲
  have hsh : (List.ofFn a).length = (List.ofFn a').length := by
    rw [List.length_ofFn, List.length_ofFn]
  have hmsg : ∀ L L' : List Block, L.length = L'.length →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒲 (List.ofFn a) L) (regroup 𝒲 (List.ofFn a') L') →
      Gs.msg (ω, a) L = Gs.msg (ω, a') L' := fun L L' hL hrel =>
    (sameReads_of_relFrom R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hrel).squeezeL_msg_eq_chk D piv Src Cm
      M₀ Sat 𝒲 hL x w ω
  have hflag : ∀ L L' : List Block, L.length = L'.length →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒲 (List.ofFn a) L) (regroup 𝒲 (List.ofFn a') L') →
      Rounds.flagStop (Gs.rounds (ω, a) [] L) = Rounds.flagStop (Gs.rounds (ω, a') [] L') :=
    fun L L' hL hrel => Rounds.Prover.flagStop_rounds_congr Gs Gs (ω, a) (ω, a') hL fun j =>
      hmsg _ _ (by rw [List.length_take, List.length_take, hL]) (hrel.regroup_take hsh hL j)
  have hlast : ∀ L L' : List Block,
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒲 (List.ofFn a) L) (regroup 𝒲 (List.ofFn a') L') →
      lastOpenedOf 𝒦 (firstLeaf h₁ h₂) (Gs.last (ω, a) L) =
        lastOpenedOf 𝒦 (firstLeaf h₁ h₂) (Gs.last (ω, a') L') := fun L L' hrel =>
    (sameRead_of_relFrom R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hrel).lastOpened_eq_chk D
      (tableModel P Cm Src M₀) piv Sat (firstLeaf h₁ h₂) x w ω
  -- The same blocks with the two wide shadows.
  have hA : ∀ bs : List Block, RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
      (regroup 𝒲 (List.ofFn a) bs) (regroup 𝒲 (List.ofFn a') bs) := fun bs =>
    relFrom_regroup_rust hk (wide_stages _) _ _ bs hsh
  have hm : ∀ bs : List Block, Gs.msg (ω, a) bs = Gs.msg (ω, a') bs := fun bs =>
    hmsg bs bs rfl (hA bs)
  have hrounds : ∀ bs : List Block, Gs.rounds (ω, a) [] bs = Gs.rounds (ω, a') [] bs :=
    fun bs => Rounds.Prover.rounds_congr Gs Gs (ω, a) (ω, a') hm [] bs
  -- The blocks of a run that reaches the first opening.
  have hlenT : ∀ b₂ : List Block,
      (completeTape t₂ b₂).length = (completeTape s₂ b₂).length := fun b₂ => by
    simp [completeTape]
  have hlenT₃ : ∀ b₃ : List Block,
      (completeTape t₃ b₃).length = (completeTape s₃ b₃).length := fun b₃ => by
    simp [completeTape]
  have hB : ∀ b₁ b₂ : List Block,
      (loopRules Gs (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum
        (stage₃ G K₀ K₁).sum Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)).Reach₂
          ((ω, a), t₂, t₃) b₁ b₂ →
      ∀ r : List Block, RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒲 (List.ofFn a) (b₁ ++ completeTape t₂ b₂ ++ r))
        (regroup 𝒲 (List.ofFn a') (b₁ ++ completeTape s₂ b₂ ++ r)) := fun b₁ b₂ hr r =>
    relFrom_run hk _ List.length_ofFn List.length_ofFn t₂ s₂ (loopRules_reach₂ hr).1
      (loopRules_reach₂ hr).2 fun E₀ s s' hs hs' =>
        relFrom_regroup_rust hk (wide_stage₃ _) _ _ _ (hs.trans hs'.symm)
  have hlenB : ∀ b₁ b₂ r : List Block, (b₁ ++ completeTape t₂ b₂ ++ r).length =
      (b₁ ++ completeTape s₂ b₂ ++ r).length := fun b₁ b₂ r => by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      hlenT]
  have hstop : ∀ b₁ b₂ : List Block,
      (loopRules Gs (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum
        (stage₃ G K₀ K₁).sum Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)).Reach₂
          ((ω, a), t₂, t₃) b₁ b₂ →
      ∀ b₃ : List Block,
        Rounds.flagStop (Gs.rounds (ω, a) [] (b₁ ++ completeTape t₂ b₂ ++ b₃)) =
          Rounds.flagStop (Gs.rounds (ω, a') [] (b₁ ++ completeTape s₂ b₂ ++ b₃)) :=
    fun b₁ b₂ hr b₃ => hflag _ _ (hlenB b₁ b₂ b₃) (hB b₁ b₂ hr b₃)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b₁ b₂ hr => ?_, fun b₁ b₂ hr => ?_,
    fun b₁ b₂ hr => ?_, fun b₁ b₂ b₃ hr he => ?_⟩
  · -- The columns of the second tree.
    funext b₁
    exact (sameRead_of_relFrom R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p
      (relFrom_regroup_rust hk (wide_stage₁ _) _ _ b₁
        (by rw [List.length_take, List.length_take, hsh]))).wideRows₂_eq D Src Cm M₀ x w ω
  · funext bs
    exact congrArg (optSer ser) (hm bs)
  · funext b₁ bs
    exact congrArg (optSer ser) (hm (b₁ ++ bs))
  · funext b₁
    exact congrArg Rounds.flagStop (hrounds b₁)
  · funext b₁
    exact congrArg (fun t => !Rounds.flagStop t) (hrounds b₁)
  · funext b₁ b₂
    exact congrArg (fun t => Rounds.flagStop t || stop₂ G h₁ b₂) (hrounds (b₁ ++ b₂))
  · funext b₁ b₂
    exact congrArg (fun t => !Rounds.flagStop t) (hrounds (b₁ ++ b₂))
  · -- The positions of the first opening.
    change sqOpened₁ ℰ 𝒦 _ _ x (Gs.rounds (ω, a) [] b₁)
        (Gs.rounds (ω, a) b₁ (completeTape t₂ b₂)) =
      sqOpened₁ ℰ 𝒦 _ _ x (Gs.rounds (ω, a') [] b₁)
        (Gs.rounds (ω, a') b₁ (completeTape s₂ b₂))
    unfold sqOpened₁
    rw [List.map_append, List.map_append, Rounds.Prover.map_snd_rounds,
      Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds,
      Rounds.Prover.map_snd_rounds]
    exact (sameRead_of_relFrom R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p
      (relFrom_run₁₂ hk _ List.length_replicate List.length_replicate t₂ s₂
        (loopRules_reach₂ hr).1 (loopRules_reach₂ hr).2)).wideOpened₁_eq x
  · -- The messages of the third chain.
    funext bs
    change headMsg (optSer serO) (optSer ser) Gs (ω, a) (b₁ ++ completeTape t₂ b₂) bs =
      headMsg (optSer serO) (optSer ser) Gs (ω, a') (b₁ ++ completeTape s₂ b₂) bs
    unfold headMsg
    rw [hmsg _ _ (hlenB b₁ b₂ bs) (hB b₁ b₂ hr bs)]
  · -- The stop rule of the third chain.
    funext b₃
    exact congrArg (· || stop₃ G K₀ K₁ h₂ b₃) (hstop b₁ b₂ hr b₃)
  · -- The positions of the last opening.
    change lastOpenedOf 𝒦 (firstLeaf h₁ h₂)
        (Gs.last (ω, a) (b₁ ++ completeTape t₂ b₂ ++ completeTape t₃ b₃)) =
      lastOpenedOf 𝒦 (firstLeaf h₁ h₂)
        (Gs.last (ω, a') (b₁ ++ completeTape s₂ b₂ ++ completeTape s₃ b₃))
    obtain ⟨-, he⟩ := he
    change (Rounds.flagStop (Gs.rounds (ω, a) [] (b₁ ++ completeTape t₂ b₂ ++ b₃)) ||
      stop₃ G K₀ K₁ h₂ b₃) = true ∨ b₃.length = (stage₃ G K₀ K₁).sum at he
    by_cases h3 : (stage₃ G K₀ K₁).sum ≤ b₃.length
    · -- All the squeezes of the stage: nothing is completed.
      rw [completeTape_of_le t₃ h3, completeTape_of_le s₃ h3]
      exact hlast _ _ (hB b₁ b₂ hr b₃)
    · have he' := he.resolve_right fun h => h3 h.ge
      rw [Bool.or_eq_true] at he'
      rcases he' with hf | hd
      · -- A flag stopped the chain: nothing is opened in either state.
        have hf' := hf
        rw [hstop b₁ b₂ hr b₃] at hf'
        rw [show completeTape t₃ b₃ = b₃ ++ (List.ofFn t₃).drop b₃.length from rfl,
          show completeTape s₃ b₃ = b₃ ++ (List.ofFn s₃).drop b₃.length from rfl,
          ← List.append_assoc, ← List.append_assoc]
        exact (lastOpenedOf_squeeze_eq_empty_of_flag_chk D piv Src Cm M₀ Sat hq _ 𝒲 x w ω a _ _
          hf).trans (lastOpenedOf_squeeze_eq_empty_of_flag_chk D piv Src Cm M₀ Sat hq _ 𝒲 x w ω
            a' _ _ hf').symm
      · -- The loop stopped: the completed blocks are not read.
        exact hlast _ _ (relFrom_run hk _ List.length_ofFn List.length_ofFn t₂ s₂
          (loopRules_reach₂ hr).1 (loopRules_reach₂ hr).2 fun E₀ s s' hs hs' =>
            relFrom_stage₃_run hk _ E₀ b₃ t₃ s₃ hs hs' hd)

end SameRuns

end Recovery

end PQZcash.Hinoki.ZK
