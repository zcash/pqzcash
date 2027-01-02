module
public import PQZcash.Hinoki.TraceRefinement.Internal.Attempts
public import PQZcash.Hinoki.ZK.KeyPlainRom

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp ZK

section Observer
variable {h₁ h₂ : ℕ} {lay : Layout₃ h₁ h₂}
  {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest}
  {Ω Aux γ : Type}
  (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω)
  (S : OpenRules Ω Block) (good : Blake2sView₃ h₁ h₂ → Bool)
  (O : blake2s.Tables) (ω : Ω) (seed : Digest)
  (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ)

def stream (h : ℕ) (d : Digest) :=
  seedBlocks (spec := blake2s) Blake2sOracle.rowSalts plainSeedInput (saltBlocks h) d

def derived (h : ℕ) (d : Digest) := plainSaltExpand h ((stream h d).runTables O)

private theorem stream_prefix (n : ℕ) (bs : List (blake2s.range .rowSalts)) :
    let a := fsRoundsHalt (spec := blake2s) .rowSalts
      (fun xs => plainSeedInput seed xs.length) (fun _ => false) n bs
    a.runTables O = bs ++ List.ofFn (fun i : Fin n =>
      O .rowSalts (plainSeedInput seed (bs.length + i.val))) ∧
    a.queries O = List.ofFn (fun i : Fin n =>
      ⟨.rowSalts, plainSeedInput seed (bs.length + i.val)⟩) := by
  induction n generalizing bs with
  | zero => simp [fsRoundsHalt,runTables,queries]
  | succ n ih =>
    have e := ih (bs ++ [O .rowSalts (plainSeedInput seed bs.length)])
    dsimp only at e ⊢
    simp only [fsRoundsHalt, Bool.false_eq_true, ↓reduceIte, runTables, queries,
      e.1, e.2, List.ofFn_succ, Fin.val_zero, Nat.add_zero, List.length_append,
      List.length_cons, List.length_nil, List.append_assoc, List.singleton_append,
      Fin.val_succ, Nat.add_right_comm bs.length 1, Nat.add_assoc, and_self]

/-- The second tree requests all salts in order, including unopened rows. -/
theorem stream_history (h : ℕ) :
    derived O h seed = (fun j => O .rowSalts (plainSeedInput seed j.val)) ∧
    (stream h seed).queries O = List.ofFn (fun i : Fin (saltBlocks h) =>
      ⟨.rowSalts, plainSeedInput seed i.val⟩) := by
  have e := stream_prefix O seed (saltBlocks h) []
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at e
  refine ⟨?_, e.2⟩
  unfold derived stream seedBlocks
  rw [e.1]
  exact plainSaltExpand_ofFn h (fun i => O .rowSalts (plainSeedInput seed i.val))

/-- The deterministic oracle computation inside a seeded attempt once its
state and seed have been drawn. Both observer phases access the same tables. -/
def observe : Blake2sComp γ := do
  let aux ← pre
  let blocks ← stream h₂ seed
  let out ← one P S good ω (plainSaltExpand h₂ blocks)
  post (out.map (plainOutput (blake2sPlainLayoutFormat₃ lay paths₁ paths₂))) aux

theorem observe_history :
    let s := derived O h₂ seed
    let after := post (attempt P S good O ω s) (pre.runTables O)
    let a := observe P S good ω seed pre post
    a.runTables O = after.runTables O ∧
    a.queries O = pre.queries O ++ ((stream h₂ seed).queries O ++
      ((one P S good ω s).queries O ++ after.queries O)) := by
  simp only [observe, runTables_bind, queries_bind, derived, attempt, one, and_self]

end Observer

/-! Use exactly the decoder, column code, searches, stop rules, shadow tapes
and plain first level of Recovery.keyPlainRealGame. These are conditional
results at fixed effects, before integration over the model laws. -/
section Key
open ZK.Recovery
open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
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

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit)

set_option quotPrecheck false in
local notation "W" => workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).plainRules paths₁
  paths₂ ser serO 𝒦 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w

set_option quotPrecheck false in
local notation "R" => weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
  (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
    (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃

set_option quotPrecheck false in
local notation "okView" => workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
  (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃ (romGood₃ h₁ h₂)

/-- Agreement at the observer interface for the actual key model, conditional
on an aligned execution. The public grouping is fixed before the attempt. -/
theorem key_observation (O : blake2s.Tables) (seed : Digest)
    (state : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (pre : Blake2sComp Aux) (post : Option ByteArray → Aux → Blake2sComp γ)
    (g : Grouping) {t : KeyTrace} {r : Run} (accepted : checkCapture t r = .ok ())
    {b₁ b₂ b₃} (steps : Steps W R okView O ((state,default),default,default)
      (derived O h₂ seed) b₁ b₂ b₃)
    (link : ∀ wire v, decodeWire r.wire = .ok wire →
      Spec.Public.normalize r.events wire = .ok v →
      Aligned g (projected W O ((state,default),default,default)
        (derived O h₂ seed) b₁ b₂ b₃) v) :
    let ω := ((state,default),default,default)
    let a := observe W R okView ω seed pre
      (fun o => post (o.bind fun y => encodeObservation (g.apply y)))
    let after := post (some r.result) (pre.runTables O)
    a.runTables O = after.runTables O ∧
    a.queries O = pre.queries O ++ ((stream h₂ seed).queries O ++
      ((one W R okView ω (derived O h₂ seed)).queries O ++ after.queries O)) := by
  have h := observe_history W R okView O ((state,default),default,default) seed pre
    (fun o => post (o.bind fun y => encodeObservation (g.apply y)))
  dsimp only at h
  rw [fixed_publication _ _ _ _ _ accepted steps g link] at h
  exact h

end Key
end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
