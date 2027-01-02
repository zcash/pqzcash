module
public import PQZcash.Hinoki.TraceRefinement.Internal.Public
public import PQZcash.Hinoki.ZK.RecoveryRomWork
public import PQZcash.Hinoki.ZK.FiatShamirPlain

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp ZK Spec

/-- A script is evaluated against a single table for the entire attempt.
The current prefix determines the next query. A short script is legal only
at a stop, and a full script consumes the allotted budget. -/
inductive Chain (O : blake2s.Tables) (next : List Block → Context × List UInt8)
    (stop : List Block → Bool) : Nat → List Block → List Block → Prop
  | limit (pre) : Chain O next stop 0 pre []
  | halted {n pre} : stop pre = true → Chain O next stop (n+1) pre []
  | query {n pre bs} {b : Block} : stop pre = false → O .transcript (next pre) = b →
      Chain O next stop n (pre ++ [b]) bs → Chain O next stop (n+1) pre (b :: bs)

theorem Chain.run {O next stop n pre bs} (h : Chain O next stop n pre bs) :
    (fsRoundsHalt (spec := blake2s) .transcript next stop n pre).runTables O = pre ++ bs := by
  induction h with
  | limit => simp [fsRoundsHalt, runTables]; rfl
  | halted hs => simp [fsRoundsHalt, hs, runTables]; rfl
  | query hs hb _ ih =>
    simp only [fsRoundsHalt, hs, Bool.false_eq_true, ↓reduceIte, runTables, hb]
    rw [List.append_assoc, List.singleton_append] at ih
    exact ih

theorem Chain.queries {O next stop n pre bs} (h : Chain O next stop n pre bs) :
    (fsRoundsHalt (spec := blake2s) .transcript next stop n pre).queries O =
      (chainInputs next pre bs).map fun q => ⟨.transcript, q⟩ := by
  induction h with
  | limit => simp [fsRoundsHalt, MultiOracleComp.queries, chainInputs]
  | halted hs => simp [fsRoundsHalt, hs, MultiOracleComp.queries, chainInputs]
  | query hs hb _ ih =>
    simp only [fsRoundsHalt, hs, Bool.false_eq_true, ↓reduceIte,
      MultiOracleComp.queries, hb, chainInputs, List.map_cons]
    exact congrArg (List.cons _) ih

variable {h₁ h₂ : ℕ} {lay : Layout₃ h₁ h₂}
  {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest}
  {Ω : Type}
  (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω)
  (S : OpenRules Ω Block) (good : Blake2sView₃ h₁ h₂ → Bool)
  (O : blake2s.Tables) (ω : Ω)

local notation "F" => blake2sPlainLayoutFormat₃ lay paths₁ paths₂
local notation "Q" => plainLayoutProver P

def firstTree :=
  let leaves := (askAll (spec := blake2s) .merkleLeaf (2^h₁)
    (fun j => plainLeafBytes (P.rows₁ ω j))).runTables O
  ((F).tree₁ leaves).runTables O

def secondTree (b₁ : List Block) (s : Fin (0+2^h₂) → Digest) :=
  let leaves := (askAll (spec := blake2s) .merkleLeaf (2^h₂)
    (leafInputs saltedLeafBytes (P.rows₂ ω b₁) fun j => s (Fin.natAdd 0 j))).runTables O
  ((F).tree₂ leaves).runTables O

/-- The remaining transition obligations when instantiating the prover with
`Recovery.workProver₃`. Here the blocks represent model queries, including
the searches, so one Rust squeeze can correspond to several model steps. -/
structure Steps (s : Fin (0+2^h₂) → Digest) (b₁ b₂ b₃ : List Block) : Prop where
  first : Chain O (P.next₁ ω (treeRoot (firstTree P O ω))) (S.stop₁ ω) S.N₁ [] b₁
  goFirst : S.go₁ ω b₁ = true
  second : Chain O (P.next₂ ω (treeRoot (firstTree P O ω))
    (treeRoot (secondTree P O ω b₁ s)) b₁) (S.stop₂ ω b₁) S.N₂ [] b₂
  goSecond : S.go₂ ω b₁ b₂ = true
  third : Chain O (P.next₃ ω (firstTree P O ω) (secondTree P O ω b₁ s)
    (keepRows _) b₁ b₂) (S.stop₃ ω b₁ b₂) S.N₃ [] b₃
  pass : good (P.view ω b₁ b₂ b₃) = true

def attempt (s : Fin (0+2^h₂) → Digest) : Option Blake2sPlainProof₃ :=
  ((honestTry₃ (F).enc Fin.elim0 (plainChoose₁ plainLeafBytes Q S ω)
    (plainChoose₂ Q S ω) (plainChoose₃ Q S good ω) s).runTables O).map (plainOutput F)

theorem attempt_eq {s b₁ b₂ b₃} (h : Steps P S good O ω s b₁ b₂ b₃) :
    attempt P S good O ω s =
    some ((F).publish (firstTree P O ω) (secondTree P O ω b₁ s) (P.view ω b₁ b₂ b₃)
      (plainSalts (reveal (secondPositions ((F).opened (P.view ω b₁ b₂ b₃))) s))) := by
  have e₁ := h.first.run
  have e₂ := h.second.run
  have e₃ := h.third.run
  simp only [List.nil_append] at e₁ e₂ e₃
  unfold attempt honestTry₃
  simp only [plainChoose₁, fsOpenChoose₁, runTables_bind]
  erw [e₁]
  simp only [h.goFirst, ↓reduceIte, runTables, plainChoose₂, fsOpenChoose₂, runTables_bind]
  erw [e₂]
  simp only [h.goSecond, ↓reduceIte, runTables, Option.map, plainChoose₃, fsOpenChoose₃, runTables_bind]
  erw [e₃]
  simp only [plainLayoutProver, h.pass, ↓reduceIte, Finset.empty_union]
  rfl

/-- The model has an entry for each oracle round, including empty search
messages. Wire serialization groups those entries into proof sections.
A proposed adapter may inspect only the public observation. It cannot
replace either root, any row, sibling digest or salt. -/
structure Grouping where
  before : Blake2sPlainProof₃ → List (List UInt8)
  middle : Blake2sPlainProof₃ → List (List UInt8)
  after : Blake2sPlainProof₃ → List (List UInt8)

def Grouping.apply (g : Grouping) (o : Blake2sPlainProof₃) : Blake2sPlainProof₃ :=
  {o with msgs₁ := g.before o, msgs₂ := g.middle o, msgs₃ := g.after o}

def projected (s : Fin (0+2^h₂) → Digest) (b₁ b₂ b₃ : List Block) : Blake2sPlainProof₃ :=
  (F).publish (firstTree P O ω) (secondTree P O ω b₁ s) (P.view ω b₁ b₂ b₃)
    (plainSalts (reveal (secondPositions ((F).opened (P.view ω b₁ b₂ b₃))) s))

/-- Every deterministic run of the model has a finite script, including
the case of a zero budget or an immediate stop. -/
theorem Chain.total (next : List Block → Context × List UInt8)
    (stop : List Block → Bool) (n : Nat) (pre : List Block) :
    ∃ bs, Chain O next stop n pre bs := by
  induction n generalizing pre with
  | zero => exact ⟨[],.limit _⟩
  | succ n ih =>
    cases h : stop pre with
    | true => exact ⟨[],.halted h⟩
    | false =>
      let b : Block := O .transcript (next pre)
      obtain ⟨bs, hb⟩ := ih (pre ++ [b])
      exact ⟨_, .query h rfl hb⟩

theorem Chain.unique {next stop n pre bs bs'} (h : Chain O next stop n pre bs)
    (h' : Chain O next stop n pre bs') : bs = bs' :=
  List.append_cancel_left (h.run.symm.trans h'.run)

/-- Exact acceptance criterion in the model, for one fixed state and one
shared table. The intermediate guards may stop after either tree. -/
theorem attempt_iff (s : Fin (0+2^h₂) → Digest) (o : Blake2sPlainProof₃) :
    attempt P S good O ω s = some o ↔
      ∃ b₁ b₂ b₃, Steps P S good O ω s b₁ b₂ b₃ ∧ projected P O ω s b₁ b₂ b₃ = o := by
  constructor
  · obtain ⟨b₁,h₁'⟩ := Chain.total O (P.next₁ ω (treeRoot (firstTree P O ω)))
      (S.stop₁ ω) S.N₁ []
    obtain ⟨b₂,h₂'⟩ := Chain.total O (P.next₂ ω (treeRoot (firstTree P O ω))
      (treeRoot (secondTree P O ω b₁ s)) b₁) (S.stop₂ ω b₁) S.N₂ []
    obtain ⟨b₃,h₃'⟩ := Chain.total O (P.next₃ ω (firstTree P O ω) (secondTree P O ω b₁ s)
      (keepRows _) b₁ b₂) (S.stop₃ ω b₁ b₂) S.N₃ []
    intro h
    have e₁ := h₁'.run
    have e₂ := h₂'.run
    have e₃ := h₃'.run
    simp only [List.nil_append] at e₁ e₂ e₃
    unfold attempt honestTry₃ at h
    simp only [plainChoose₁, fsOpenChoose₁, runTables_bind] at h
    erw [e₁] at h
    cases g₁ : S.go₁ ω b₁ with
    | false => simp [g₁,runTables] at h
    | true =>
      simp only [g₁, ↓reduceIte, runTables, plainChoose₂, fsOpenChoose₂, runTables_bind] at h
      erw [e₂] at h
      cases g₂ : S.go₂ ω b₁ b₂ with
      | false => simp [g₂,runTables] at h
      | true =>
        simp only [g₂, ↓reduceIte, runTables, Option.map, plainChoose₃, fsOpenChoose₃,
          runTables_bind] at h
        erw [e₃] at h
        cases g₃ : good (P.view ω b₁ b₂ b₃) with
        | false => simp [plainLayoutProver,g₃] at h
        | true =>
          refine ⟨b₁,b₂,b₃,⟨h₁',g₁,h₂',g₂,h₃',g₃⟩,?_⟩
          simp only [plainLayoutProver, g₃, ↓reduceIte, Finset.empty_union] at h
          exact Option.some.inj h
  · rintro ⟨b₁,b₂,b₃,h,rfl⟩
    exact attempt_eq P S good O ω h

/-- Explicit open obligations for the two model trees and the public
serializers. Neither the adapter nor the step witnesses are inferred from
recorder acceptance. -/
structure Aligned (g : Grouping) (o : Blake2sPlainProof₃) (v : Public.View) : Prop where
  root₁ : o.root₁ = v.first
  root₂ : o.root₂ = v.second
  opening₁ : o.opening₁ = (observation v).opening₁
  opening₂ : o.opening₂ = (observation v).opening₂
  pre : g.before o = v.before
  mid : g.middle o = v.middle
  post : g.after o = v.after

theorem Aligned.observation_eq {g o v} (a : Aligned g o v) :
    g.apply o = observation v := by
  unfold Grouping.apply
  rw [a.root₁,a.root₂,a.opening₁,a.opening₂,a.pre,a.mid,a.post]
  rfl

/-- Conditional composition at fixed effects. For example P can be the
work prover of a given compiled table model. The statements about a capture
alone deliberately do not assert that such a model has been constructed. -/
theorem fixed_publication {t : KeyTrace} {r : Run} (accepted : checkCapture t r = .ok ())
    {s b₁ b₂ b₃} (steps : Steps P S good O ω s b₁ b₂ b₃) (g : Grouping)
    (link : ∀ w v, decodeWire r.wire = .ok w → Public.normalize r.events w = .ok v →
      Aligned g (projected P O ω s b₁ b₂ b₃) v) :
    (attempt P S good O ω s).bind (fun o => encodeObservation (g.apply o)) = some r.result := by
  obtain ⟨w,v,hw,hv,encoded⟩ := observed_publication t r accepted
  rw [attempt_eq P S good O ω steps]
  change encodeObservation (g.apply (projected P O ω s b₁ b₂ b₃)) = _
  rw [(link w v hw hv).observation_eq]
  exact encoded

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
