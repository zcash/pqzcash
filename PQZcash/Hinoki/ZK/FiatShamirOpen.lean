module

public import PQZcash.Hinoki.ZK.FiatShamirWork
public import PQZcash.Hinoki.ZK.LeavesOpen

@[expose] public section

/-!
# Fiat–Shamir with retries when the first tree is opened before the last rounds

`FiatShamirWork.lean` proves zero knowledge of the retry loop for a prover with two commitment
trees that opens both trees after its last round. Hinoki opens the first tree earlier: the
opened columns, the siblings and the salts of that opening are absorbed into the transcript, and
the later challenges are derived from them. This file proves the theorem for that order. The
model is the programmable random-oracle model, one statement, a classical oracle.

## The model

An attempt has three stages. Each stage is one chain of queries to the transcript oracle with a
stop rule (`fsRoundsHalt`), so a stage may hold searches for a nonce, as in
`FiatShamirWork.lean`.

1. Commit to the first columns. Run the first chain. Go on if `go₁` holds.
2. Commit to the second columns. Run the second chain. Go on if `go₂` holds.
3. Open the first tree at the positions `opened₁`, which the blocks so far determine. Run the
   third chain. Its transcript inputs read both trees and the salts that the opening revealed
   (`FSProver₃.next₃`), so they hold the opened columns, the siblings and the salts. If the view
   passes the public test `good`, open the positions `opened` and publish.

`FSFormat₃` extends `FSFormat₂` by the third tape and the first opening. `OpenRules` holds the
stop rules, the tests `go₁` and `go₂`, and the lengths of the three tapes.

The simulator's attempt on a view is `fsPass₃`, in the order of the prover: draw the digests of
the first leaves, hash the first tree, program the first tape; the same for the second tree;
draw the salts, program the leaf oracle at the salted columns of the first opening, program the
third tape, whose inputs hold these salts; program the leaf oracle at the columns that the last
opening adds. `fsOpenSimGame` loops over `fsForgetSim₃`, which runs `fsPass₃` on a simulated
view and leaves nothing after a simulated failure.

## The result

`fiatShamir_open_forget_error_bound`: the real game `fsOpenRealGame` and `fsOpenSimGame` are
within

`c * εint + Λ + 2 * c * εB + c * ε₁ + c * εd`, with
`Λ = (c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2) + C(c, 2) * m ^ 2) / |Salt|` and `m = m₁ + m₂`.

* `εint`: the interactive simulator `sim` against what is simulated of the view `openView`.
* `Λ`: the hiding of the leaves (`honestLoop₃_twoPhase_error_bound`). The third term is new. An
  attempt that fails in its third stage leaves the opened leaves of the first tree programmed,
  and a later attempt must not hit them.
* `εB`, `ε₁` (`OpenPassFail`): `fsPass₃` on the view of an honest attempt fails to program.
* `εd` (`OpenJunkGuess`): a later query finds an entry of a discarded attempt. A discarded
  attempt that reached its third stage leaves, beyond its trees and transcript entries, the
  salted columns of the first opening in the cache.

`OpenPassFail` and `OpenJunkGuess` are inputs. This file does not derive them from the freshness of
the roots.

Completeness of the retry policy is separate: `fsOpenSimGame_exhaust_prob_le`.

## What is not covered

* Salts that are derived from a seed. `honestLoop₃` is a loop over `honestTry₃`, an attempt for
  given salts that asks no stream oracle, which is the form `seed_salts_error_bound` takes.
* A public test or a stop rule that reads a root, a salt or the cache.
* More than two trees, more than one early opening, and more than one published proof.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Stages on a cache -/

section Stages

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι} {Tr α : Type} {m : ℕ}
  [DecidableEq ι] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- A commitment followed by a programmed chain: draw the leaf digests, hash the tree, and run
the chain with a stop rule, with the answers of the transcript oracle programmed. -/
def chainStage (τ ℓ : ι) (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr)
    (next : Tr → List (spec.range τ) → spec.domain τ) (stop : List (spec.range τ) → Bool) (N : ℕ)
    (k : (Fin m → spec.range ℓ) → Tr → List (spec.range τ) → ProgComp spec α) :
    ProgComp spec α :=
  .draw (Fin m → spec.range ℓ) fun d => ProgComp.lift (tree d) >>= fun t =>
    (ProgComp.lift (fsRoundsHalt τ (next t) stop N [])).programQueries (fun j => j = τ) >>=
      fun b => k d t b

variable [∀ i, DecidableEq (spec.domain i)]

/-- A draw and then a run. -/
theorem run_draw {γ : Type} [Fintype γ] [Nonempty γ] (k : γ → ProgComp spec α) (L : spec.Log) :
    (ProgComp.draw γ k).run L = (uniform γ).bind fun x => (k x).run L := by
  rw [ProgComp.run]

/-- A commitment followed by a programmed chain is a stage with the entries of the consumed
blocks of a uniform tape. -/
theorem run_chainStage (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr)
    (next : Tr → List (spec.range τ) → spec.domain τ) (stop : List (spec.range τ) → Bool) (N : ℕ)
    (k : (Fin m → spec.range ℓ) → Tr → List (spec.range τ) → ProgComp spec α) (L : spec.Log) :
    (chainStage τ ℓ tree next stop N k).run L =
      (uniform (Fin N → spec.range τ)).bind fun b =>
        (treeStage ℓ tree
          (fun t => tapeEntries τ (chainInputs (next t) [] (cutTape stop (List.ofFn b)))
            (cutTape stop (List.ofFn b)))
          fun d t => k d t (cutTape stop (List.ofFn b))).run L := by
  rw [chainStage, run_draw]
  simp only [ProgComp.run_lift_bind, run_programQueries_fsRoundsHalt, List.nil_append,
    run_treeStage, cutTape, chainInputs_take]
  refine Eq.trans ?_ (bind_comm₃ _ _ _ _).symm
  refine congrArg _ (funext fun d => congrArg _ (funext fun z => congrArg _ (funext fun b => ?_)))
  rw [ProgComp.run_programAll]
  cases ProgComp.installAll _ z.2 <;> rfl

/-- A draw that every continuation of a stage makes can be made before the stage. -/
theorem run_treeStage_mix {X : Type} (ν : PMF X)
    (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr) (E : Tr → spec.Log)
    (k : (Fin m → spec.range ℓ) → Tr → ProgComp spec α)
    (k' : X → (Fin m → spec.range ℓ) → Tr → ProgComp spec α)
    (h : ∀ d t L, (k d t).run L = ν.bind fun x => (k' x d t).run L) (L : spec.Log) :
    (treeStage ℓ tree E k).run L = ν.bind fun x => (treeStage ℓ tree E (k' x)).run L := by
  simp only [run_treeStage]
  refine Eq.trans ?_ (bind_comm₃ _ _ _ _).symm
  refine congrArg _ (funext fun d => congrArg _ (funext fun z => ?_))
  cases ProgComp.installAll (E z.1) z.2 with
  | none => simp only [Option.elim, PMF.bind_const]
  | some L₂ => simp only [Option.elim, h]

/-- A draw, programmed entries and then a programmed chain whose inputs read the draw: the
chain programs the entries of the consumed blocks of a uniform tape. -/
theorem run_draw_programAll_chain {γ : Type} [Fintype γ] [Nonempty γ] (E : γ → spec.Log)
    (next : γ → List (spec.range τ) → spec.domain τ) (stop : List (spec.range τ) → Bool) (N : ℕ)
    (k : γ → List (spec.range τ) → ProgComp spec α) (L : spec.Log) :
    (ProgComp.draw γ fun s => ProgComp.programAll (E s)
        ((ProgComp.lift (fsRoundsHalt τ (next s) stop N [])).programQueries (fun j => j = τ) >>=
          k s)).run L =
      (uniform (Fin N → spec.range τ)).bind fun b =>
        (ProgComp.draw γ fun s => ProgComp.programAll (E s)
          (ProgComp.programAll
            (tapeEntries τ (chainInputs (next s) [] (cutTape stop (List.ofFn b)))
              (cutTape stop (List.ofFn b)))
            (k s (cutTape stop (List.ofFn b))))).run L := by
  simp only [run_draw]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => ?_)
  simp only [ProgComp.run_programAll (E s)]
  cases ProgComp.installAll (E s) L with
  | none => simp only [PMF.bind_const]
  | some L₂ =>
    simp only [run_programQueries_fsRoundsHalt, List.nil_append, cutTape, chainInputs_take]

end Stages

/-! ## The format, the prover and the stop rules -/

/-- The format of a Fiat–Shamir compilation with two commitment trees in which the first tree is
opened before the last rounds. It extends `FSFormat₂` by that opening and by the rounds after
it. `opened` are the positions of the last opening. The published positions are
`opened₁ v ∪ opened v`. -/
structure FSFormat₃ {ι : Type uι} (spec : OracleSpec.{uι, ud, 0} ι) (τ ℓ : ι)
    (Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type) (m₁ m₂ : ℕ)
    extends FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂ where
  /-- The positions of the first opening. -/
  opened₁ : V → Finset (Fin (m₁ + m₂))
  /-- The columns of a view at the positions of the first opening. -/
  openedRow₁ : (v : V) → (j : Fin (m₁ + m₂)) → j ∈ opened₁ v → Row
  /-- The inputs of the transcript oracle for the rounds after the first opening. They read both
  trees, for the siblings, and the salts that the first opening revealed. -/
  inputs₃ : Tr₁ → Tr₂ → (Fin (m₁ + m₂) → Option Salt) → V → List (spec.domain τ)
  /-- The verifier's coins after the first opening. -/
  coins₃ : V → List (spec.range τ)

/-- The stop rules of an attempt with three stages, for a prover with states `Ω` and answer
blocks `B`. `N₁`, `N₂` and `N₃` are the lengths of the tapes: every round of the schedule of a
stage and, for every search, its cap. A stop rule ends the chain of its stage. `go₁` and `go₂`
say whether the attempt goes on after the first and the second stage. -/
structure OpenRules (Ω B : Type) where
  /-- The length of the first tape. -/
  N₁ : ℕ
  /-- The length of the second tape. -/
  N₂ : ℕ
  /-- The length of the third tape. -/
  N₃ : ℕ
  /-- The first chain stops after these blocks. -/
  stop₁ : Ω → List B → Bool
  /-- The attempt goes on to the second commitment. -/
  go₁ : Ω → List B → Bool
  /-- The second chain stops after these blocks. -/
  stop₂ : Ω → List B → List B → Bool
  /-- The attempt goes on to the first opening. -/
  go₂ : Ω → List B → List B → Bool
  /-- The third chain stops after these blocks. -/
  stop₃ : Ω → List B → List B → List B → Bool

/-- Three tapes of answer blocks. -/
abbrev Tapes₃ (B : Type) (N₁ N₂ N₃ : ℕ) : Type := (Fin N₁ → B) × (Fin N₂ → B) × (Fin N₃ → B)

/-- Three independent uniform tapes. -/
noncomputable def openTapes (B : Type) [Fintype B] [Nonempty B] (N₁ N₂ N₃ : ℕ) :
    PMF (Tapes₃ B N₁ N₂ N₃) :=
  (uniform (Fin N₁ → B)).bind fun b₁ => (uniform (Fin N₂ → B)).bind fun b₂ =>
    (uniform (Fin N₃ → B)).map fun b₃ => (b₁, b₂, b₃)

namespace OpenRules

variable {Ω B : Type} (S : OpenRules Ω B)

/-- The blocks that the first chain consumes. -/
def cut₁ (ω : Ω) (b : Tapes₃ B S.N₁ S.N₂ S.N₃) : List B :=
  cutTape (S.stop₁ ω) (List.ofFn b.1)

/-- The blocks that the second chain consumes. -/
def cut₂ (ω : Ω) (b : Tapes₃ B S.N₁ S.N₂ S.N₃) : List B :=
  cutTape (S.stop₂ ω (S.cut₁ ω b)) (List.ofFn b.2.1)

/-- The blocks that the third chain consumes. -/
def cut₃ (ω : Ω) (b : Tapes₃ B S.N₁ S.N₂ S.N₃) : List B :=
  cutTape (S.stop₃ ω (S.cut₁ ω b) (S.cut₂ ω b)) (List.ofFn b.2.2)

/-- Where an attempt on three tapes ends if it fails, in the form that `fsJunk₃` reads:
`some (inl N₁)` before the second commitment, `some (inr N₂)` before the first opening, and
`none` after it. The numbers are the lengths of the tapes, so `fsJunk₂` keeps every entry of
the consumed blocks. -/
def stopOf (ω : Ω) (b : Tapes₃ B S.N₁ S.N₂ S.N₃) : Option (ℕ ⊕ ℕ) :=
  if S.go₁ ω (S.cut₁ ω b) then
    (if S.go₂ ω (S.cut₁ ω b) (S.cut₂ ω b) then none else some (.inr S.N₂))
  else some (.inl S.N₁)

end OpenRules

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}

/-- The honest prover for a format with an early opening. `ω` is its whole private state. A
view is a function of the three tapes of blocks. The laws say that it holds these blocks, the
inputs of the three chains and the columns of both trees, and that the blocks before the first
opening determine its positions. -/
structure FSProver₃ (F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂) (Ω : Type)
    where
  /-- The columns of the first tree. -/
  rows₁ : Ω → Fin m₁ → Row
  /-- The columns of the second tree, after the blocks of the first stage. -/
  rows₂ : Ω → List (spec.range τ) → Fin m₂ → Row
  /-- The transcript input of a round of the first stage, after the blocks `bs` of that stage. -/
  next₁ : Ω → R₁ → List (spec.range τ) → spec.domain τ
  /-- The transcript input of a round of the second stage. -/
  next₂ : Ω → R₁ → R₂ → List (spec.range τ) → List (spec.range τ) → spec.domain τ
  /-- The transcript input of a round of the third stage, after the first opening: it reads both
  trees and the revealed salts, then the blocks of the first two stages and the blocks so far
  of the third. -/
  next₃ : Ω → Tr₁ → Tr₂ → (Fin (m₁ + m₂) → Option Salt) → List (spec.range τ) →
    List (spec.range τ) → List (spec.range τ) → spec.domain τ
  /-- The view of the interactive run with the coins `b₁`, `b₂` and then `b₃`. -/
  view : Ω → List (spec.range τ) → List (spec.range τ) → List (spec.range τ) → V
  coins₁_view : ∀ ω b₁ b₂ b₃, F.coins₁ (view ω b₁ b₂ b₃) = b₁
  coins₂_view : ∀ ω b₁ b₂ b₃, F.coins₂ (view ω b₁ b₂ b₃) = b₂
  coins₃_view : ∀ ω b₁ b₂ b₃, F.coins₃ (view ω b₁ b₂ b₃) = b₃
  inputs₁_view : ∀ ω r₁ b₁ b₂ b₃,
    F.inputs₁ r₁ (view ω b₁ b₂ b₃) = chainInputs (next₁ ω r₁) [] b₁
  inputs₂_view : ∀ ω r₁ r₂ b₁ b₂ b₃,
    F.inputs₂ r₁ r₂ (view ω b₁ b₂ b₃) = chainInputs (next₂ ω r₁ r₂ b₁) [] b₂
  inputs₃_view : ∀ ω t₁ t₂ σ b₁ b₂ b₃,
    F.inputs₃ t₁ t₂ σ (view ω b₁ b₂ b₃) = chainInputs (next₃ ω t₁ t₂ σ b₁ b₂) [] b₃
  opened₁_view : ∀ ω b₁ b₂ b₃, F.opened₁ (view ω b₁ b₂ b₃) = F.opened₁ (view ω b₁ b₂ [])
  openedRow₁_view : ∀ ω b₁ b₂ b₃ j (h : j ∈ F.opened₁ (view ω b₁ b₂ b₃)),
    F.openedRow₁ (view ω b₁ b₂ b₃) j h = Fin.append (rows₁ ω) (rows₂ ω b₁) j
  openedRow_view : ∀ ω b₁ b₂ b₃ j (h : j ∈ F.opened (view ω b₁ b₂ b₃)),
    F.openedRow (view ω b₁ b₂ b₃) j h = Fin.append (rows₁ ω) (rows₂ ω b₁) j

variable {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

/-- The transcript entries of the third stage of a view, for both trees and the salts that the
first opening revealed. -/
def FSFormat₃.tape₃ (F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂) (v : V)
    (t₁ : Tr₁) (t₂ : Tr₂) (σ : Fin (m₁ + m₂) → Option Salt) : spec.Log :=
  tapeEntries τ (F.inputs₃ t₁ t₂ σ v) (F.coins₃ v)

/-! ## One honest attempt -/

/-- The first stage of an honest attempt, after the first leaves are hashed. It hashes the first
tree and runs the first chain. It returns the second columns. The attempt goes on to the second
commitment if `go₁` holds. -/
def fsOpenChoose₁ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω) :
    Choose₁ spec ℓ Row (Tr₁ × List (spec.range τ)) m₁ m₂ :=
  fun d₁ => F.tree₁ d₁ >>= fun t₁ =>
    fsRoundsHalt τ (P.next₁ ω (F.root₁ t₁)) (S.stop₁ ω) S.N₁ [] >>= fun b₁ =>
      .pure (P.rows₂ ω b₁, if S.go₁ ω b₁ then some (t₁, b₁) else none)

/-- The second stage of an honest attempt, after the second leaves are hashed. It hashes the
second tree and runs the second chain. If `go₂` holds it returns the positions of the first
opening. -/
def fsOpenChoose₂ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω) :
    Choose₂ spec ℓ (Tr₁ × List (spec.range τ))
      ((Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ)) m₁ m₂ :=
  fun d₂ a => F.tree₂ d₂ >>= fun t₂ =>
    fsRoundsHalt τ (P.next₂ ω (F.root₁ a.1) (F.root₂ t₂) a.2) (S.stop₂ ω a.2) S.N₂ [] >>=
      fun b₂ => .pure (if S.go₂ ω a.2 b₂ then
        some (F.opened₁ (P.view ω a.2 b₂ []), ((a.1, t₂), a.2, b₂)) else none)

/-- The third stage of an honest attempt, after the first opening revealed the salts `σ`. It
runs the third chain, whose inputs read `σ`. If its view passes the public test `good`, it
returns the positions of the last opening. -/
def fsOpenChoose₃ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (ω : Ω) :
    Choose₃ spec Salt ((Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ))
      ((Tr₁ × Tr₂) × V) (m₁ + m₂) :=
  fun σ a =>
    fsRoundsHalt τ (P.next₃ ω a.1.1 a.1.2 σ a.2.1 a.2.2) (S.stop₃ ω a.2.1 a.2.2) S.N₃ [] >>=
      fun b₃ => .pure (if good (P.view ω a.2.1 a.2.2 b₃) then
        some (F.opened (P.view ω a.2.1 a.2.2 b₃), (a.1, P.view ω a.2.1 a.2.2 b₃)) else none)

/-- The first stage asks what the first tree asks, and the transcript oracle `N₁` times. -/
theorem fsOpenChoose₁_queryBound [DecidableEq ι] (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (ω : Ω) {qT₁ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (d : Fin m₁ → spec.range ℓ) :
    (fsOpenChoose₁ P S ω d).QueryBound
      fun j => qT₁ j + (Function.update (fun _ => 0) τ S.N₁ j + 0) :=
  (hT₁ d).bind fun _ => (fsRoundsHalt_queryBound _ _ S.N₁ []).bind fun _ => .pure _ fun _ => 0

/-- The second stage asks what the second tree asks, and the transcript oracle `N₂` times. -/
theorem fsOpenChoose₂_queryBound [DecidableEq ι] (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (ω : Ω) {qT₂ : ι → ℕ}
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (d : Fin m₂ → spec.range ℓ)
    (a : Tr₁ × List (spec.range τ)) :
    (fsOpenChoose₂ P S ω d a).QueryBound
      fun j => qT₂ j + (Function.update (fun _ => 0) τ S.N₂ j + 0) :=
  (hT₂ d).bind fun _ => (fsRoundsHalt_queryBound _ _ S.N₂ []).bind fun _ => .pure _ fun _ => 0

/-- The third stage asks the transcript oracle `N₃` times, and no other oracle. -/
theorem fsOpenChoose₃_queryBound [DecidableEq ι] (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (ω : Ω)
    (σ : Fin (m₁ + m₂) → Option Salt)
    (a : (Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ)) :
    (fsOpenChoose₃ P S good ω σ a).QueryBound
      fun j => Function.update (fun _ => 0) τ S.N₃ j + 0 :=
  (fsRoundsHalt_queryBound _ _ S.N₃ []).bind fun _ => .pure _ fun _ => 0

/-- The view of an attempt on three tapes: `P.view` on the blocks that the chains consume. -/
def openViewOf (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) : V :=
  P.view ω (S.cut₁ ω b) (S.cut₂ ω b) (S.cut₃ ω b)

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-! ## The simulator's attempt -/

variable (F) in
/-- The first opening and what follows it: draw the salts, program the leaf oracle at the salted
columns of the first opening, program the entries `E` of the revealed salts, and continue. -/
def openStage {α : Type} (v : V) (d : Fin (m₁ + m₂) → spec.range ℓ)
    (E : (Fin (m₁ + m₂) → Option Salt) → spec.Log)
    (k : (Fin (m₁ + m₂) → Salt) → ProgComp spec α) : ProgComp spec α :=
  .draw (Fin (m₁ + m₂) → Salt) fun s =>
    ProgComp.programAll (openedEntries F.enc (F.opened₁ v) (F.openedRow₁ v) s d)
      (ProgComp.programAll (E (reveal (F.opened₁ v) s)) (k s))

variable (F) in
/-- The attempt of the simulator on a view, with its proof as the result, in the order of the
prover. For each tree in turn, draw the digests, hash the tree and program the transcript
inputs of its stage. Draw the salts and program the leaf oracle at the salted columns of the first
opening. Program the transcript inputs of the third stage, which hold these salts. Program the
leaf oracle at the columns that the last opening adds. -/
def fsPass₃ (v : V) : ProgComp spec (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂)) :=
  treeStage ℓ F.tree₁ (F.tape₁ v) fun d₁ t₁ =>
    treeStage ℓ F.tree₂ (F.tape₂ v t₁) fun d₂ t₂ =>
      openStage F v (Fin.append d₁ d₂) (F.tape₃ v t₁ t₂) fun s =>
        ProgComp.programAll
          (openedEntries F.enc (F.opened v \ F.opened₁ v)
            (fun j h => F.openedRow v j (Finset.mem_sdiff.mp h).1) s (Fin.append d₁ d₂))
          (.pure (Fin.append d₁ d₂, F.opened₁ v ∪ F.opened v, ((t₁, t₂), v),
            reveal (F.opened₁ v ∪ F.opened v) s))

variable (F) in
/-- What a discarded attempt with delayed leaves and programmed challenges leaves in the cache,
for the view `v` and the place `st` where it ended. Before the first opening it is `fsJunk₂`.
After the first opening: both trees, the transcript entries of the first two stages, the salted
columns of the first opening, and the transcript entries of the third stage. -/
def fsJunk₃ (st : Option (ℕ ⊕ ℕ)) (v : V) : ProgComp spec Unit :=
  match st with
  | some st => fsJunk₂ F.toFSFormat₂ st v
  | none => treeStage ℓ F.tree₁ (F.tape₁ v) fun d₁ t₁ =>
      treeStage ℓ F.tree₂ (F.tape₂ v t₁) fun d₂ t₂ =>
        openStage F v (Fin.append d₁ d₂) (F.tape₃ v t₁ t₂) fun _ => .pure ()

variable (F) in
/-- One attempt on a view, for a prover that ended at `st`: `fsPass₃` on a view that passes, and
`fsJunk₃` with no proof on a view that fails. -/
def fsStopSim₃ (good : V → Bool) (st : Option (ℕ ⊕ ℕ)) (v : V) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  stopAttempt (fsJunk₃ F st v) (fsPass₃ F v) (good v)

variable (F) in
/-- One attempt of the simulator that knows of a failed attempt only that it failed. On a view
it runs `fsPass₃`. On `none` it does nothing: no entry is left in the cache. It takes no witness
and does not read the public test. -/
def fsForgetSim₃ : Option V →
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂)))
  | some v => fsPass₃ F v >>= fun z => .pure (some z)
  | none => .pure none

/-- What one attempt adds to the cache at most: the queries of both trees, `N₁ + N₂ + N₃`
transcript entries, and `m₁ + m₂` leaf entries for each of the two openings. -/
def fsFootprint₃ (qT₁ qT₂ : ι → ℕ) (τ ℓ : ι) (m₁ m₂ N₁ N₂ N₃ : ℕ) [DecidableEq ι] (j : ι) : ℕ :=
  qT₁ j + qT₂ j + (if j = τ then N₁ + N₂ + N₃ else 0) + (if j = ℓ then 2 * (m₁ + m₂) else 0)

/-! ## What the attempts add to the cache -/

section Count

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- The first opening adds at most `m₁ + m₂` leaf entries, its entries `E`, and what its
continuation adds. -/
theorem openStage_footprint {α : Type} (v : V) (d : Fin (m₁ + m₂) → spec.range ℓ)
    {E : (Fin (m₁ + m₂) → Option Salt) → spec.Log}
    {k : (Fin (m₁ + m₂) → Salt) → ProgComp spec α} {e q : ι → ℕ}
    (hE : ∀ σ j, (E σ).count j ≤ e j) (hk : ∀ s, Footprint (k s) q) :
    Footprint (openStage F v d E k) fun j => (if j = ℓ then m₁ + m₂ else 0) + (e j + q j) :=
  Footprint.draw fun s => Footprint.programAll (count_openedEntries_le F.enc _ _ s d)
    (Footprint.programAll (hE _) (hk s))

/-- The simulator's attempt adds at most `fsFootprint₃`. -/
theorem fsPass₃_footprint {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) {N₁ N₂ N₃ : ℕ} {v : V}
    (h₁ : (F.coins₁ v).length ≤ N₁) (h₂ : (F.coins₂ v).length ≤ N₂)
    (h₃ : (F.coins₃ v).length ≤ N₃) :
    Footprint (fsPass₃ F v) (fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ N₁ N₂ N₃) := by
  refine (Footprint.treeStage hT₁ (e := fun j => if j = τ then N₁ else 0) (fun t j => ?_)
    fun d₁ t₁ => Footprint.treeStage hT₂ (e := fun j => if j = τ then N₂ else 0) (fun t j => ?_)
      fun d₂ t₂ => openStage_footprint v _ (e := fun j => if j = τ then N₃ else 0)
        (fun σ j => ?_) fun s => Footprint.programAll
          (count_openedEntries_le F.enc _ _ s _) (Footprint.pure _)).mono fun j => ?_
  · refine (count_tapeEntries_le _ _ j).trans ?_
    split_ifs <;> omega
  · refine (count_tapeEntries_le _ _ j).trans ?_
    split_ifs <;> omega
  · refine (count_tapeEntries_le _ _ j).trans ?_
    split_ifs <;> omega
  · dsimp only [fsFootprint₃]
    split_ifs <;> omega

/-- The entries of a discarded attempt are at most `fsFootprint₃` many. -/
theorem fsJunk₃_footprint {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) {N₁ N₂ N₃ : ℕ} {v : V}
    (h₁ : (F.coins₁ v).length ≤ N₁) (h₂ : (F.coins₂ v).length ≤ N₂)
    (h₃ : (F.coins₃ v).length ≤ N₃) (st : Option (ℕ ⊕ ℕ)) :
    Footprint (fsJunk₃ F st v) (fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ N₁ N₂ N₃) := by
  cases st with
  | some st =>
    refine (fsJunk₂_footprint (F := F.toFSFormat₂) hT₁ hT₂ h₁ h₂ st).mono fun j => ?_
    dsimp only [fsFootprint₂, fsFootprint₃]
    split_ifs <;> omega
  | none =>
    refine (Footprint.treeStage hT₁ (e := fun j => if j = τ then N₁ else 0) (fun t j => ?_)
      fun d₁ t₁ => Footprint.treeStage hT₂ (e := fun j => if j = τ then N₂ else 0)
        (fun t j => ?_) fun d₂ t₂ => openStage_footprint v _
          (e := fun j => if j = τ then N₃ else 0) (fun σ j => ?_)
            fun s => Footprint.pure _).mono fun j => ?_
    · refine (count_tapeEntries_le _ _ j).trans ?_
      split_ifs <;> omega
    · refine (count_tapeEntries_le _ _ j).trans ?_
      split_ifs <;> omega
    · refine (count_tapeEntries_le _ _ j).trans ?_
      split_ifs <;> omega
    · dsimp only [fsFootprint₃]
      split_ifs <;> omega

/-- One attempt on a view adds at most `fsFootprint₃`. -/
theorem fsStopSim₃_footprint {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) {N₁ N₂ N₃ : ℕ} {v : V}
    (h₁ : (F.coins₁ v).length ≤ N₁) (h₂ : (F.coins₂ v).length ≤ N₂)
    (h₃ : (F.coins₃ v).length ≤ N₃) (good : V → Bool) (st : Option (ℕ ⊕ ℕ)) :
    Footprint (fsStopSim₃ F good st v) (fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ N₁ N₂ N₃) := by
  rw [fsStopSim₃, stopAttempt]
  cases good v with
  | true =>
    exact ((fsPass₃_footprint hT₁ hT₂ h₁ h₂ h₃).bind fun _ => Footprint.pure _).mono fun j =>
      (Nat.add_zero _).le
  | false =>
    exact ((fsJunk₃_footprint hT₁ hT₂ h₁ h₂ h₃ st).bind fun _ => Footprint.pure _).mono fun j =>
      (Nat.add_zero _).le

end Count

/-! ## The programmed attempt -/

section Hybrid

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- One attempt of the prover with an early opening, with delayed leaves and programmed answers
of the transcript oracle. It still reads the prover's state. -/
def fsOpenHybrid (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (ω : Ω) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  (delayedTry₃ F.enc (P.rows₁ ω) (fsOpenChoose₁ P S ω) (fsOpenChoose₂ P S ω)
    (fsOpenChoose₃ P S good ω)).programQueries fun j => j = τ

/-- The end of a programmed attempt after the third stage gave the blocks `b₃`: the leaves that
the last opening adds and the proof if the view passes, and `none` if not. -/
def openTail₃ (P : FSProver₃ F Ω) (good : V → Bool) (ω : Ω)
    (d : Fin (m₁ + m₂) → spec.range ℓ) (t₁ : Tr₁) (t₂ : Tr₂) (s : Fin (m₁ + m₂) → Salt)
    (b₁ b₂ b₃ : List (spec.range τ)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  if good (P.view ω b₁ b₂ b₃) then
    ProgComp.programAll
      (openedEntries F.enc (F.opened (P.view ω b₁ b₂ b₃) \ F.opened₁ (P.view ω b₁ b₂ []))
        (fun j _ => Fin.append (P.rows₁ ω) (P.rows₂ ω b₁) j) s d)
      (.pure (some (d, F.opened₁ (P.view ω b₁ b₂ []) ∪ F.opened (P.view ω b₁ b₂ b₃),
        ((t₁, t₂), P.view ω b₁ b₂ b₃),
        reveal (F.opened₁ (P.view ω b₁ b₂ []) ∪ F.opened (P.view ω b₁ b₂ b₃)) s)))
  else .pure none

/-- The end of a programmed attempt after the second stage gave the blocks `b₂`: the first
opening and the programmed third stage, or `none` if `go₂` fails. -/
def openTail₂ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (ω : Ω)
    (d : Fin (m₁ + m₂) → spec.range ℓ) (t₁ : Tr₁) (t₂ : Tr₂) (b₁ b₂ : List (spec.range τ)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  if S.go₂ ω b₁ b₂ then
    .draw (Fin (m₁ + m₂) → Salt) fun s =>
      ProgComp.programAll
        (openedEntries F.enc (F.opened₁ (P.view ω b₁ b₂ []))
          (fun j _ => Fin.append (P.rows₁ ω) (P.rows₂ ω b₁) j) s d)
        ((ProgComp.lift (fsRoundsHalt τ
            (P.next₃ ω t₁ t₂ (reveal (F.opened₁ (P.view ω b₁ b₂ [])) s) b₁ b₂)
            (S.stop₃ ω b₁ b₂) S.N₃ [])).programQueries (fun j => j = τ) >>= fun b₃ =>
          openTail₃ P good ω d t₁ t₂ s b₁ b₂ b₃)
  else .pure none

/-- The first opening and the third stage of a programmed attempt on given blocks `b₃`. -/
def openTail₂' (P : FSProver₃ F Ω) (good : V → Bool) (ω : Ω)
    (d : Fin (m₁ + m₂) → spec.range ℓ) (t₁ : Tr₁) (t₂ : Tr₂) (b₁ b₂ b₃ : List (spec.range τ)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  .draw (Fin (m₁ + m₂) → Salt) fun s =>
    ProgComp.programAll
      (openedEntries F.enc (F.opened₁ (P.view ω b₁ b₂ []))
        (fun j _ => Fin.append (P.rows₁ ω) (P.rows₂ ω b₁) j) s d)
      (ProgComp.programAll
        (tapeEntries τ (chainInputs
          (P.next₃ ω t₁ t₂ (reveal (F.opened₁ (P.view ω b₁ b₂ [])) s) b₁ b₂) [] b₃) b₃)
        (openTail₃ P good ω d t₁ t₂ s b₁ b₂ b₃))

/-- The end of a programmed attempt after the first stage gave the blocks `b₁`: the second
commitment and the programmed second stage, or `none` if `go₁` fails. -/
def openTail₁ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (ω : Ω)
    (d₁ : Fin m₁ → spec.range ℓ) (t₁ : Tr₁) (b₁ : List (spec.range τ)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  if S.go₁ ω b₁ then
    chainStage τ ℓ F.tree₂ (fun t₂ => P.next₂ ω (F.root₁ t₁) (F.root₂ t₂) b₁) (S.stop₂ ω b₁)
      S.N₂ fun d₂ t₂ b₂ => openTail₂ P S good ω (Fin.append d₁ d₂) t₁ t₂ b₁ b₂
  else .pure none

omit [∀ i, DecidableEq (spec.domain i)] in
/-- The programmed attempt, stage by stage. The trees must not ask the transcript oracle. -/
theorem fsOpenHybrid_eq (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (ω : Ω) :
    fsOpenHybrid P S good ω =
      chainStage τ ℓ F.tree₁ (fun t₁ => P.next₁ ω (F.root₁ t₁)) (S.stop₁ ω) S.N₁
        fun d₁ t₁ b₁ => openTail₁ P S good ω d₁ t₁ b₁ := by
  have htree₁ (d : Fin m₁ → spec.range ℓ) :
      (ProgComp.lift (F.tree₁ d)).programQueries (fun j => j = τ) = ProgComp.lift (F.tree₁ d) :=
    ProgComp.programQueries_lift _ (hT₁ d) fun j hj => hj ▸ hTτ₁
  have htree₂ (d : Fin m₂ → spec.range ℓ) :
      (ProgComp.lift (F.tree₂ d)).programQueries (fun j => j = τ) = ProgComp.lift (F.tree₂ d) :=
    ProgComp.programQueries_lift _ (hT₂ d) fun j hj => hj ▸ hTτ₂
  rw [fsOpenHybrid, delayedTry₃, chainStage]
  change ProgComp.draw _ (fun d₁ =>
    (ProgComp.lift (fsOpenChoose₁ P S ω d₁) >>= _).programQueries _) = _
  refine congrArg _ (funext fun d₁ => ?_)
  rw [ProgComp.programQueries_bind, fsOpenChoose₁, ProgComp.lift_bind,
    ProgComp.programQueries_bind, htree₁, ProgComp.bind_assoc]
  refine congrArg _ (funext fun t₁ => ?_)
  rw [ProgComp.lift_bind, ProgComp.programQueries_bind, ProgComp.bind_assoc]
  refine congrArg _ (funext fun b₁ => ?_)
  rw [openTail₁]
  cases hc : S.go₁ ω b₁ with
  | true =>
    simp only [↓reduceIte]
    rw [chainStage]
    change ProgComp.draw _ (fun d₂ =>
      (ProgComp.lift (fsOpenChoose₂ P S ω d₂ (t₁, b₁)) >>= _).programQueries _) = _
    refine congrArg _ (funext fun d₂ => ?_)
    rw [ProgComp.programQueries_bind, fsOpenChoose₂, ProgComp.lift_bind,
      ProgComp.programQueries_bind, htree₂, ProgComp.bind_assoc]
    refine congrArg _ (funext fun t₂ => ?_)
    rw [ProgComp.lift_bind, ProgComp.programQueries_bind, ProgComp.bind_assoc]
    refine congrArg _ (funext fun b₂ => ?_)
    rw [openTail₂]
    cases hc₂ : S.go₂ ω b₁ b₂ with
    | true =>
      simp only [↓reduceIte]
      change ProgComp.draw _ (fun s => (ProgComp.programAll _
        (ProgComp.lift (fsOpenChoose₃ P S good ω _ ((t₁, t₂), b₁, b₂)) >>= _)).programQueries _) = _
      refine congrArg _ (funext fun s => ?_)
      rw [ProgComp.programQueries_programAll]
      refine congrArg _ ?_
      rw [ProgComp.programQueries_bind, fsOpenChoose₃, ProgComp.lift_bind,
        ProgComp.programQueries_bind, ProgComp.bind_assoc]
      refine congrArg _ (funext fun b₃ => ?_)
      rw [openTail₃]
      cases hg : good (P.view ω b₁ b₂ b₃) with
      | true =>
        simp only [↓reduceIte]
        change (ProgComp.programAll _ (ProgComp.pure _)).programQueries _ = _
        rw [ProgComp.programQueries_programAll]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- Opened entries for equal positions and equal columns are equal. -/
theorem openedEntries_congr {m : ℕ} (enc : Salt → Row → spec.domain ℓ) {I I' : Finset (Fin m)}
    {o : (j : Fin m) → j ∈ I → Row} {o' : (j : Fin m) → j ∈ I' → Row} (hI : I = I')
    (ho : ∀ j h h', o j h = o' j h') (s : Fin m → Salt) (d : Fin m → spec.range ℓ) :
    openedEntries enc I o s d = openedEntries enc I' o' s d := by
  subst hI
  rw [show o = o' from funext₂ fun j h => ho j h h]

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
variable (F) in
/-- An attempt that fails the test and ended before the first opening is `fsStopSim₂`. -/
theorem fsStopSim₃_some (good : V → Bool) (st : ℕ ⊕ ℕ) (v : V) (hv : good v = false) :
    fsStopSim₃ F good (some st) v = fsStopSim₂ F.toFSFormat₂ good st v := by
  rw [fsStopSim₃, fsStopSim₂, stopAttempt, stopAttempt, hv]
  rfl

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- An attempt that reached the first opening, on the view of the prover: the stages of the
programmed attempt on the blocks of the view. -/
theorem fsStopSim₃_none_view (P : FSProver₃ F Ω) (good : V → Bool) (ω : Ω)
    (B₁ B₂ B₃ : List (spec.range τ)) :
    fsStopSim₃ F good none (P.view ω B₁ B₂ B₃) =
      treeStage ℓ F.tree₁
        (fun t₁ => tapeEntries τ (chainInputs (P.next₁ ω (F.root₁ t₁)) [] B₁) B₁) fun d₁ t₁ =>
          treeStage ℓ F.tree₂
            (fun t₂ => tapeEntries τ
              (chainInputs (P.next₂ ω (F.root₁ t₁) (F.root₂ t₂) B₁) [] B₂) B₂) fun d₂ t₂ =>
                openTail₂' P good ω (Fin.append d₁ d₂) t₁ t₂ B₁ B₂ B₃ := by
  have e₁ : F.tape₁ (P.view ω B₁ B₂ B₃) =
      fun t₁ => tapeEntries τ (chainInputs (P.next₁ ω (F.root₁ t₁)) [] B₁) B₁ :=
    funext fun t₁ => by rw [FSFormat₂.tape₁, P.inputs₁_view, P.coins₁_view]
  have e₂ : ∀ t₁, F.tape₂ (P.view ω B₁ B₂ B₃) t₁ = fun t₂ => tapeEntries τ
      (chainInputs (P.next₂ ω (F.root₁ t₁) (F.root₂ t₂) B₁) [] B₂) B₂ :=
    fun t₁ => funext fun t₂ => by rw [FSFormat₂.tape₂, P.inputs₂_view, P.coins₂_view]
  have e₃ : ∀ t₁ t₂ σ, F.tape₃ (P.view ω B₁ B₂ B₃) t₁ t₂ σ =
      tapeEntries τ (chainInputs (P.next₃ ω t₁ t₂ σ B₁ B₂) [] B₃) B₃ :=
    fun t₁ t₂ σ => by rw [FSFormat₃.tape₃, P.inputs₃_view, P.coins₃_view]
  have ho₁ : ∀ s d, openedEntries F.enc (F.opened₁ (P.view ω B₁ B₂ B₃))
      (F.openedRow₁ (P.view ω B₁ B₂ B₃)) s d =
      openedEntries F.enc (F.opened₁ (P.view ω B₁ B₂ []))
        (fun j _ => Fin.append (P.rows₁ ω) (P.rows₂ ω B₁) j) s d := fun s d =>
    openedEntries_congr F.enc (P.opened₁_view ω B₁ B₂ B₃)
      (fun j h _ => P.openedRow₁_view ω B₁ B₂ B₃ j h) s d
  have ho₂ : ∀ s d, openedEntries F.enc
      (F.opened (P.view ω B₁ B₂ B₃) \ F.opened₁ (P.view ω B₁ B₂ B₃))
      (fun j h => F.openedRow (P.view ω B₁ B₂ B₃) j (Finset.mem_sdiff.mp h).1) s d =
      openedEntries F.enc (F.opened (P.view ω B₁ B₂ B₃) \ F.opened₁ (P.view ω B₁ B₂ []))
        (fun j _ => Fin.append (P.rows₁ ω) (P.rows₂ ω B₁) j) s d := fun s d =>
    openedEntries_congr F.enc (by rw [P.opened₁_view ω B₁ B₂ B₃])
      (fun j h _ => P.openedRow_view ω B₁ B₂ B₃ j _) s d
  rw [fsStopSim₃, stopAttempt]
  cases hg : good (P.view ω B₁ B₂ B₃) with
  | true =>
    simp only [↓reduceIte, fsPass₃, treeStage_bind, e₁, e₂]
    refine congrArg _ (funext fun d₁ => funext fun t₁ =>
      congrArg _ (funext fun d₂ => funext fun t₂ => ?_))
    rw [openStage, openTail₂']
    change ProgComp.draw _ (fun s =>
      ProgComp.programAll _ (ProgComp.programAll _ (ProgComp.programAll _ _)) >>= _) = _
    refine congrArg _ (funext fun s => ?_)
    rw [ProgComp.programAll_bind, ProgComp.programAll_bind, ProgComp.programAll_bind, ho₁, ho₂,
      e₃, openTail₃, P.opened₁_view ω B₁ B₂ B₃]
    simp only [hg, ↓reduceIte]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, fsJunk₃, treeStage_bind, e₁, e₂]
    refine congrArg _ (funext fun d₁ => funext fun t₁ =>
      congrArg _ (funext fun d₂ => funext fun t₂ => ?_))
    rw [openStage, openTail₂']
    change ProgComp.draw _ (fun s =>
      ProgComp.programAll _ (ProgComp.programAll _ _) >>= _) = _
    refine congrArg _ (funext fun s => ?_)
    rw [ProgComp.programAll_bind, ProgComp.programAll_bind, ho₁, e₃, openTail₃,
      P.opened₁_view ω B₁ B₂ B₃]
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The first opening and the third stage of a programmed attempt draw a uniform tape. -/
theorem run_openTail₂ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (ω : Ω) (d : Fin (m₁ + m₂) → spec.range ℓ) (t₁ : Tr₁) (t₂ : Tr₂)
    {b₁ b₂ : List (spec.range τ)} (hc : S.go₂ ω b₁ b₂ = true) (L : spec.Log) :
    (openTail₂ P S good ω d t₁ t₂ b₁ b₂).run L =
      (uniform (Fin S.N₃ → spec.range τ)).bind fun b₃ =>
        (openTail₂' P good ω d t₁ t₂ b₁ b₂
          (cutTape (S.stop₃ ω b₁ b₂) (List.ofFn b₃))).run L := by
  simp only [openTail₂, hc, ↓reduceIte]
  exact run_draw_programAll_chain _ _ _ _ _ L

/-- **A programmed attempt with an early opening is `fsStopSim₃` on the view of the consumed
blocks.** On every cache, the attempt runs as `fsStopSim₃` does on `openViewOf` of three uniform
tapes. The third tape is independent of the salts of the first opening, though the inputs of
the third chain hold them. A view that passes the test belongs to an attempt that went on after
its first two stages (`hgood`). The trees must not ask the transcript oracle. -/
theorem run_fsOpenHybrid (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (ω : Ω) (L : spec.Log) :
    (fsOpenHybrid P S good ω).run L =
      (openTapes (spec.range τ) S.N₁ S.N₂ S.N₃).bind fun b =>
        (fsStopSim₃ F good (S.stopOf ω b) (openViewOf P S ω b)).run L := by
  have hlen : ∀ (stop : List (spec.range τ) → Bool) {N : ℕ} (b : Fin N → spec.range τ),
      (cutTape stop (List.ofFn b)).length ≤ N := fun stop N b =>
    (cutTape_length_le _ _).trans (List.length_ofFn (f := b)).le
  have hfull : ∀ (next : List (spec.range τ) → spec.domain τ) (B : List (spec.range τ)) (N : ℕ),
      B.length ≤ N → (tapeEntries τ (chainInputs next [] B) B).take N =
        tapeEntries τ (chainInputs next [] B) B := fun next B N hB => by
    rw [← tapeEntries_take, List.take_of_length_le hB,
      List.take_of_length_le (by rw [length_chainInputs]; exact hB)]
  rw [fsOpenHybrid_eq P S good hT₁ hTτ₁ hT₂ hTτ₂, run_chainStage, openTapes, PMF.bind_bind]
  refine congrArg _ (funext fun b₁ => ?_)
  rw [PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, OpenRules.stopOf, openViewOf, OpenRules.cut₃,
    OpenRules.cut₂, OpenRules.cut₁]
  obtain ⟨B₁, hB₁e⟩ : ∃ B₁, B₁ = cutTape (S.stop₁ ω) (List.ofFn b₁) := ⟨_, rfl⟩
  have hB₁ : B₁.length ≤ S.N₁ := hB₁e ▸ hlen (S.stop₁ ω) b₁
  simp only [← hB₁e]
  have htk₁ : ∀ t₁ B₂ B₃, (F.tape₁ (P.view ω B₁ B₂ B₃) t₁).take S.N₁ =
      tapeEntries τ (chainInputs (P.next₁ ω (F.root₁ t₁)) [] B₁) B₁ := fun t₁ B₂ B₃ => by
    rw [FSFormat₂.tape₁, P.inputs₁_view, P.coins₁_view, hfull _ _ _ hB₁]
  have htape₁ : ∀ B₂ B₃, F.tape₁ (P.view ω B₁ B₂ B₃) =
      fun t₁ => tapeEntries τ (chainInputs (P.next₁ ω (F.root₁ t₁)) [] B₁) B₁ := fun B₂ B₃ =>
    funext fun t₁ => by rw [FSFormat₂.tape₁, P.inputs₁_view, P.coins₁_view]
  cases hc : S.go₁ ω B₁ with
  | false =>
    -- The attempt does not go on, and its view fails the test.
    have hbad : ∀ B₂ B₃, good (P.view ω B₁ B₂ B₃) = false := fun B₂ B₃ => by
      by_contra hg
      rw [Bool.not_eq_false] at hg
      rw [(hgood ω _ _ _ hg).1] at hc
      exact absurd hc (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, openTail₁, hc,
      fsStopSim₃_some F good _ _ (hbad _ _), fsStopSim₂_inl F.toFSFormat₂ good _ _ (hbad _ _),
      htk₁, PMF.bind_const]
  | true =>
    simp only [↓reduceIte, openTail₁, hc]
    rw [run_treeStage_mix (uniform (Fin S.N₂ → spec.range τ)) _ _ _ _
      (fun d₁ t₁ L => run_chainStage _ _ _ _ _ L)]
    refine congrArg _ (funext fun b₂ => ?_)
    obtain ⟨B₂, hB₂e⟩ : ∃ B₂, B₂ = cutTape (S.stop₂ ω B₁) (List.ofFn b₂) := ⟨_, rfl⟩
    have hB₂ : B₂.length ≤ S.N₂ := hB₂e ▸ hlen (S.stop₂ ω B₁) b₂
    simp only [← hB₂e]
    cases hc₂ : S.go₂ ω B₁ B₂ with
    | false =>
      -- The attempt ends before the first opening, and its view fails the test.
      have hbad : ∀ B₃, good (P.view ω B₁ B₂ B₃) = false := fun B₃ => by
        by_contra hg
        rw [Bool.not_eq_false] at hg
        rw [(hgood ω _ _ _ hg).2] at hc₂
        exact absurd hc₂ (by simp)
      have htk₂ : ∀ t₁ t₂ B₃, (F.tape₂ (P.view ω B₁ B₂ B₃) t₁ t₂).take S.N₂ =
          tapeEntries τ (chainInputs (P.next₂ ω (F.root₁ t₁) (F.root₂ t₂) B₁) [] B₂) B₂ :=
        fun t₁ t₂ B₃ => by
          rw [FSFormat₂.tape₂, P.inputs₂_view, P.coins₂_view, hfull _ _ _ hB₂]
      simp only [Bool.false_eq_true, ↓reduceIte, openTail₂, hc₂,
        fsStopSim₃_some F good _ _ (hbad _), fsStopSim₂_inr, hbad, htape₁, htk₂, PMF.bind_const]
    | true =>
      -- The attempt reaches the first opening: draw the third tape before the stages.
      simp only [↓reduceIte]
      rw [run_treeStage_mix (uniform (Fin S.N₃ → spec.range τ)) _ _ _
        (fun b₃ d₁ t₁ => treeStage ℓ F.tree₂
          (fun t₂ => tapeEntries τ
            (chainInputs (P.next₂ ω (F.root₁ t₁) (F.root₂ t₂) B₁) [] B₂) B₂) fun d₂ t₂ =>
              openTail₂' P good ω (Fin.append d₁ d₂) t₁ t₂ B₁ B₂
                (cutTape (S.stop₃ ω B₁ B₂) (List.ofFn b₃)))
        (fun d₁ t₁ L => run_treeStage_mix (uniform (Fin S.N₃ → spec.range τ)) _ _ _ _
          (fun d₂ t₂ L => run_openTail₂ P S good ω _ t₁ t₂ hc₂ L) L)]
      refine congrArg _ (funext fun b₃ => ?_)
      rw [fsStopSim₃_none_view]

end Hybrid

/-! ## An attempt rarely fails to program -/

section Fail

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- The first opening followed by nothing fails no more often than the first opening followed by
any continuation. -/
theorem openStage_pure_fail_le {α α' : Type} (v : V) (d : Fin (m₁ + m₂) → spec.range ℓ)
    (E : (Fin (m₁ + m₂) → Option Salt) → spec.Log) (a : α)
    (k' : (Fin (m₁ + m₂) → Salt) → ProgComp spec α') (L : spec.Log) :
    ((openStage F v d E fun _ => ProgComp.pure a).run L).toOuterMeasure {none} ≤
      ((openStage F v d E k').run L).toOuterMeasure {none} := by
  rw [openStage, openStage, run_draw, run_draw, ← expect_indicator, ← expect_indicator,
    expect_bind, expect_bind]
  refine expect_mono fun s _ => ?_
  rw [ProgComp.run_programAll, ProgComp.run_programAll]
  cases ProgComp.installAll (openedEntries F.enc (F.opened₁ v) (F.openedRow₁ v) s d) L with
  | none => simp [expect_pure]
  | some L₂ =>
    dsimp only
    rw [ProgComp.run_programAll, ProgComp.run_programAll]
    cases ProgComp.installAll (E (reveal (F.opened₁ v) s)) L₂ with
    | none => simp [expect_pure]
    | some L₃ =>
      refine le_of_eq_of_le ?_ zero_le
      simp [expect_pure, ProgComp.run]

/-- Ending early does not make an attempt fail more often: `fsStopSim₃` fails no more often than
`fsPass₃` on the same view and cache. -/
theorem fsStopSim₃_fail_le (good : V → Bool) (st : Option (ℕ ⊕ ℕ)) (v : V) (L : spec.Log) :
    ((fsStopSim₃ F good st v).run L).toOuterMeasure {none} ≤
      ((fsPass₃ F v).run L).toOuterMeasure {none} := by
  rw [fsStopSim₃, stopAttempt]
  cases good v with
  | true =>
    simp only [↓reduceIte]
    exact (run_bind_pure_fail _ _ L).le
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_pure_fail _ (fun _ => none)]
    rcases st with _ | s | s
    · exact treeStage_fail_le_of_cont _ _ (fun d₁ t₁ L₁ => treeStage_fail_le_of_cont _ _
        (fun d₂ t₂ L₂ => openStage_pure_fail_le v _ _ () _ L₂) L₁) L
    · exact treeStage_take_fail_le _ _ s () _ L
    · exact treeStage_fail_le_of_cont _ _
        (fun d t L' => treeStage_take_fail_le _ _ s () _ L') L

/-- The attempt of the simulator on what is simulated of a view fails no more often than
`fsPass₃` on the view. On a view that fails the test it does nothing. -/
theorem fsForgetSim₃_fail_le (good : V → Bool) (v : V) (L : spec.Log) :
    ((fsForgetSim₃ F (forgetView good v)).run L).toOuterMeasure {none} ≤
      ((fsPass₃ F v).run L).toOuterMeasure {none} := by
  rw [forgetView]
  cases good v with
  | true => exact (run_bind_pure_fail _ _ L).le
  | false =>
    refine le_of_eq_of_le ?_ zero_le
    simp [fsForgetSim₃, ProgComp.run]

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- The view of an attempt holds at most `N₁`, `N₂` and `N₃` blocks of the three stages. -/
theorem openViewOf_coins_length_le (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) :
    (F.coins₁ (openViewOf P S ω b)).length ≤ S.N₁ ∧
      (F.coins₂ (openViewOf P S ω b)).length ≤ S.N₂ ∧
        (F.coins₃ (openViewOf P S ω b)).length ≤ S.N₃ := by
  rw [openViewOf, P.coins₁_view, P.coins₂_view, P.coins₃_view]
  exact ⟨(cutTape_length_le _ _).trans (List.length_ofFn (f := b.1)).le,
    (cutTape_length_le _ _).trans (List.length_ofFn (f := b.2.1)).le,
    (cutTape_length_le _ _).trans (List.length_ofFn (f := b.2.2)).le⟩

/-- The simulator's attempt on the view of an honest attempt rarely fails to program. For every
state of the prover and every cache within the budget `q`, `fsPass₃` on `openViewOf` of three
uniform tapes fails with probability at most `ε`. This is an input of the theorem. A failure is
a transcript input of the view or a salted column of an opening that the cache holds or that
occurs twice. -/
def OpenPassFail (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (q : ι → ℕ) (ε : ℝ≥0∞) :
    Prop :=
  ∀ (ω : Ω) (L : spec.Log), (∀ j, L.count j ≤ q j) →
    ((openTapes (spec.range τ) S.N₁ S.N₂ S.N₃).bind fun b =>
      (fsPass₃ F (openViewOf P S ω b)).run L).toOuterMeasure {none} ≤ ε

/-- The programmed loop of the prover with an early opening rarely fails: at most `c` times the
bound for one attempt on a cache within the budget of the last attempt. -/
theorem fsOpenHybrid_retry_fail_prob_le (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) {q₁ : ι → ℕ} {εB : ℝ≥0∞}
    (hprog : OpenPassFail P S
      (fun j => q₁ j + (c - 1) * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j) εB)
    (ωs : Fin c → Ω) {L : spec.Log} (hL : ∀ j, L.count j ≤ q₁ j) :
    ((retryLoop Option.isSome c fun k => fsOpenHybrid P S good (ωs k)).run L).toOuterMeasure
        {none} ≤ c * εB := by
  refine retryLoop_fail_prob_le _ _ c _
    (fun j L => ∀ i, L.count i ≤ q₁ i + j * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ i)
    (fun k L hI => ⟨?_, fun o L' ho i => ?_⟩) L (by simpa using hL)
  · rw [run_fsOpenHybrid P S good hgood hT₁ hTτ₁ hT₂ hTτ₂]
    refine le_trans ?_ (hprog (ωs k) L fun j => (hI j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
    rw [← expect_indicator, ← expect_indicator, expect_bind, expect_bind]
    refine expect_mono fun b _ => ?_
    rw [expect_indicator, expect_indicator]
    exact fsStopSim₃_fail_le good _ _ L
  · rw [run_fsOpenHybrid P S good hgood hT₁ hTτ₁ hT₂ hTτ₂] at ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have hlen := openViewOf_coins_length_le P S (ωs k) b
    have h := fsStopSim₃_footprint hT₁ hT₂ hlen.1 hlen.2.1 hlen.2.2 good _ L L' o ho i
    have h' := hI i
    rw [Nat.add_mul, one_mul]
    omega

/-- The loop of the simulator fails only in an attempt on a view: at most the sum over the
attempts of the probability that the attempt fails on the same cache. -/
theorem forgetLoop₃_fail_le : ∀ (c : ℕ) (os : Fin c → Option V) (L : spec.Log),
    ((retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k)).run L).toOuterMeasure {none} ≤
      ∑ k, ((fsForgetSim₃ F (os k)).run L).toOuterMeasure {none}
  | 0, _, L => by simp [retryLoop, ProgComp.run]
  | c + 1, os, L => by
    rw [Fin.sum_univ_succ, retryLoop]
    cases h0 : os 0 with
    | none =>
      change ((retryLoop Option.isSome c fun k =>
        fsForgetSim₃ F (os k.succ)).run L).toOuterMeasure {none} ≤ _
      exact (forgetLoop₃_fail_le c _ L).trans le_add_self
    | some v =>
      refine (run_bind_fail_le _ _ L (b := 0) fun o L' ho => ?_).trans ?_
      · obtain ⟨z, L₁, -, h₂⟩ := ProgComp.mem_support_run_bind ho
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
        simp [ProgComp.run]
      · rw [add_zero]
        exact le_self_add

end Fail

/-! ## The games -/

section Games

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

/-- The real game with retries for a prover that opens the first tree before its last rounds.
The first phase of the observer runs. Then the prover makes up to `c` honest attempts
(`honestTry₃`), each with an independent state and independent salts, on the one cache. The
observer gets the proof of the first attempt that passes, or `none`, and goes on with the same
oracles. -/
noncomputable def fsOpenRealGame (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (c : ℕ)
    (μ : PMF Ω) (good : V → Bool) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => μ).bind fun ωs => (uniform (Fin c → Fin (m₁ + m₂) → Salt)).bind fun Sl =>
    twoPhase pre
      (ProgComp.lift (honestLoop₃ F.enc c (fun k => P.rows₁ (ωs k))
        (fun k => fsOpenChoose₁ P S (ωs k)) (fun k => fsOpenChoose₂ P S (ωs k))
        (fun k => fsOpenChoose₃ P S good (ωs k)) Sl))
      fun o aux => post (o.map F.output) aux

variable (F) in
/-- The simulated game with retries for an early opening. Each attempt draws from the law `sim`
a simulated view or the fact that the attempt failed. The loop over `fsForgetSim₃` stops at the
first view. A failure leaves nothing in the cache. The observer gets the proof, or `none` after
`c` failures. -/
noncomputable def fsOpenSimGame (c : ℕ) (sim : PMF (Option V)) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => sim).bind fun os =>
    twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k))
      fun r aux => post (r.join.map F.output) aux

/-- What one attempt draws when its answers of the transcript oracle are programmed: the state
of the prover and three uniform tapes. -/
noncomputable def openDraw (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω) :
    PMF (Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) :=
  μ.bind fun ω => (openTapes (spec.range τ) S.N₁ S.N₂ S.N₃).map fun b => (ω, b)

/-- The view of an honest interactive run with an early opening: the verifier's messages and
the answers of the searches are uniform blocks, and the view holds the blocks that the three
chains consume. It holds no salt. This is the target of the simulator `sim`. -/
noncomputable def openView (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω) :
    PMF V :=
  (openDraw S μ).map fun x => openViewOf P S x.1 x.2

/-- One programmed attempt on a draw: `fsStopSim₃` on its view. -/
def openStopSim (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  fsStopSim₃ F good (S.stopOf x.1 x.2) (openViewOf P S x.1 x.2)

/-- The loop of `openStopSim` on independent draws is the loop of the programmed attempts of the
prover, for independent states. -/
theorem openGame_views_eq (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (c : ℕ)
    (μ : PMF Ω) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0)
    (pre : MultiOracleComp spec Aux)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => openDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => openStopSim P S good (xs k)) post) =
      (piLaw c fun _ => μ).bind fun ωs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsOpenHybrid P S good (ωs k)) post := by
  rw [openDraw, piLaw_bind_const, PMF.bind_bind]
  refine congrArg _ (funext fun ωs => ?_)
  exact (twoPhase_eq_bind_of_run _ _ _ _ _
    (run_retryLoop_of_mixture Option.isSome (openStopSim P S good) c _ _ fun k L => by
      rw [run_fsOpenHybrid P S good hgood hT₁ hTτ₁ hT₂ hTτ₂, PMF.bind_map]
      rfl)).symm

/-- **The real loop with an early opening is the loop of `fsStopSim₃` on real views.** The
error is the hiding of the leaves and the failure of the programmed loop. Each attempt of the
second game gets the view of the consumed blocks of three uniform tapes. -/
theorem fsOpenRealGame_views_error_bound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    {q₁ q₃ : ι → ℕ} {εB : ℝ≥0∞}
    (hprog : OpenPassFail P S
      (fun j => q₁ j + (c - 1) * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j) εB)
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsOpenRealGame P S c μ good pre post)
      ((piLaw c fun _ => openDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => openStopSim P S good (xs k))
          fun r aux => post (r.join.map F.output) aux)
      (((c * (m₁ + m₂) * (q₁ ℓ + q₃ ℓ) + (c * (m₁ + m₂)).choose 2 +
          c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) : ℕ) : ℝ≥0∞) / Fintype.card Salt + c * εB) := by
  -- For fixed states: delayed leaves in every attempt, then programmed answers.
  have hω (ωs : Fin c → Ω) :
      EventClose
        ((uniform (Fin c → Fin (m₁ + m₂) → Salt)).bind fun Sl =>
          twoPhase pre
            (ProgComp.lift (honestLoop₃ F.enc c (fun k => P.rows₁ (ωs k))
              (fun k => fsOpenChoose₁ P S (ωs k)) (fun k => fsOpenChoose₂ P S (ωs k))
              (fun k => fsOpenChoose₃ P S good (ωs k)) Sl))
            fun o aux => post (o.map F.output) aux)
        (twoPhase pre (retryLoop Option.isSome c fun k => fsOpenHybrid P S good (ωs k))
          fun r aux => post (r.join.map F.output) aux)
        (((c * (m₁ + m₂) * (q₁ ℓ + q₃ ℓ) + (c * (m₁ + m₂)).choose 2 +
            c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) : ℕ) : ℝ≥0∞) / Fintype.card Salt +
          c * εB) := by
    have hL := honestLoop₃_twoPhase_error_bound F.enc henc
      (qa := fun j => qT₁ j + (Function.update (fun _ => 0) τ S.N₁ j + 0))
      (qb := fun j => qT₂ j + (Function.update (fun _ => 0) τ S.N₂ j + 0))
      (qc := fun j => Function.update (fun _ => 0) τ S.N₃ j + 0)
      (by rw [hTℓ₁, Function.update_of_ne hτℓ.symm])
      (by rw [hTℓ₂, Function.update_of_ne hτℓ.symm])
      (by rw [Function.update_of_ne hτℓ.symm]) c (fun k => P.rows₁ (ωs k))
      (fun k => fsOpenChoose₁ P S (ωs k)) (fun k => fsOpenChoose₂ P S (ωs k))
      (fun k => fsOpenChoose₃ P S good (ωs k))
      (fun k d => fsOpenChoose₁_queryBound P S (ωs k) hT₁ d)
      (fun k d a => fsOpenChoose₂_queryBound P S (ωs k) hT₂ d a)
      (fun k σ a => fsOpenChoose₃_queryBound P S good (ωs k) σ a) hpre
      (post := fun o aux => post (o.map F.output) aux) (fun o aux => hpost _ aux)
    rw [delayedLoop₃, twoPhase_map] at hL
    have h₂ := programQueries_error_bound (fun j => j = τ) pre
      (retryLoop Option.isSome c fun k =>
        delayedTry₃ F.enc (P.rows₁ (ωs k)) (fsOpenChoose₁ P S (ωs k))
          (fsOpenChoose₂ P S (ωs k)) (fsOpenChoose₃ P S good (ωs k)))
      (fun r aux => post (r.join.map F.output) aux)
    rw [programQueries_retryLoop] at h₂
    refine hL.trans (h₂.mono ?_)
    rw [twoPhase_none]
    refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
    obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
    exact fsOpenHybrid_retry_fail_prob_le P S c good hgood hT₁ hTτ₁ hT₂ hTτ₂ hprog ωs
      (L := y.2) fun j => by
        rw [hnew, List.append_nil]
        exact hcount j
  -- Average over the states: each attempt has the view of three uniform tapes.
  have h := eventClose_bind_const (piLaw c fun _ => μ) fun ωs _ => hω ωs
  rw [openGame_views_eq P S c μ good hgood hT₁ hTτ₁ hT₂ hTτ₂]
  exact h

/-! ## Forgetting the failed attempts -/

/-- What a programmed attempt on a draw leaves behind when it fails: nothing if its view passes
the test, and `fsJunk₃` if not. -/
def openJunk (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) : ProgComp spec Unit :=
  if good (openViewOf P S x.1 x.2) then .pure ()
  else fsJunk₃ F (S.stopOf x.1 x.2) (openViewOf P S x.1 x.2)

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- A programmed attempt on a draw: what it leaves behind if it fails, and then the attempt of
the simulator on what is simulated of its view. -/
theorem openStopSim_eq (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) :
    openStopSim P S good x =
      openJunk P S good x >>= fun _ =>
        fsForgetSim₃ F (forgetView good (openViewOf P S x.1 x.2)) := by
  rw [openStopSim, fsStopSim₃, stopAttempt, openJunk, forgetView]
  cases good (openViewOf P S x.1 x.2) <;> rfl

/-- The entries of a discarded attempt are hard to find, on average over its blocks. For every
state of the prover, run a programmed attempt on three uniform tapes from a cache `L` within the
budget `qL`. A fixed cache `K` within the budget `qK` holds an input that the attempt added and
that stays after a failure with probability at most `ε`. An attempt whose view passes counts as
`0`. This is an input of the theorem. The entries are those of `fsJunk₃`: tree nodes,
transcript inputs and, after the first opening, the salted columns of that opening. -/
def OpenJunkGuess (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (qL qK : ι → ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (ω : Ω) (L K : spec.Log), (∀ j, L.count j ≤ qL j) → (∀ j, K.count j ≤ qK j) →
    (expect (openTapes (spec.range τ) S.N₁ S.N₂ S.N₃) fun b =>
      if good (openViewOf P S ω b) then 0
      else ((fsJunk₃ F (S.stopOf ω b) (openViewOf P S ω b)).run L).toOuterMeasure
        (junkHit L K)) ≤ ε

/-- The loop of the programmed attempts on draws is the loop of the simulator on what is
simulated of their views, up to the failures of the two loops and, for each attempt, the chance
`ε` that a later query finds an entry of a discarded attempt. -/
theorem open_forget_mixture_eventClose (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (good : V → Bool) {qT₁ qT₂ q₁ q₃ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    {ε : ℝ≥0∞}
    (hdiscard : OpenJunkGuess P S good
      (fun j => q₁ j + (c - 1) * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j)
      (fun j => q₁ j + fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) ε)
    {pre : MultiOracleComp spec Aux}
    {post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) → Aux →
      MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ r aux, (post r aux).QueryBound q₃) :
    EventClose
      ((piLaw c fun _ => openDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => openStopSim P S good (xs k)) post)
      ((piLaw c fun _ => (openView P S μ).map (forgetView good)).bind fun os =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k)) post)
      (((piLaw c fun _ => openDraw S μ).bind fun xs =>
          twoPhase pre (retryLoop Option.isSome c fun k => openStopSim P S good (xs k))
            post).toOuterMeasure {none} +
        ((piLaw c fun _ => (openView P S μ).map (forgetView good)).bind fun os =>
          twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k))
            post).toOuterMeasure {none} + c * ε) := by
  let viewOf : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ → V := fun x => openViewOf P S x.1 x.2
  have hlen : ∀ x, (F.coins₁ (viewOf x)).length ≤ S.N₁ ∧
      (F.coins₂ (viewOf x)).length ≤ S.N₂ ∧ (F.coins₃ (viewOf x)).length ≤ S.N₃ := fun x =>
    openViewOf_coins_length_le P S x.1 x.2
  have hR : ((piLaw c fun _ => (openView P S μ).map (forgetView good)).bind
      fun os => twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k)) post) =
      (piLaw c fun _ => openDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k =>
          fsForgetSim₃ F (forgetView good (viewOf (xs k)))) post := by
    rw [openView, PMF.map_comp, ← Retry.piLaw_const_map, PMF.bind_map]
    rfl
  have hL : ((piLaw c fun _ => openDraw S μ).bind fun xs =>
      twoPhase pre (retryLoop Option.isSome c fun k => openStopSim P S good (xs k)) post) =
      (piLaw c fun _ => openDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k =>
          openJunk P S good (xs k) >>= fun _ =>
            fsForgetSim₃ F (forgetView good (viewOf (xs k)))) post := by
    simp only [openStopSim_eq, viewOf]
  rw [hR, hL]
  refine junk_loop_twoPhase_eventClose (ok := Option.isSome)
    (foot := fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃)
    (footP := fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃) (footC := fun _ => 0)
    (ξ := openDraw S μ) (π := fun x => forgetView good (viewOf x))
    (J := openJunk P S good) (R := fsForgetSim₃ F) hpre hpost ?_ ?_ ?_
  · -- What an attempt of the first loop adds.
    intro x L L₁ L₂ o h₁ h₂ j
    rw [openJunk] at h₁
    change some (o, L₂) ∈ ((fsForgetSim₃ F (forgetView good (viewOf x))).run L₁).support at h₂
    rw [forgetView] at h₂
    cases hg : good (viewOf x) with
    | true =>
      simp only [viewOf] at hg
      simp only [viewOf, hg, ↓reduceIte, fsForgetSim₃] at h₁ h₂
      have e₁ := Footprint.pure (spec := spec) () L L₁ () h₁ j
      have e₂ := ((fsPass₃_footprint hT₁ hT₂ (hlen x).1 (hlen x).2.1 (hlen x).2.2).bind
        fun _ => Footprint.pure _) L₁ L₂ o h₂ j
      simp only [add_zero] at e₁ e₂
      omega
    | false =>
      simp only [viewOf] at hg
      simp only [viewOf, hg, Bool.false_eq_true, ↓reduceIte, fsForgetSim₃] at h₁ h₂
      have e₁ := fsJunk₃_footprint hT₁ hT₂ (hlen x).1 (hlen x).2.1 (hlen x).2.2 _ L L₁ () h₁ j
      have e₂ : L₂.count j ≤ L₁.count j + 0 := Footprint.pure (spec := spec)
        (none : Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) L₁ L₂ o h₂ j
      omega
  · -- What an attempt of the second loop adds.
    intro x L L' o h j
    change some (o, L') ∈ ((fsForgetSim₃ F (forgetView good (viewOf x))).run L).support at h
    rw [forgetView] at h
    cases hg : good (viewOf x) with
    | true =>
      simp only [hg, ↓reduceIte, fsForgetSim₃] at h
      obtain ⟨z, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
      simpa using fsPass₃_footprint hT₁ hT₂ (hlen x).1 (hlen x).2.1 (hlen x).2.2 L L' z h₁ j
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte, fsForgetSim₃] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h))
      simp
  · -- The entries of a failed attempt are hard to find.
    refine junkGuessMix_of_fibre none (fun x hx L K => ?_) fun L K hL hK => ?_
    · rw [openJunk]
      have hg : good (viewOf x) = true := by
        by_contra hg
        rw [Bool.not_eq_true] at hg
        exact hx (by simp [forgetView, hg])
      simp only [viewOf] at hg
      simp only [hg, ↓reduceIte]
      exact junkHit_pure_eq_zero L K
    · rw [openDraw, expect_bind]
      refine (expect_mono fun ω _ => ?_).trans_eq (expect_const μ ε)
      rw [expect_map]
      refine (expect_mono fun b _ => le_of_eq ?_).trans (hdiscard ω L K hL fun j => by
        have := hK j
        simp only [Nat.mul_zero, Nat.add_zero] at this
        exact this)
      rw [openJunk]
      cases good (openViewOf P S ω b) with
      | true =>
        simp only [↓reduceIte]
        exact junkHit_pure_eq_zero L K
      | false => rfl

/-- The loop of the programmed attempts on draws rarely fails. -/
theorem openGame_views_fail_prob_le (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) {q₁ : ι → ℕ} {εB : ℝ≥0∞}
    (hprog : OpenPassFail P S
      (fun j => q₁ j + (c - 1) * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j) εB)
    {pre : MultiOracleComp spec Aux} (hpre : pre.QueryBound q₁)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => openDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => openStopSim P S good (xs k))
          post).toOuterMeasure {none} ≤ c * εB := by
  rw [openGame_views_eq P S c μ good hgood hT₁ hTτ₁ hT₂ hTτ₂]
  refine toOuterMeasure_bind_le fun ωs _ => ?_
  rw [twoPhase_none]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  exact fsOpenHybrid_retry_fail_prob_le P S c good hgood hT₁ hTτ₁ hT₂ hTτ₂ hprog ωs
    (L := y.2) fun j => by
      rw [hnew, List.append_nil]
      exact hcount j

/-- The loop of the simulator on what is simulated of honest views rarely fails: at most `c`
times the bound for one attempt on a cache of the first phase. -/
theorem openForget_views_fail_prob_le (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (good : V → Bool) {q₁ : ι → ℕ} {ε₁ : ℝ≥0∞}
    (hprog₁ : OpenPassFail P S q₁ ε₁)
    {pre : MultiOracleComp spec Aux} (hpre : pre.QueryBound q₁)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => (openView P S μ).map (forgetView good)).bind fun os =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k))
          post).toOuterMeasure {none} ≤ c * ε₁ := by
  rw [← expect_indicator, expect_bind]
  simp only [expect_indicator, twoPhase_none]
  refine (expect_mono fun os _ => expect_mono fun y _ => forgetLoop₃_fail_le c os y.2).trans ?_
  rw [expect_comm]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  rw [expect_piLaw_sum _ fun o => ((fsForgetSim₃ F o).run y.2).toOuterMeasure {none}]
  refine mul_le_mul_right ?_ _
  rw [expect_map, openView, expect_map, openDraw, expect_bind]
  refine (expect_mono fun ω _ => ?_).trans_eq (expect_const _ _)
  refine le_trans ?_ (hprog₁ ω y.2 fun j => by
    rw [hnew, List.append_nil]
    exact hcount j)
  rw [← expect_indicator, expect_bind, expect_map]
  refine expect_mono fun b _ => ?_
  rw [expect_indicator]
  exact fsForgetSim₃_fail_le good _ y.2

/-- **Fiat–Shamir with retries keeps zero knowledge when the first tree is opened before the
last rounds and only the views that pass are simulated.** The real game `fsOpenRealGame` and
the game of the simulator `fsOpenSimGame` are within

`c * εint + (c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2) + C(c, 2) * m ^ 2) / |Salt|
  + 2 * c * εB + c * ε₁ + c * εd`, with `m = m₁ + m₂`.

`hint` is the interactive simulator of the views that pass, for the law `openView`. The leaf
term counts each of the `q₁ ℓ + q₃ ℓ` leaf queries of the observer against each of the `c * m`
hidden salted columns, each pair of salted columns, and each salted column of an attempt against
each leaf that an earlier attempt opened before it failed in its third stage. `hprogB` and `hprog₁`
bound the failure of one attempt of the simulator on an honest view (`OpenPassFail`), on a
cache within the budget of the last attempt and of the first phase. `hdiscard` says that the
entries of a discarded attempt are hard to find on average (`OpenJunkGuess`). `hgood` says that
a view that passes belongs to an attempt that went on after its first two stages. The trees ask
neither the transcript oracle nor the leaf oracle. The stages are chains with stop rules, so
they may hold searches for a nonce. -/
theorem fiatShamir_open_forget_error_bound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (sim : PMF (Option V)) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {εint : ℝ≥0∞} (hint : EventClose ((openView P S μ).map (forgetView good)) sim εint)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    {q₁ q₃ : ι → ℕ} {εB ε₁ εd : ℝ≥0∞}
    (hprogB : OpenPassFail P S
      (fun j => q₁ j + (c - 1) * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j) εB)
    (hprog₁ : OpenPassFail P S q₁ ε₁)
    (hdiscard : OpenJunkGuess P S good
      (fun j => q₁ j + (c - 1) * fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j)
      (fun j => q₁ j + fsFootprint₃ qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εd)
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsOpenRealGame P S c μ good pre post) (fsOpenSimGame F c sim pre post)
      (c * εint +
        ((((c * (m₁ + m₂) * (q₁ ℓ + q₃ ℓ) + (c * (m₁ + m₂)).choose 2 +
            c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) : ℕ) : ℝ≥0∞) / Fintype.card Salt +
            c * εB) +
          (c * εB + c * ε₁ + c * εd))) := by
  -- The real game is the loop of `fsStopSim₃` on the views of uniform tapes.
  have hreal := fsOpenRealGame_views_error_bound P S c μ good hgood henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂
    hTτ₂ hTℓ₂ hprogB hpre hpost
  -- The simulator on what is simulated of the views.
  have hmix := open_forget_mixture_eventClose P S c μ good hT₁ hT₂ hdiscard hpre
    (post := fun r aux => post (r.join.map F.output) aux) (fun r aux => hpost _ aux)
  have hA := openGame_views_fail_prob_le P S c μ good hgood hT₁ hTτ₁ hT₂ hTτ₂ hprogB hpre
    fun r aux => post (r.join.map F.output) aux
  have hB := openForget_views_fail_prob_le P S c μ good hprog₁ hpre
    fun r aux => post (r.join.map F.output) aux
  -- The interactive simulator, once for each attempt.
  have hsim := Retry.eventClose_bind_kernel
    (Retry.eventClose_piLaw c fun _ : Fin c => hint)
    fun os => twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k))
      fun r aux => post (r.join.map F.output) aux
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsim
  rw [add_comm (c * εint)]
  exact (hreal.trans (hmix.mono (add_le_add (add_le_add hA hB) le_rfl))).trans hsim

/-! ## Completeness of the retry policy -/

/-- **Completeness of the retry policy, simulator with an early opening.** An observer who reports
whether it got a proof reports exhaustion with probability at most `p ^ c`, where `p` is the
probability that `sim` gives `none`. Its value is an input. -/
theorem fsOpenSimGame_exhaust_prob_le (c : ℕ) (sim : PMF (Option V))
    (pre : MultiOracleComp spec Aux) :
    (fsOpenSimGame F c sim pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤ sim.toOuterMeasure {none} ^ c := by
  have hloop (os : Fin c → Option V) (L : spec.Log) :
      ((retryLoop Option.isSome c fun k => fsForgetSim₃ F (os k)).run L).toOuterMeasure
          {o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → a.isSome = false} ≤
        ∏ k, ({none} : Set (Option V)).indicator (fun _ => 1) (os k) := by
    refine retryLoop_exhaust_prob_le _ c _ _ (fun k L => ?_) L
    cases hk : os k with
    | some v =>
      refine le_of_eq_of_le ?_ zero_le
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      rintro o ho ⟨a, L', rfl, ha⟩
      obtain ⟨z, L₁, -, h₂⟩ := ProgComp.mem_support_run_bind ho
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
      simp at ha
    | none =>
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      exact toOuterMeasure_apply_le_one _ _
  rw [fsOpenSimGame, ← expect_indicator, expect_bind, ← expect_indicator sim,
    ← expect_piLaw_prod]
  refine expect_mono fun os _ => ?_
  rw [twoPhase_eq, expect_bind]
  refine (expect_mono fun y _ => ?_).trans_eq (expect_const _ _)
  rw [expect_bind]
  refine (expect_mono (g := ({o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → a.isSome = false} :
    Set (Option (Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) ×
      spec.Log))).indicator fun _ => 1) fun o _ => ?_).trans
        ((expect_indicator _ _).le.trans (hloop os y.2))
  cases o with
  | none => simp
  | some z =>
    rw [ProgComp.andThen_some]
    change expect (PMF.map _ (PMF.pure _)) _ ≤ _
    rw [PMF.pure_map, expect_pure]
    refine indicator_one_le_indicator_one fun hmem => ⟨z.1, z.2, rfl, fun a ha => ?_⟩
    have hb : (z.1.join.map F.output).isSome = false := by simpa using hmem
    rw [ha] at hb
    simpa using hb

end Games

end PQZcash.Hinoki.ZK
