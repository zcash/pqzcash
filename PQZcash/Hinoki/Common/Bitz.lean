module

public import PQZcash.Hinoki.Common.Sampling
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads

@[expose] public section

/-!
# Tying the S1 BitZ checks to the query log

The product tree and the reading of the transcript are shared with the
original proof. The first class uses the passing divisors of the residual.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition PQZcash.Hinoki.Composition.BitzTie
open PQZcash.Hinoki.Bitz.ProductTree

variable {key : Key} {A : Adversary} {M : StageModel}

noncomputable def bitzWays (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (bitzClasses P.counts) (fun O s =>
      bitzHit P.layout s (P.bits (M.message key A O))
        (RingSwitch.Packing.masksOf P.layout.endWord
          (RingSwitch.Packing.wordOf (M.message key A O)))) where
  ways := fingerprintWay P.layout (bitzReading M key P) ::
    treeWays key.relation.compactWork P.layout (bitzReading M key P)
  terms_eq := by
    have tail := congrArg List.tail
      (map_term_bitzWays key.relation.compactWork (bitzReading M key P) (grid_counts P))
    exact congrArg (List.cons fingerprintTerm) tail
  le := fun w hw _ hq => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fingerprintWay_le _ _ hq
    · exact (treeWays_stage _ _ _ (Bitz.Bridge.keyLayout_of_bitz? P.layout_eq).valid w hw).le hq
  extra := [ContextGuess]
  extra_le := fun B hB _ hq => by
    rw [List.mem_singleton.mp hB]
    exact contextGuess_le hq
  bad := fun O s hrun hit => by
    have reads := bitzReads (M := M) (A := A) P hd
    by_cases event : ∃ B ∈ pairEvents ++ [ContextGuess], B (M.log key A O)
    · exact Or.inr event
    have queries : ∀ x ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
        s.bits.transcript).queries O, x ∈ (M.ordered key A).queries O := fun x hx =>
      M.mem_ordered key A O (M.mem_game key A O (mem_queries_verify_of_bitz hrun hx))
    rcases hit with tree | moduli
    · obtain ⟨w, hw, bad | guess | collision⟩ := tree_bad_of_bitzReduction P.layout_eq
        hrun.reduction (M.ordered key A) queries
        ((reads.blocks O s hrun).resolve_right event) tree
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, bad⟩
      · exact Or.inr ⟨WorkGuess, List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self), guess⟩
      · exact Or.inr ⟨_, List.mem_append_left _ List.mem_cons_self, collision⟩
    · refine Or.inl ⟨_, List.mem_cons_self, samples_bad_of_bitzReduction P.layout_eq
        hrun.reduction (M.ordered key A) queries
        ((reads.primes O s hrun).resolve_right event)
        (accept := targets P.layout (bitzReading M key P)) ?_⟩
      intro before t ctx eq quotient p hp
      classical
      unfold targets
      apply decide_eq_true
      rw [eq, quotient]
      exact ⟨ctx, moduli p hp⟩

open scoped NNRat

def bitzRate (c : Counts) : ℚ≥0 :=
  fingerprintTerm.error
    + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
    + (Bitz.layerRounds c.grid).length * (Term.block 1 2).error
    + max (Term.block 1 2).error
      (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error

/-- Reuse the product tree's separation of rounds, joins and the last block
with the S1 fingerprint test and its retry bound. -/
theorem bitzWays_charged (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64) :
    Charged (fun log => ∃ w ∈ (bitzWays (M := M) (A := A) P hd).ways, w.Bad log)
      (stageCharge .fp64Reduction (bound (bitzRate P.counts))) := by
  let reading := bitzReading M key P
  refine ((fingerprintWay_stage P.layout reading).or
    (treeWays_charged key.relation.compactWork P.layout reading
      (Bitz.Bridge.keyLayout_of_bitz? P.layout_eq).valid)).mono ?_ fun log x _ _ => le_of_eq ?_
  · rintro log ⟨w, hw, hbad⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hbad
    · exact Or.inr ⟨w, hw, hbad⟩
  · show stageCharge _ _ log x + stageCharge _ _ log x = _
    rw [stageCharge_add, ← bound_add, bitzRate, grid_counts P]
    simp only [add_assoc]
    rfl

end PQZcash.Hinoki.Common
