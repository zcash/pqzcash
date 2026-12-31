module

public import PQZcash.Hinoki.Common.Transfer
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Model

@[expose] public section

/-!
# The arithmetic stages in the S1 game

At a cut that exposes the commitment, the log before it determines the
same message as the full log, outside the first tree's exceptions. This
also applies at a work query when a previous digest exposed the commitment.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep
open PQZcash.Hinoki.Composition

def stageModel (params : Parameters) : StageModel where
  verify := decision
  pre _ := prefetch params.schedule.policy
  openingQueries _ s O := (opening params s.switched).queries O
  read _ log t :=
    match commitment? t with
    | none => []
    | some c => messageOf params.schedule.policy log c.root
        (pointsOf params.schedule.policy log c.root c.mixerSeed) c.bindingValues
  extract key log bytes := (extract key log bytes).getD []

variable {key : Key} {A : Adversary} {params : Parameters} {O : blake3.Tables}
    {s : Stages}

theorem Accepted.stable (h : Accepted O key (A.runTables O).1 (A.runTables O).2 params s)
    (safe : ¬ TreeEvent rootOf ((orderedGame key A params).logFrom O [])) :
    (stageModel params).Stable key A O s.proof := by
  intro t ht hc input hi after before entry cut he block hm u hu
  change (ordered params.schedule.policy (game key A)).logFrom O [] =
    after ++ entry :: before at cut
  obtain ⟨root, seed, values, _⟩ := h.openingChecks
  have held : HoldsAt s.switched.packed before entry := by
    refine ⟨he, input, block, hm, ?_, ?_⟩
    · have ctx : input.1 = t.context := by
        rcases hi with ⟨_, _, rfl⟩ | rfl <;> rfl
      rw [ctx]
      intro hw
      cases (commitment?_witnessBinding hw).symm.trans hc
    · rw [root, seed, values]
      rcases hi with ⟨len, hl, rfl⟩ | rfl
      · exact commitmentOfQuery?_sampleQuery ht hl hc
      · exact commitmentOfQuery?_digestQuery ht hc
  obtain ⟨hf, hb⟩ := fixed_at_cut cut held safe
  have asked : (opening params s.switched).queries O ⊆ (orderedGame key A params).queries O := by
    apply List.Subset.trans h.queries
    apply List.Subset.trans _ (ordered_queries _ _ _)
    simp only [game, queries_soundnessGame, decision, queries_bind, queries_pure, List.append_nil]
    exact fun _ hx => List.mem_append_right _ hx
  have whole := pointsOf_log (queries_of_opening h.opened asked).1
  rw [root, seed] at hb whole
  rw [root] at hf
  left
  have same : pointsOf params.schedule.policy before s.proof.root s.proof.mixerSeed =
      pointsOf params.schedule.policy ((orderedGame key A params).logFrom O [])
        s.proof.root s.proof.mixerSeed := hb.trans whole.symm
  unfold HoldsProof at hu
  simp only [StageModel.message, StageModel.log, StageModel.ordered, StageModel.game, stageModel,
    hu, extract, h.parameters, Bind.bind, Option.bind, h.decoded, messageOf,
    hf, same]
  rfl

theorem Accepted.checked (h : Accepted O key (A.runTables O).1 (A.runTables O).2 params s)
    (safe : ¬ TreeEvent rootOf ((orderedGame key A params).logFrom O [])) :
    s.Checked O key (stageModel params) A (A.runTables O).1 (A.runTables O).2 := by
  have fits := (of_decodeProof h.decoded).2.2.2
  refine ⟨lt_of_lt_of_le fits.2.1 (by norm_num), h.starts, h.reductions.pallas,
    h.reductions.bits, h.reductions.reduction, h.reductions.switched, ?_, h.stable safe⟩
  simp only [stageModel, decision, run, h.parameters, h.decoded, check, h.takes,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, queries_bind, h.starts,
    h.reductions.pallas, h.reductions.bits, h.reductions.reduction,
    h.reductions.switched, h.opened, queries_pure, List.append_nil, List.append_assoc]

end PQZcash.Hinoki.Common
