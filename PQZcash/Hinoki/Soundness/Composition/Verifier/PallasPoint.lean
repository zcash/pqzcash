module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck

@[expose] public section

/-!
# The third stage's ties, from those of its exchange

The third stage has the point that batches the equations, and then the challenges of its
exchange. The point's tie is proved (`PQZcash/Hinoki/Soundness/Composition/Verifier/Point.lean`).
This file joins it to the stage: the stage's part of the verifier's theorem (`StageTies`) is
built from the ties of the exchange's classes alone.

* `equationsAt` is the reading that the point's class takes: the values of the equations at
  the slots that the bits of the committed message give, read from the log before a query.
* `point_breaks`: in an accepted run, a coordinate of the sampled point in its set, for the
  committed message of the run, makes the log bad in the coordinate's class, or one of the
  eight events of two queries happened.
* `pallasTies` builds the `StageTies` of the third stage from a `StageTies` of its other
  classes (`pallasRestClasses`, `StageModel.pallasRestWrongOf`).

## What is proved, and what is not

Proved: the point's part of the third stage. Not here: the ties of the exchange's classes,
which are a hypothesis of this file: the rounds of the gate sumcheck, the sacrifices, the
projection, the mix and the rounds of the batch of products, and the batch of the forms. Each
kind has a file that ties it, and `PallasTies.lean` puts them together.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {M : StageModel}

variable {key : Key} {A : Adversary}

/-- The reading of the values of the equations, from the log before a query, the state that
the query samples from, and the public inputs: the values at the slots that the bits of the
message give. -/
def equationsAt (M : StageModel) (key : Key) (P : StageParts key) (before : blake3.Log)
    (s : Transcript) (publicInputs : List (List Fp)) : ℕ → Fp :=
  Pallas.equationValue key.relation publicInputs
    (Bitz.Join.slotValues key.relation (bitsAt M key P before s))

/-- **A coordinate of the point in its set makes the run go wrong.** In an accepted run, if a
coordinate of the point that batches the equations is in its set for the committed message of
the run, then *either* the log of the game that asks for the binding points first is bad in
the class of a coordinate, *or* one of the eight events of two queries happened. -/
theorem point_breaks (P : StageParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2)
    (hwrong : PointWrong key O (A.runTables O).1 s.start
      (Bitz.Join.slotValues key.relation (P.bits (M.message key A O)))) :
    (∃ i < arity key.relation.equations.size,
        (pointWay key (equationsAt M key P) i).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨i, hi, hmem⟩ := hwrong
  have hvalid : (pointState O s.start i).Valid :=
    valid_afterChallenges (Verifier.valid_of_start hdomain hrun.starts) _
  have hholds : HoldsProof s.proof (pointState O s.start i) := by
    obtain ⟨seed, hcontext, -, -⟩ := Verifier.history_of_start hrun.starts
    have hc := context_afterChallenges s.start (challengeBlocks O s.start i)
    have hh := history_afterChallenges s.start (challengeBlocks O s.start i)
    unfold pointState
    cases hafter : afterChallenges s.start (challengeBlocks O s.start i) with
    | mk context history =>
      rw [hafter] at hc hh
      dsimp only at hc hh
      rw [hc, hcontext, hh]
      exact holdsProof_circuit hrun.starts _
  have hquery := M.mem_game key A O (mem_queries_verify_of_point hrun hi)
  rcases StageModel.Stable.sample hrun.stable hvalid (len := 64) (by norm_num) hholds
    hquery with hread | hpair
  · refine .inl ⟨i, hi, pointWay_bad (M.ordered key A) hdomain hrun
      (fun x hx => M.mem_ordered key A O (M.mem_game key A O hx))
      (equationsAt M key P) hi fun after before hlog => ?_⟩
    change _ ∈ Pallas.foldSet _ (Pallas.tableAt _ (Pallas.equationValue key.relation _
      (Bitz.Join.slotValues key.relation
        (P.bits (M.read key before (pointState O s.start i))))))
    rw [hread after before hlog]
    exact hmem
  · exact .inr hpair

/-- **The ties of the third stage, from those of its exchange.** The ways of the coordinates
of the point that batches the equations, which are proved, come first, and then those of the
stage's other classes, which are taken. -/
def pallasTies (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (rest : StageWays M key A (pallasRestClasses P.counts) (StageModel.pallasRestWrongOf M key A
        P)) :
    StageWays M key A P.counts.pallas (StageModel.pallasWrongOf M key A P) where
  ways := (List.range (arity key.relation.equations.size)).map
      (pointWay key (equationsAt M key P))
    ++ rest.ways
  terms_eq := by
    rw [List.map_append, List.map_map, rest.terms_eq]
    change (List.range (arity key.relation.equations.size)).map (fun _ => Term.pallas 1) ++ _
      = _
    rw [List.map_const', List.length_range]
    rfl
  le w hw q hq := by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      exact pointWay_le key (equationsAt M key P) i hq
    · exact rest.le w hw hq
  extra := rest.extra
  extra_le := rest.extra_le
  bad O s hrun hwrong := by
    rcases hwrong with hpoint | hrest
    · rcases point_breaks P hdomain hrun hpoint with ⟨i, hi, hbad⟩ | ⟨B, hB, hevent⟩
      · exact .inl ⟨_, List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hbad⟩
      · exact .inr ⟨B, List.mem_append_left _ hB, hevent⟩
    · exact (rest.bad O s hrun hrest).mono (fun w hw => List.mem_append_right _ hw)
        fun B hB => hB

end PQZcash.Hinoki.Composition
