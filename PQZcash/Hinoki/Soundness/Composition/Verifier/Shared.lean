module

public import PQZcash.Hinoki.Soundness.Composition.Verifier

@[expose] public section

/-!
# Shared stage proofs for both Hinoki verifiers

Only the layout, ring-switch setup and transcript reading enter the
arithmetic stages. The opening has its own policy validation.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {key : Key} {A : Adversary} {scales : ℕ}

def StageParts.bits (P : StageParts key) (message : List F128) : ℕ → Bool :=
  RingSwitch.Join.bitOf P.layout.endWord message

theorem StageParts.batched (P : StageParts key) :
    P.counts.products = key.relation.pallasLayout.products ∧
    P.counts.batched = key.relation.pallasLayout.batched := ⟨rfl, rfl⟩

theorem StageParts.forms (P : StageParts key) :
    P.counts.forms = Pallas.formCount key.relation.pallasLayout := by
  unfold Counts.forms Pallas.formCount
  rw [P.batched.2, P.batched.1]
  cases key.relation.pallasLayout.batched <;> simp

abbrev StageWays (M : StageModel) (key : Key) (A : Adversary) :=
  StageProof (M.ordered key A)
    (fun O s => s.Checked O key M A (A.runTables O).1 (A.runTables O).2)

def StageProof.original {classes : List Class} {wrong : blake3.Tables → Stages → Prop}
    (T : StageWays (.original scales) key A classes wrong) (P : KeyParts key) :
    StageTies scales key A classes wrong where
  ways := T.ways
  terms_eq := T.terms_eq
  le := T.le
  extra := T.extra
  extra_le := T.extra_le
  bad O s run := T.bad O s (run.checked P.policy_eq)

/-- A challenge of the third stage is in its set, for the slots and the pads that the
committed message of the run gives. -/
def StageModel.pallasWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  PallasWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (P.bits (M.message key A O)))
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- A challenge of the third stage's exchange is in its set, for the slots and the pads that
the committed message of the run gives: the third stage but for the point that batches the
equations. -/
def StageModel.pallasRestWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  PallasRestWrong key O (A.runTables O).1 s.proof s.start s.pallas
    (Bitz.Join.slotValues key.relation (P.bits (M.message key A O)))
    (Bitz.Bridge.pallasPad P.layout (P.bits (M.message key A O)))

/-- A challenge of the fourth stage is in its set, for the bits of the committed message. -/
def StageModel.bitSumcheckWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BitSumcheckWrong key P.layout O s (P.bits (M.message key A O))

/-- A challenge of the fifth stage is in its set, for the bits and the masks of the committed
message. -/
def StageModel.bitzWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  BitzWrong P.layout s (P.bits (M.message key A O))
    (RingSwitch.Packing.masksOf P.layout.endWord
      (RingSwitch.Packing.wordOf (M.message key A O)))

/-- A challenge of the sixth stage is in its set, for the committed message. -/
def StageModel.ringSwitchWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  RingSwitchWrong key P.setup O s (M.message key A O)

end PQZcash.Hinoki.Composition
