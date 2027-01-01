module

public import PQZcash.Hinoki.Capture.Key
public import PQZcash.Hinoki.RingSwitch.Claim

@[expose] public section

/-!
# The binary circuit and the ring switch, compared with a recorded run

`PQZcash/Hinoki/RingSwitch/Claim.lean` has the sixth stage of Hinoki's verifier, and
`Key.ringSwitchOfBytes` is the verifier through it. This file compares a run of it for a key
with a capture of the Rust verifier: `Capture.ringSwitchRun` runs it on the capture's public
inputs and proof, and `Capture.ringSwitchMatches` says whether what it leaves is what the run
did. `PQZcash/Hinoki/Fixtures/KeyCheck.lean` evaluates both for the Recovery key on every
recorded run.

## What is compared

A capture records, for this stage:

* the ring switch's transcript, with every byte that it hashed;
* the claim of the binary circuit and the batched claim, as sum claims: the target, the weight
  of each mask, each term by its column table, six of its rows' weights and the value of all of
  them at a fixed point, and the value of all the claim's weights at that point, which counts
  the weights of the binary circuit;
* the start of the stream of the binding weights, and its length;
* the packed claim: the root, the context, the number of weights, and the target. The weights
  themselves are in the transcript of the stage after it: BEEP absorbs a weight for each word of
  the committed message, of which the last are the packed claim's (`Capture.openedWeights`).

`ringSwitchMatches` compares all of them with what the Lean stage leaves, and the bytes that
the stage leaves of the opening stream with the proof's, after the bytes that the key's layout
says the stage reads (`Key.openingPrefix?`). A run that the Rust refused in the stage has the
transcript where the stage stopped, and the claims that it had by then.

## Values that are computed once

The values of a claim's weights at the capture's point are a pass over the binary circuit.
`Capture.evaluated` computes them for a run, and `ringSwitchMatches` takes them, so that the key
check compares one run with several changed captures without computing them again. Both that
function and the stage ask the circuit through a function, and the key check gives them one that
keeps the answers (`RingSwitch.Circuit.answerWith`). `ringSwitchRunUsing_answerWith` says that
the run is then still the verifier's.
-/

namespace PQZcash.Hinoki

/-- **The number of bytes of the opening stream that the sixth stage reads**, by the key's
layouts (`BinaryMasks.proofLengths`): the sumcheck over the products of the binary circuit, and
the ring switch. What follows them is BEEP's. -/
def Key.openingPrefix? (key : Key) : Option ℕ :=
  key.bitz?.map fun layout =>
    ((BinaryMasks.ofLayout layout key.relation.binaryArity).proofLengths layout
      key.relation.binaryGates key.relation.compactWork).openingPrefix

end PQZcash.Hinoki

namespace PQZcash.Hinoki.Capture

open CompPoly CompPoly.DelimitedCodec PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Fields

/-- **What the verifier for a key leaves at the end of its sixth stage, on a run**, for the
oracles `O`, with the function `claimOf` for the claim of the BitZ reduction and the function
`answer` for the binary circuit: `Key.ringSwitchOfBytesUsing` on the capture's public inputs
and on the bytes of its proof. It is `none` if a stage before the masked Pallas reduction
refuses, or if the capture's public inputs do not decode, and the state of the exchange where
that reduction was refused if it was. If not, it is what the stages leave. -/
def ringSwitchRunUsing (c : Capture)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim)
    (answer : RingSwitch.Circuit → RingSwitch.Query → F128) (O : blake3.Tables) (key : Key) :
    Option (Except Pallas.Exchange RingSwitch.Run) :=
  c.publicInputs?.bind fun publicInputs =>
    (key.ringSwitchOfBytesUsing claimOf answer publicInputs (unhex c.proof)).runTables O

/-- **What the verifier for a key leaves at the end of its sixth stage, on a run**, for the
oracles `O`: `Key.ringSwitchOfBytes` on the capture's public inputs and on the bytes of its
proof. -/
def ringSwitchRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Option (Except Pallas.Exchange RingSwitch.Run) :=
  c.ringSwitchRunUsing Bitz.claimOf RingSwitch.Circuit.answer O key

/-- The sixth stage's part of a run through it: what the stage left, or where it was refused,
and `none` if the verifier did not get to the stage. -/
def switchOf (run : Option (Except Pallas.Exchange RingSwitch.Run)) :
    Option (Except RingSwitch.Refusal RingSwitch.Output) :=
  match run with
  | some (.ok reached) => reached.switch
  | _ => none

/-- The claims that the sixth stage had before the opening's sumcheck: those of an accepted
stage, or of a stage that was refused after the batch. -/
def reducedOf (switch : Option (Except RingSwitch.Refusal RingSwitch.Output)) :
    Option RingSwitch.Reduced :=
  match switch with
  | some (.ok output) => some output.reduced
  | some (.error refusal) => refusal.reduced
  | none => none

/-- What the sixth stage asked of the binary circuit, with the answers, to keep for a later
run. -/
def askedOf (switch : Option (Except RingSwitch.Refusal RingSwitch.Output)) :
    List RingSwitch.Answer :=
  match switch with
  | some (.ok output) => output.asked
  | some (.error refusal) => (refusal.reduced.map (·.asked)).getD []
  | none => []

/-- The values of a claim's weights at a point: of all of them, and of the rows' weights of each
term. -/
structure ClaimValues where
  /-- The value of all the weights at the point. -/
  value : F128
  /-- For each term, the value of its rows' weights at the first coordinates of the point. -/
  rowValues : Array F128
  /-- What was asked of the binary circuit for the value, with the answer. -/
  asked : Option RingSwitch.Answer

/-- The values of the claims of a run at a point, computed once for the run. -/
structure Evaluated where
  /-- The point. -/
  point : List F128
  /-- The values of the claim of the binary circuit, if the run had one. -/
  binary : Option ClaimValues
  /-- The values of the batched claim, if the run had one. -/
  batched : Option ClaimValues

/-- What was asked of the binary circuit for the values of a run's claims, with the answers, to
keep for a later run. -/
def Evaluated.asked (values : Evaluated) : List RingSwitch.Answer :=
  (values.binary.bind (·.asked)).toList ++ (values.batched.bind (·.asked)).toList

/-- The values of a claim's weights at a point, for the weights of the rows and of the columns
at the point, with what was asked of the binary circuit for them. -/
def claimValues (answer : RingSwitch.Query → F128) (setup : RingSwitch.Setup)
    (claim : RingSwitch.Claim) (rows columns : Array F128) : ClaimValues :=
  let asked := claim.ask answer rows columns
  let rowValues := claim.rowValues F128.mulFast rows
  { value := claim.valueFrom F128.mulFast setup.circuit rowValues rows columns
      ((asked.map (·.value)).getD 0)
    rowValues := rowValues
    asked := asked }

/-- **The values of a run's claims at the capture's point** (`fixture_point` in the Rust, and
`SumClaimGf::capture`), with the function `answer` for the binary circuit: of the claim of the
binary circuit and of the batched claim, as the Rust evaluates what it records of them. The two
claims ask the same of the circuit, and it is asked once. -/
def evaluated (c : Capture) (answer : RingSwitch.Circuit → RingSwitch.Query → F128)
    (setup : RingSwitch.Setup)
    (switch : Option (Except RingSwitch.Refusal RingSwitch.Output)) : Evaluated :=
  let point := f128s (unhex c.tablePoint)
  match reducedOf switch with
  | none => { point := point, binary := none, batched := none }
  | some reduced =>
    let rows := Bitz.eqTable F128.mulFast (point.take setup.grid.logRows)
    let columns := Bitz.eqTable F128.mulFast (point.drop setup.grid.logRows)
    let binary := reduced.binary.map fun claim =>
      claimValues (setup.answers answer) setup claim rows columns
    { point := point
      binary := binary
      batched := some <|
        claimValues (RingSwitch.answerOr (binary.bind (·.asked)).toList (setup.answers answer))
          setup reduced.batched rows columns }

/-- **Whether a claim is the one that a run records**, for the values of the claim's weights at
the capture's point. The target and the weight of each mask are the recorded ones, and so are
the value of all the weights and the number of terms. A term has the recorded numbers of rows
and of columns, the recorded weight of each column, the recorded six of its rows' weights, and
the recorded value of all of them. -/
def claimMatches (recorded : SumClaim) (claim : RingSwitch.Claim) (values : ClaimValues) : Bool :=
  unhex? recorded.target == some (Bitz.fieldBytes claim.target)
    && unhex? recorded.maskWeights == some (claim.maskWeights.toList.flatMap Bitz.fieldBytes)
    && unhex? recorded.evaluation == some (Bitz.fieldBytes values.value)
    && recorded.terms.length == claim.terms.size
    && values.rowValues.size == claim.terms.size
    && (recorded.terms.zip (claim.terms.toList.zip values.rowValues.toList)).all
      fun (term, mine, rowValue) =>
        term.rows.length == mine.rows.size && term.columns.length == mine.columns.size
          && term.columns.entries.any (fun entries =>
            unhex? entries == some (mine.columns.toList.flatMap Bitz.fieldBytes))
          && term.rows.samples.all (fun (index, value) =>
            unhex? value == some (Bitz.fieldBytes (mine.rows.getD index 0)))
          && unhex? term.rows.evaluation == some (Bitz.fieldBytes rowValue)

/-- **Whether the weights of the bound bits are the ones that a run records**: the recorded
stream has 16 bytes for each weight, and starts with the bytes of the first weights. A run
without such a stream has no bound bits to weigh. -/
def bindingsMatch (c : Capture) (reduced : RingSwitch.Reduced) : Bool :=
  let weights :=
    ((reduced.binary.bind (·.binary)).map (·.bindings)).getD #[]
  match c.bindingWeights with
  | some recorded =>
    recorded.length == 16 * weights.size
      && (unhex? recorded.start).any fun start =>
        start == (weights.toList.take (start.length / 16)).flatMap Bitz.fieldBytes
  | none => weights.isEmpty

/-- **Whether the packed claim is the one that a run records**: the root, the context, the
number of weights and the target, the seed of the mixer and the binding values of the capture's
proof, and each weight, which the run's BEEP transcript absorbed (`openedWeights`). -/
def packedMatches (c : Capture) (recorded : PackedClaim) (mine : RingSwitch.PackedClaim) : Bool :=
  unhex? recorded.root == some mine.root.toList
    && unhex? recorded.context == some mine.context.toList
    && recorded.weights == mine.weights.size
    && unhex? recorded.target == some (Bitz.fieldBytes mine.target)
    && c.mixerSeed == mine.mixerSeed.toList && c.bindingValues == mine.bindingValues.toList
    && c.openedWeights.drop (c.key.packedWords - c.key.dataWords)
      == mine.weights.toList.map Bitz.fieldBytes

/-- **Whether what the sixth stage leaves is what the run did**, for the shape of a proof, the
number of bytes of the opening stream that the key's layouts say the stage reads, the stage's
part of a run (`switchOf`), and the values of its claims at the capture's point (`evaluated`).

If the stage accepted, the run got past it. Its transcript has the bytes of the stream of the
run's, all of them. The claim of the binary circuit and the batched claim are the recorded ones
(`claimMatches`), and so are the weights of the bound bits and the packed claim
(`bindingsMatch`, `packedMatches`). And what the stage leaves of the opening stream is the
capture's proof's, after the bytes that the layouts say.

If the stage refused, the run was refused in it, and the transcript where the stage stopped has
all the bytes of the run's stream. The claims that the stage had by then are the recorded ones,
and it had none exactly if the run records none.

If the verifier was refused before the stage, the run did not get to it: `bitzMatches` compares
what came before. -/
def ringSwitchMatches (c : Capture) (shape : ProofShape) (openingPrefix : ℕ)
    (switch : Option (Except RingSwitch.Refusal RingSwitch.Output)) (values : Evaluated) :
    Bool :=
  let claimsMatch (reduced : Option RingSwitch.Reduced) : Bool :=
    values.point == f128s (unhex c.tablePoint)
      && match reduced with
        | some reduced =>
          (match c.claims.binary, reduced.binary, values.binary with
            | some recorded, some mine, some binary => claimMatches recorded mine binary
            | none, none, none => true
            | _, _, _ => false)
            && (match c.claims.batched, values.batched with
              | some recorded, some batched => claimMatches recorded reduced.batched batched
              | _, _ => false)
            && bindingsMatch c reduced
        | none => c.claims.binary.isNone && c.claims.batched.isNone && c.bindingWeights.isNone
  match switch, c.transcript? .ringSwitch with
  | some (.ok output), some transcript =>
    c.entered .opening
      && Transcript.encode output.transcript.history == unhex transcript.stream
      && claimsMatch (some output.reduced)
      && c.claims.packed.any (fun recorded => packedMatches c recorded output.packed)
      && (c.decodedProof? shape).any fun proof =>
        output.rest == proof.opening.drop openingPrefix
  | some (.error refusal), some transcript =>
    c.rejectedIn == some .ringSwitch
      && Transcript.encode refusal.exchange.transcript.history == unhex transcript.stream
      && claimsMatch refusal.reduced
  | _, _ => !c.entered .ringSwitch

/-- **The binary circuit and the ring switch for a key agree with the run**, for the oracles
`O`: the verifier for the key is run on the capture's public inputs and proof, through its sixth
stage (`ringSwitchRun`), the values of its claims at the capture's point are computed
(`evaluated`), and what it leaves is what the run did (`ringSwitchMatches`), for the shape of a
proof and the bytes of the opening stream that the key's layouts give. A key without them does
not agree.

This names the comparison. The key check evaluates its parts itself, since it compares the one
run with several changed captures too, and keeps what the runs ask of the binary circuit. -/
def ringSwitchAgreesWith (c : Capture) (O : blake3.Tables) (key : Key) : Bool :=
  match key.ringSwitchSetup?, key.proofShape?, key.openingPrefix? with
  | some setup, some shape, some openingPrefix =>
    c.ringSwitchMatches shape openingPrefix (switchOf (c.ringSwitchRun O key))
      (c.evaluated RingSwitch.Circuit.answer setup (switchOf (c.ringSwitchRun O key)))
  | _, _, _ => false

/-! ## Values that were computed before

The key check keeps the claim of the BitZ reduction and the answers of the binary circuit from
one run to the next. These say that the runs are still the verifier's, and that what is kept is
what the verifier computes. -/

/-- **A run with values that were computed before is the run.** If the known claim of the BitZ
reduction is the verifier's claim of what it is known for, and each known value of the binary
circuit is the answer of the key's circuit to its question, then the run that takes them is the
verifier's run. -/
theorem ringSwitchRunUsing_answerWith (c : Capture) (O : blake3.Tables) (key : Key)
    {known : Option Bitz.Known} {answers : List RingSwitch.Answer}
    (hknown : ∀ k, known = some k → k.claim = Bitz.claimOf k.layout k.inputs k.messages)
    (hanswers : ∀ setup circuit, key.ringSwitchSetup? = some setup →
      setup.circuit = some circuit → ∀ found ∈ answers, found.value = circuit.answer found.query) :
    c.ringSwitchRunUsing (Bitz.claimOfWith known) (RingSwitch.Circuit.answerWith answers) O key
      = c.ringSwitchRun O key := by
  unfold ringSwitchRun ringSwitchRunUsing Key.ringSwitchOfBytesUsing
  rw [Bitz.claimOfWith_eq hknown, Key.ringSwitchUsing_answerWith key hanswers]
  rfl

/-- The fifth stage's part of a run through the sixth is the run through the fifth. So a program
that has the one need not run the other. -/
theorem bitzRun_eq_map_ringSwitchRun (c : Capture) (O : blake3.Tables) (key : Key) :
    c.bitzRun O key = (c.ringSwitchRun O key).map fun result => result.map (·.through) := by
  unfold bitzRun bitzRunUsing ringSwitchRun ringSwitchRunUsing
  cases c.publicInputs? with
  | none => rfl
  | some publicInputs =>
    have hrun : (key.ringSwitchOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs
        (unhex c.proof)).runTables O
        = (key.ringSwitchOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    have hbitz : (key.bitzOfBytesUsing Bitz.claimOf publicInputs (unhex c.proof)).runTables O
        = (key.bitzOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    rw [Option.bind_some, Option.bind_some, hrun, hbitz, Key.runTables_ringSwitchOfBytes,
      Option.map_map]
    cases (key.bitzOfBytes publicInputs (unhex c.proof)).runTables O with
    | none => rfl
    | some result =>
      cases result with
      | error exchange => rfl
      | ok through => rfl

/-- **What is kept of the verifier's run is the answers of the key's binary circuit.** So a later
run may take them (`ringSwitchRunUsing_answerWith`). -/
theorem askedOf_ringSwitchRun (c : Capture) (O : blake3.Tables) (key : Key)
    {setup : RingSwitch.Setup} {circuit : RingSwitch.Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some circuit) :
    ∀ found ∈ askedOf (switchOf (c.ringSwitchRun O key)),
      found.value = circuit.answer found.query := by
  have hanswers : setup.answers RingSwitch.Circuit.answer = circuit.answer := by
    rw [RingSwitch.Setup.answers, hcircuit]
  unfold ringSwitchRun ringSwitchRunUsing
  cases c.publicInputs? with
  | none => simp [askedOf, switchOf]
  | some publicInputs =>
    have hrun : (key.ringSwitchOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs
        (unhex c.proof)).runTables O
        = (key.ringSwitchOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    rw [Option.bind_some, hrun, Key.runTables_ringSwitchOfBytes]
    cases (key.bitzOfBytes publicInputs (unhex c.proof)).runTables O with
    | none => simp [askedOf, switchOf]
    | some result =>
      cases result with
      | error exchange => simp [askedOf, switchOf, Except.map]
      | ok through =>
        cases hreduction : through.reduction with
        | none => simp [askedOf, switchOf, Except.map, hreduction]
        | some reduction =>
          cases reduction with
          | error refusal => simp [askedOf, switchOf, Except.map, hreduction]
          | ok reduction =>
            simp only [askedOf, switchOf, Option.map_some, Except.map, hreduction]
            have hstage : (key.ringSwitch reduction through.through.proof).runTables O
                = some ((RingSwitch.run Fields.F128.mulFast setup
                  (setup.answers RingSwitch.Circuit.answer) key.frame key.relation.compactWork
                  through.through.proof reduction.exchange.context reduction.claim).runTables O) :=
              Key.runTables_ringSwitchUsing O hsetup _ _ _
            rw [hstage, hanswers]
            cases hresult : (RingSwitch.run Fields.F128.mulFast setup circuit.answer key.frame
                key.relation.compactWork through.through.proof reduction.exchange.context
                reduction.claim).runTables O with
            | ok output => exact (RingSwitch.of_run hresult).asked
            | error refusal =>
              show ∀ found ∈ (refusal.reduced.map (·.asked)).getD [], _
              cases hreduced : refusal.reduced with
              | none => simp
              | some reduced => simpa using RingSwitch.asked_of_refused hresult hreduced

/-- What a claim asked of the binary circuit has the answer of the function that was asked. -/
theorem value_of_ask {answer : RingSwitch.Query → F128} {claim : RingSwitch.Claim}
    {rows columns : Array F128} {asked : RingSwitch.Answer}
    (h : claim.ask answer rows columns = some asked) : asked.value = answer asked.query := by
  unfold RingSwitch.Claim.ask at h
  obtain ⟨weights, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- **What is kept of the values of a run's claims is what the function for the binary circuit
answers.** With a function that answers as the key's circuit does, they are the circuit's
answers, and a later run may take them. -/
theorem asked_evaluated (c : Capture) (answer : RingSwitch.Circuit → RingSwitch.Query → F128)
    (setup : RingSwitch.Setup)
    (switch : Option (Except RingSwitch.Refusal RingSwitch.Output)) :
    ∀ found ∈ (c.evaluated answer setup switch).asked,
      found.value = setup.answers answer found.query := by
  intro found hfound
  unfold evaluated at hfound
  cases hreduced : reducedOf switch with
  | none =>
    rw [hreduced] at hfound
    simp [Evaluated.asked] at hfound
  | some reduced =>
    rw [hreduced] at hfound
    have hbinary : ∀ asked ∈ ((reduced.binary.map fun claim =>
        claimValues (setup.answers answer) setup claim
          (Bitz.eqTable F128.mulFast ((f128s (unhex c.tablePoint)).take setup.grid.logRows))
          (Bitz.eqTable F128.mulFast ((f128s (unhex c.tablePoint)).drop setup.grid.logRows))).bind
        (·.asked)).toList, asked.value = setup.answers answer asked.query := by
      intro asked hasked
      obtain ⟨values, hvalues, hasked⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp hasked)
      obtain ⟨claim, -, rfl⟩ := Option.map_eq_some_iff.mp hvalues
      exact value_of_ask hasked
    simp only [Evaluated.asked, List.mem_append, Option.mem_toList] at hfound
    rcases hfound with hfound | hfound
    · exact hbinary found (Option.mem_toList.mpr hfound)
    · rw [Option.bind_some] at hfound
      rw [value_of_ask hfound]
      exact congrFun (RingSwitch.answerOr_eq hbinary) _

end PQZcash.Hinoki.Capture
