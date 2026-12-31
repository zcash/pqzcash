module

public import PQZcash.Hinoki.Soundness.Beep.Rounds
public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Hinoki.Soundness.Pallas.Stage

@[expose] public section

/-!
# The terms of the verifier's error

`epsilon budget terms pairs` is the bound of the composition
(`PQZcash/Hinoki/Soundness/Composition.lean`), for a list of terms and a number of pair events.
This file gives both for Hinoki's verifier: `terms key`, a function of the key, and `pairs`. It
lists every class of challenges of every stage whose set has a bound below this file, with the
numbers of the key that the class is counted by.

`verifierError key queries budget pairs` is the bound of the verifier's theorem. The game of the
composition asks for the two binding points before each query to the transcript oracle, so its
budget has three queries for each such query of the game. The classes of the fourth, the fifth
and the sixth stage count only the game's own `queries`, and a query counts for one of the
three stages, the largest of what they charge it (`Counts.stageError`): the sum of the terms
of the fourth or of the sixth stage, or for the fifth `Counts.bitzError`, in which the
rounds, the joins and the last block of the product tree have the largest of their terms and
not the sum, since they are sampled at different places of the transcript. The classes of the
third stage and of the opening, and the pair events, count the `budget` (`Counts.error`). It
is at most `epsilon budget (terms key) pairs` (`verifierError_le_epsilon`).

## The classes

`Counts` is what the terms take from a key, `Counts.ofKey?` reads it, and `Counts.classes`
lists the classes in the order of the transcript. A class is a number of challenges, or of
blocks of challenges, with one term. For a grid of `2 ^ r` rows and `2 ^ c` columns:

| Stage | Challenge | Count | Term |
|---|---|---|---|
| 3 | a coordinate of the equations' point | `arity equations` | `pallas 1` |
| 3 | a round of the gate sumcheck | `gateRounds` | `pallas gateDegree` |
| 3 | the sacrifice of a product | `ownSacrifices` | `pallas 1` |
| 3 | the projection | 1 | `pallas factors` |
| 3 | a coordinate of the mix of the batch | `batchRounds` | `pallas 1` |
| 3 | a round of the batch | `batchRounds` | `pallas 2` |
| 3 | the sacrifice of the batch | 1 if batched | `pallas 1` |
| 3 | the batch of the forms | 1 | `pallas forms` |
| 4 | the mix of a column | 25 | `bytes16 1` |
| 4 | a round | `r + c` | `bytes16 (3 * 2) 10` |
| 5 | the three primes | 1 | `primes` |
| 5 | the root point | 1 | `block (c + 2) (2 (c + 2))` |
| 5 | a round, a sacrifice or a join of a layer | `scalars` | `block 1 2` |
| 5 | the last block | 1 | `block (4 (r + 1)) (8 (r + 1))` |
| 6 | the gates' point | 1, or 0 for one gate | `block n n` |
| 6 | a round over the products | `arity products` | `block 1 2` |
| 6 | the sacrifice | 1 | `block 1 1` |
| 6 | the join | 1 | `block 1 2` |
| 6 | the block of four | 1 | `block 4 1` |
| 6 | the weights of the bound bits | 1 if placed apart | `bytes16 1` |
| 6 | the scalar of the batch | 1 | `bytes16 1` |
| 6 | a round of the opening's sumcheck | `r + c` | `block 1 2` |
| 6 | the 128 weights of the packing | 1 | `block 128 128` |
| 6 | the last scalar | 1 | `block 1 1` |
| 7 | a round of the opening | 1 each | `⟨setSize, space, work⟩` |

The comment at each class, in the definitions below, names the set and the lemma that bounds
it. For the opening's rounds that is `Beep.RoundByRound`, which
`Beep.Analysis.roundByRound_of_policy?` proves for the policy of a key. The third stage's products
are checked in one batch from four of them on (`PallasLayout.batched`): then `ownSacrifices` is 0
and `batchRounds` is `arity products`, and without a batch `ownSacrifices` is the number of products
and `batchRounds` is 0. The classes of the binary circuit, from the gates' point to the scalar of
the batch, are there for a key with a binary circuit, and `n` is `arity gates`. The opening's rounds
are `Beep.rounds`, with `Beep.Round.setSize`, `Beep.Round.space` and `Beep.Round.work`.

## How a term is taken

* One challenge whose set has at most `n` elements has `n` over the number of values of what
  the transcript samples: `Term.bytes16 n` for 16 bytes, and `Term.pallas n` for 64 bytes that
  are reduced modulo the order of the Pallas base field.
* A block of `k` challenges behind its proof of work (`Bitz.challenge`) has `Term.block k m`:
  the set of the block is a set of points of density `m / 2 ^ 128` at most, and the work is
  `arity (3 * k)` bits. Where every coordinate has a set of its own, of at most `n` elements,
  for the coordinates before it, `m` is `k * n`: so the root point, the last block of the
  product tree and the 128 weights of the packing. Where the set is of points, `m` is what the
  lemma gives: `arity gates` for the gates' point, and 1 for a hyperplane. One challenge behind
  its proof of work (`Bitz.scalar`) is a block of one.
* The weights of the bound bits are a block with no proof of work, which the keyed oracle
  expands from a sampled seed.
* The three primes are taken together (`Term.primes`): the stage's equation fails only if all
  three are among the at most four primes of the set.
* A round of the opening has the two numbers of its error, and its work.
* A round of the fourth stage comes behind a proof of work of the circuit transcript
  (`Transcript.checkCircuitWork`), of 10 bits, and its term has that work. Its challenge is the
  first of at most `BitSumcheck.sampleAttempts` samples that is an element, and the term
  counts the set once for each sample
  (`PQZcash/Hinoki/Soundness/Composition/CircuitWork.lean`).

The challenges of the third stage that come behind a proof of work of the circuit transcript
(`Pallas.grind`) have their terms with no work.

## The pair events

`pairs` counts the events of two queries that the bound allows for, each of chance
`pairError budget` at most. Its docstring names them.

## What is here, and what is not

Definitions, which evaluate, and the identity `Class.sum_error_terms`: the errors of the terms
of classes sum to each class's count times the error of its term.
Nothing here is a probability. That each class has the chance of its term, and each pair event
that of `pairError`, is what the ties of the stages prove, class by class.

The classes of the third stage are those of its lemma, `equationsHold_or_pallasWrong`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Steps.lean`). `Counts.forms_eq_formCount` says
that the number of forms is the lemma's `Pallas.formCount`.
-/

namespace PQZcash.Hinoki.Composition

open scoped NNRat

/-! ## Classes -/

/-- **A class of challenges**: `count` challenges, or blocks of challenges, each with the term
`term`. -/
structure Class where
  /-- The number of challenges, or of blocks, of the class. -/
  count : ℕ
  /-- The term of each. -/
  term : Term

/-- The terms of a list of classes: the term of each class, as many times as its count. -/
def Class.terms (classes : List Class) : List Term :=
  classes.flatMap fun c => List.replicate c.count c.term

/-- The terms of two lists of classes are the terms of the first and then of the second. -/
theorem Class.terms_append (a b : List Class) :
    Class.terms (a ++ b) = Class.terms a ++ Class.terms b :=
  List.flatMap_append

/-- The errors of the terms of a list of classes sum to each class's count times the error of
its term. -/
theorem Class.sum_error_terms (classes : List Class) :
    ((Class.terms classes).map Term.error).sum
      = (classes.map fun c => (c.count : ℚ≥0) * c.term.error).sum := by
  induction classes with
  | nil => rfl
  | cons c classes ih =>
    rw [Class.terms, List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons]
    exact congrArg _ ih

/-! ## The terms of a block and of the primes -/

/-- **The term of a block of `coordinates` challenges behind its proof of work**
(`Bitz.challenge`), elements of the field with `2 ^ 128` elements, for sets of points of density
`set / 2 ^ 128` at most. The work is `arity (3 * coordinates)` bits. -/
def Term.block (coordinates set : ℕ) : Term := Term.bytes16 set (arity (3 * coordinates))

/-- **The term of the three primes of the fifth stage**, taken together. A prime is the first
of at most `Bitz.primeAttempts` candidates that passes, and a candidate is 8 sampled bytes with
the top and the bottom bit set, so 4 strings of 8 bytes give each candidate. The primes are
three different ones of a set of at most four (`Bitz.Bridge.ncard_primeSet_residual_le`), which
is `4 * 3 * 2` choices. -/
def Term.primes : Term := ⟨24 * (4 * Bitz.primeAttempts) ^ 3, (2 ^ 64) ^ 3, 0⟩

/-! ## The counts of a key -/

/-- What the terms take from a binary circuit. -/
structure BinaryCounts where
  /-- The number of gates. -/
  gates : ℕ
  /-- The number of gates that have a product. -/
  products : ℕ
  /-- Whether the circuit is placed apart from the arithmetic witness, with bound bits. -/
  placed : Bool

/-- **What the terms take from a key.** -/
structure Counts where
  /-- The number of equations of the compiled circuit. -/
  equations : ℕ
  /-- The number of rounds of the gate sumcheck. -/
  gateRounds : ℕ
  /-- Bound on the number of bad field samples in one gate round. This is
  the degree times the multiplicity of the challenge map, one for Halo 2. -/
  gateDegree : ℕ
  /-- The number of products that are left to check after the gate sumcheck. -/
  products : ℕ
  /-- The number of factors of the terminal products of the gate sumcheck, which is the number
  of values that the projection takes. -/
  factors : ℕ
  /-- The witness grid. -/
  grid : Grid
  /-- The binary circuit, if the key has one. -/
  binary : Option BinaryCounts
  /-- The policy of the opening. -/
  policy : Beep.Policy

/-- **The counts of a key**: of its compiled circuit, of the grid and the binary circuit that
the sixth stage takes from it (`Key.ringSwitchSetup?`), and its policy (`Key.policy?`). It is
`none` for a key without one of the two, for which the verifier accepts nothing. -/
def Counts.ofKey? (key : Key) : Option Counts :=
  key.ringSwitchSetup?.bind fun setup =>
    key.policy?.map fun policy =>
      { equations := key.relation.equations.size
        gateRounds := key.relation.gateRounds
        gateDegree := key.relation.gateBound
        products := key.relation.pallasLayout.products
        factors := key.relation.gateDegrees.sum
        grid := setup.grid
        binary := setup.circuit.map fun c =>
          { gates := c.gates, products := c.products, placed := c.placement.isSome }
        policy := policy }

namespace Counts

/-! ## The classes of each stage -/

/-- Whether the products that are left are checked in one batch (`PallasLayout.batched`). -/
def batched (c : Counts) : Bool := 4 ≤ c.products

/-- The number of products of the third stage that have a sacrifice of their own: every product
that is left, without a batch, and none with one. -/
def ownSacrifices (c : Counts) : ℕ := if c.batched then 0 else c.products

/-- The number of coordinates of the mix of the third stage's batch of products, which is also
the number of rounds of its sumcheck: one for each bit of a product's index, and none without a
batch. -/
def batchRounds (c : Counts) : ℕ := if c.batched then arity c.products else 0

/-- The number of forms that the third stage batches at its end (`Pallas.formCount`). A
product adds two for its operands, and three more with a sacrifice of its own. The gate
sumcheck adds one. The check in one batch adds a product with its sacrifice, and one. -/
def forms (c : Counts) : ℕ := if c.batched then 2 * c.products + 7 else 5 * c.products + 1

/-- **The classes of the third stage**, the masked Pallas reduction, whose challenges are 64
bytes modulo the order of the Pallas base field. They are the sets of the stage's lemma,
`equationsHold_or_pallasWrong`. -/
def pallas (c : Counts) : List Class :=
  [ -- A coordinate of the point that batches the equations (`Relation.batch`):
    -- `Pallas.foldSet`, of one element at most (`Pallas.card_foldSet_le_one`).
    ⟨arity c.equations, Term.pallas 1⟩,
    -- A round of the gate sumcheck (`Pallas.gateRounds`): `gateRoundSetAt`, of at most as
    -- many elements as the degree (`card_gateRoundSetAt_le`).
    ⟨c.gateRounds, Term.pallas c.gateDegree⟩,
    -- The sacrifice of a product that has its own (`Pallas.sacrifice`, in `Pallas.mul`):
    -- `Pallas.sacrificeSet`, of one element (`Pallas.card_sacrificeSet`).
    ⟨c.ownSacrifices, Term.pallas 1⟩,
    -- The challenge of the projection onto the slots (`Pallas.project`):
    -- `Pallas.projectionSet`, of at most as many elements as the terminal products have
    -- factors (`Pallas.card_projectionSet_le_gateDegrees`).
    ⟨1, Term.pallas c.factors⟩,
    -- A coordinate of the mix of the batch of products (`Pallas.checkBatchedProducts`):
    -- `Pallas.foldSet` of the triples' errors, of one element at most
    -- (`Pallas.card_foldSet_le_one`).
    ⟨c.batchRounds, Term.pallas 1⟩,
    -- A round of the batch's sumcheck: `batchRoundSetAt`, of two elements at most
    -- (`card_batchRoundSetAt_le`).
    ⟨c.batchRounds, Term.pallas 2⟩,
    -- The one sacrifice of the batch: `Pallas.sacrificeSet`, of one element
    -- (`Pallas.card_sacrificeSet`).
    ⟨if c.batched then 1 else 0, Term.pallas 1⟩,
    -- The batch of the forms (`Pallas.batchChecks`): `Pallas.batchSet`, of at most as many
    -- elements as there are forms (`Pallas.card_batchSet_le_of_size`).
    ⟨1, Term.pallas c.forms⟩ ]

/-- **The classes of the fourth stage**, the fp64 bit sumcheck, whose challenges are 16 bytes
that are an element of the extension of the fp64 field. -/
def bitSumcheck (c : Counts) : List Class :=
  [ -- The mix of one of the 25 columns: `Bitz.Bridge.mixSet`, of one element at most
    -- (`Bitz.Bridge.ncard_mixSet_le`).
    ⟨25, Term.bytes16 1⟩,
    -- A round, one for each bit of an address in the grid: `BitSumcheck.roundSet`, of two
    -- elements at most (`BitSumcheck.card_roundSet_le`), for each of the samples that the
    -- challenge may take, behind the round's proof of work of 10 bits.
    ⟨c.grid.logBits, Term.bytes16 (BitSumcheck.sampleAttempts * 2) 10⟩ ]

/-- The number of challenges of the layers of the product tree that are sampled one by one:
the rounds of each layer, its sacrifice and its join. -/
def scalars (c : Counts) : ℕ :=
  (Bitz.layerRounds c.grid).sum + 2 * (Bitz.layerRounds c.grid).length

/-- **The classes of the fifth stage**, the BitZ reduction. Its challenges but the primes are
elements of the field with `2 ^ 128` elements, in blocks behind proofs of work. Each has a set
of two elements at most, for the challenges before it: the sets of
`Bitz.ProductTree.forestSets`, with the bounds `ncard_pointBad_le`, `ncard_roundBad_le`,
`ncard_joinBad_le` and `ncard_batchBad_le` of that namespace and
`RingSwitch.Gates.card_sacrificeSet_le`. -/
def bitz (c : Counts) : List Class :=
  [ -- The three primes: `Bitz.Bridge.primeSet`, of four primes at most
    -- (`Bitz.Bridge.ncard_primeSet_residual_le`).
    ⟨1, Term.primes⟩,
    -- The root point: a block of a coordinate for each bit of a column's index and two more.
    ⟨1, Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))⟩,
    -- A round, a sacrifice or a join of a layer: a block of one.
    ⟨c.scalars, Term.block 1 2⟩,
    -- The last block: four challenges for each layer.
    ⟨1, Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))⟩ ]

/-- **What the classes of the fifth stage charge a query of the stage together.** The terms of
the primes, of the root point and of the sacrifice challenge of each layer are summed. A round
and a join of a layer and the last block are sampled from states at different places of the
transcript, so a query is charged for one of them: the larger of the term of a round or a join
and the term of the last block. -/
def bitzError (c : Counts) : ℚ≥0 :=
  Term.primes.error
    + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
    + (Bitz.layerRounds c.grid).length * (Term.block 1 2).error
    + max (Term.block 1 2).error
      (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error

end Counts

/-- **The classes of the binary circuit**, in the sixth stage: the sumcheck over the products
of its gates, the weights of its bound bits, and the scalar that batches its claim with the
arithmetic one. -/
def BinaryCounts.classes (b : BinaryCounts) : List Class :=
  [ -- The point that batches the gates, a block of `arity gates` coordinates, which is empty
    -- for one gate: `RingSwitch.Gates.gateSet`, of density `arity gates / 2 ^ 128` at most
    -- (`RingSwitch.Gates.card_gateSet_mul_le`).
    ⟨if arity b.gates = 0 then 0 else 1, Term.block (arity b.gates) (arity b.gates)⟩,
    -- A round over the products: `RingSwitch.Gates.roundSet`, of two elements at most
    -- (`RingSwitch.Gates.card_roundSet_le`).
    ⟨arity b.products, Term.block 1 2⟩,
    -- The sacrifice: `RingSwitch.Gates.sacrificeSet`, of one element at most
    -- (`RingSwitch.Gates.card_sacrificeSet_le`).
    ⟨1, Term.block 1 1⟩,
    -- The challenge that joins the children with the linear term: `RingSwitch.Gates.joinSet`,
    -- of two elements at most (`RingSwitch.Gates.card_joinSet_le`).
    ⟨1, Term.block 1 2⟩,
    -- The block of four that batches the forms of the end: a `RingSwitch.Gates.hyperplane`, of
    -- density `1 / 2 ^ 128` at most (`RingSwitch.Gates.card_hyperplane_mul_le`).
    ⟨1, Term.block 4 1⟩,
    -- The weights of the bound bits, for a circuit that is placed apart: a hyperplane too.
    -- They have no proof of work, and the keyed oracle expands them from a sampled seed.
    ⟨if b.placed then 1 else 0, Term.bytes16 1⟩,
    -- The scalar that batches the two claims, with no proof of work:
    -- `RingSwitch.Packing.batchSet`, of one element at most
    -- (`RingSwitch.Packing.card_batchSet_le`).
    ⟨1, Term.bytes16 1⟩ ]

/-- **The term of a round of the opening**: the most challenges of its set, the number of values
of its challenge, and the bits of the proof of work in front of it. `Counts.opening` has these
three numbers for each round. -/
def roundTerm (p : Beep.Policy) (round : Beep.Round) : Term :=
  ⟨round.setSize p, round.space p, round.work p⟩

namespace Counts

/-- **The classes of the ring switch**, the second part of the sixth stage: the opening's
sumcheck and the trace packing. -/
def ringSwitch (c : Counts) : List Class :=
  [ -- A round of the opening's sumcheck, one for each bit of an address in the grid:
    -- `RingSwitch.Gates.roundSet`, of two elements at most
    -- (`RingSwitch.Gates.card_roundSet_le`).
    ⟨c.grid.logBits, Term.block 1 2⟩,
    -- The 128 weights of the trace packing, one block: each has `RingSwitch.Packing.weightSet`,
    -- of one element at most for the weights before it (`RingSwitch.Packing.card_weightSet_le`).
    ⟨1, Term.block 128 128⟩,
    -- The last scalar: `RingSwitch.Packing.scalarSet`, of one element at most
    -- (`RingSwitch.Packing.card_scalarSet_le`).
    ⟨1, Term.block 1 1⟩ ]

/-- **The classes of the opening**: one for each round of `Beep.rounds`, with the two numbers of
the round's error and its work. That the sets are no larger is `Beep.RoundByRound`, which
`Beep.Analysis.roundByRound_of_policy?` proves for the policy of a key. -/
def opening (c : Counts) : List Class :=
  (Beep.rounds c.policy).map fun round =>
    ⟨1, ⟨round.setSize c.policy, round.space c.policy, round.work c.policy⟩⟩

/-- **The classes of the verifier**, in the order of the transcript. -/
def classes (c : Counts) : List Class :=
  c.pallas ++ c.bitSumcheck ++ c.bitz ++ (c.binary.map BinaryCounts.classes).getD []
    ++ c.ringSwitch ++ c.opening

/-- The terms of the classes. -/
def terms (c : Counts) : List Term := Class.terms c.classes

/-- **The classes whose chance counts the budget**, with the queries of the binding points:
those of the third stage and of the opening, in the order of the transcript. -/
def thrice (c : Counts) : List Class :=
  c.pallas ++ c.opening

/-- **The largest of what the fourth, the fifth and the sixth stage charge a query.** A query
of the game samples in the transcript of one stage, so it is charged the classes of one of the
three at most. The fourth and the sixth stage charge the sum of their terms, and the fifth
`bitzError`, which is less than the sum of its terms. -/
def stageError (c : Counts) : ℚ≥0 :=
  max (max ((Class.terms c.bitSumcheck).map Term.error).sum c.bitzError)
    ((Class.terms ((c.binary.map BinaryCounts.classes).getD [] ++ c.ringSwitch)).map
      Term.error).sum

/-- **The verifier's error for the counts of a key**, for `queries` queries of the game and a
`budget` that has two more for each of its queries to the transcript oracle, the queries of
the binding points. The classes of the fourth, the fifth and the sixth stage count the queries
of the game, and a query counts for one of the three stages, the largest of what they charge
(`stageError`): a challenge of a stage is sampled in the context of the stage's transcript, and
no answer to a query of the binding points is one. The classes of the third stage and of the
opening, and the events of two answers, count the budget, in the formula for ε. -/
def error (c : Counts) (queries budget pairs : ℕ) : ℚ≥0 :=
  queries * c.stageError + epsilon budget (Class.terms c.thrice) pairs

/-- The error with the events of two answers is the error without them and `pairError budget`
for each. -/
theorem error_zero_add (c : Counts) (queries budget pairs : ℕ) :
    c.error queries budget 0 + pairs * pairError budget = c.error queries budget pairs := by
  simp only [error, epsilon, Nat.cast_zero, zero_mul, add_zero, add_assoc]

/-- **What the fifth stage charges a query is at most the sum of its terms**: the larger of
two terms is at most both, and each layer has a round and a join beside its sacrifice
challenge. -/
theorem bitzError_le (c : Counts) : c.bitzError ≤ ((Class.terms c.bitz).map Term.error).sum := by
  have hlayers : (Bitz.layerRounds c.grid).length + 1 ≤ c.scalars := by
    simp only [scalars, Bitz.layerRounds, List.length_cons, List.length_map, List.length_range]
    omega
  have hscalars : ((Bitz.layerRounds c.grid).length : ℚ≥0) + 1 ≤ c.scalars := by
    exact_mod_cast hlayers
  have hsum : ((Class.terms c.bitz).map Term.error).sum
      = Term.primes.error
        + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
        + c.scalars * (Term.block 1 2).error
        + (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error := by
    simp only [Class.terms, bitz, List.flatMap_cons, List.flatMap_nil, List.replicate_one,
      List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.map_append, List.map_replicate, List.sum_cons, List.sum_append, List.sum_replicate,
      List.sum_nil, nsmul_eq_mul, add_zero]
    ring
  rw [hsum, bitzError]
  calc Term.primes.error
        + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
        + (Bitz.layerRounds c.grid).length * (Term.block 1 2).error
        + max (Term.block 1 2).error
          (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error
      ≤ Term.primes.error
        + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
        + (Bitz.layerRounds c.grid).length * (Term.block 1 2).error
        + ((Term.block 1 2).error
          + (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error) :=
        add_le_add le_rfl (max_le le_self_add le_add_self)
    _ = Term.primes.error
        + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
        + (((Bitz.layerRounds c.grid).length : ℚ≥0) + 1) * (Term.block 1 2).error
        + (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error := by
        ring
    _ ≤ Term.primes.error
        + (Term.block (c.grid.logColumns + 2) (2 * (c.grid.logColumns + 2))).error
        + c.scalars * (Term.block 1 2).error
        + (Term.block (4 * (c.grid.logRows + 1)) (2 * (4 * (c.grid.logRows + 1)))).error :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hscalars zero_le)) le_rfl

/-- **Counting every class with the budget is no less.** The error is at most the formula for
ε at the budget and all the terms, when the queries are at most the budget: the largest of
what three stages charge is at most the three sums together. -/
theorem error_le_epsilon (c : Counts) {queries budget : ℕ} (h : queries ≤ budget) (pairs : ℕ) :
    c.error queries budget pairs ≤ epsilon budget c.terms pairs := by
  have hsum : (c.terms.map Term.error).sum
      = ((Class.terms c.bitSumcheck).map Term.error).sum
        + ((Class.terms c.bitz).map Term.error).sum
        + ((Class.terms ((c.binary.map BinaryCounts.classes).getD [] ++ c.ringSwitch)).map
          Term.error).sum
        + ((Class.terms c.thrice).map Term.error).sum := by
    simp only [terms, classes, thrice, Class.terms_append, List.map_append, List.sum_append]
    ring
  have hmax : c.stageError
      ≤ ((Class.terms c.bitSumcheck).map Term.error).sum
        + ((Class.terms c.bitz).map Term.error).sum
        + ((Class.terms ((c.binary.map BinaryCounts.classes).getD [] ++ c.ringSwitch)).map
          Term.error).sum :=
    max_le (max_le (le_self_add.trans le_self_add)
      (c.bitzError_le.trans (le_add_self.trans le_self_add))) le_add_self
  have hle : (queries : ℚ≥0) ≤ budget := Nat.cast_le.mpr h
  calc c.error queries budget pairs
      ≤ budget * (((Class.terms c.bitSumcheck).map Term.error).sum
            + ((Class.terms c.bitz).map Term.error).sum
            + ((Class.terms ((c.binary.map BinaryCounts.classes).getD [] ++ c.ringSwitch)).map
              Term.error).sum)
          + epsilon budget (Class.terms c.thrice) pairs :=
        add_le_add (mul_le_mul hle hmax zero_le zero_le) le_rfl
    _ = epsilon budget c.terms pairs := by
        rw [epsilon, epsilon, hsum]
        ring

end Counts

/-! ## The counts of the third stage are those of its lemma -/

/-- The counts of a key have the products of the key's layout, and say as the layout does
whether they are checked in one batch. -/
theorem Counts.batched_of_ofKey? {key : Key} {c : Counts} (h : Counts.ofKey? key = some c) :
    c.products = key.relation.pallasLayout.products
      ∧ c.batched = key.relation.pallasLayout.batched := by
  unfold Counts.ofKey? at h
  obtain ⟨setup, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨policy, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl⟩

/-- **The forms of the counts are those of the stage's lemma**: `Counts.forms` is
`Pallas.formCount` of the key's layout, which bounds the set of the batch of the forms. -/
theorem Counts.forms_eq_formCount {key : Key} {c : Counts} (h : Counts.ofKey? key = some c) :
    c.forms = Pallas.formCount key.relation.pallasLayout := by
  obtain ⟨hproducts, hbatched⟩ := Counts.batched_of_ofKey? h
  unfold Counts.forms Pallas.formCount
  rw [hbatched, hproducts]
  cases key.relation.pallasLayout.batched <;> simp

/-! ## The terms and the pair events of the verifier -/

/-- **The terms of the verifier's error for a key**: the terms of the classes of its counts,
and none for a key without counts, for which the verifier accepts nothing. -/
def terms (key : Key) : List Term := ((Counts.ofKey? key).map Counts.terms).getD []

/-- **The verifier's error for a key**: `Counts.error` of its counts, and the formula for ε
with no term for a key without counts, for which the verifier accepts nothing. -/
def verifierError (key : Key) (queries budget pairs : ℕ) : ℚ≥0 :=
  ((Counts.ofKey? key).map fun c => c.error queries budget pairs).getD (epsilon budget [] pairs)

/-- The verifier's error for a key with counts is the error for the counts. -/
theorem verifierError_eq {key : Key} {c : Counts} (h : Counts.ofKey? key = some c)
    (queries budget pairs : ℕ) :
    verifierError key queries budget pairs = c.error queries budget pairs := by
  rw [verifierError, h]
  rfl

/-- The verifier's error with the events of two answers is the error without them and
`pairError budget` for each. -/
theorem verifierError_zero_add (key : Key) (queries budget pairs : ℕ) :
    verifierError key queries budget 0 + pairs * pairError budget
      = verifierError key queries budget pairs := by
  unfold verifierError
  cases Counts.ofKey? key with
  | none => simp [epsilon]
  | some c => exact c.error_zero_add queries budget pairs

/-- **Counting every class with the budget is no less.** The verifier's error is at most the
formula for ε at the budget and the terms of the key, when the queries are at most the
budget. -/
theorem verifierError_le_epsilon (key : Key) {queries budget : ℕ} (h : queries ≤ budget)
    (pairs : ℕ) : verifierError key queries budget pairs ≤ epsilon budget (terms key) pairs := by
  unfold verifierError terms
  cases Counts.ofKey? key with
  | none => exact le_rfl
  | some c => exact c.error_le_epsilon h pairs

/-- **The number of pair events of the verifier's error.** Each is an event of two queries, of
chance `pairError budget` at most:

1. two answers of the transcript oracle agree in their first 32 bytes, as two contexts or the
   digests of two proofs of work do (`halfCollision_prob_le`);
2. a proof of work is hashed before the digest or the seed that it is for
   (`workGuess_prob_le`);
3. two leaves of a Merkle tree have the same hash;
4. two nodes of a Merkle tree have the same hash;
5. a Merkle hash is the root that a transcript absorbed in an earlier query;
6. a Merkle hash is the left half of a node that was hashed earlier;
7. a Merkle hash is the right half of such a node;
8. a transcript samples, as the seed of the weights of the bound bits, a seed that the keyed
   oracle was asked for before.

Each is a property of a log, and its chance is bounded for any computation with a budget
(`pairEvents`, `pairEvents_le` in `PQZcash/Hinoki/Soundness/Composition/Verifier/Pairs.lean`).
The opening's second root is not among them: a Merkle hash that is that root is one more
event. -/
def pairs : ℕ := 8

/-! ## The terms at some counts

The classes evaluate in the kernel. The counts here are not those of a key: a grid of `2 ^ 7`
rows and `2 ^ 13` columns, a binary circuit that is placed apart, and the policy of the Rust's
tests (`Beep.testPolicy`). -/

/-- Counts with the policy of the Rust's tests. -/
def testCounts : Option Counts :=
  Beep.testPolicy.map fun policy =>
    { equations := 1000, gateRounds := 10, gateDegree := 3, products := 12, factors := 30
      grid := { logRows := 7, logColumns := 13 }
      binary := some { gates := 300, products := 200, placed := true }
      policy := policy }

/-- At these counts there are 51 classes, of 306 challenges and blocks. -/
example :
    testCounts.map (fun c => (c.classes.length, c.terms.length)) = some (51, 306) := by
  decide +kernel

end PQZcash.Hinoki.Composition
