module

public import PQZcash.Hinoki.Soundness.Composition.Find.Datum
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck
public import PQZcash.Polynomial.RoundTest

@[expose] public section

/-!
# A computed test of the set of a round of the fourth stage, given the datum

The set of the challenge of a round (`roundSets`) is the set of the sumcheck's lemma
(`BitSumcheck.roundSet`) for the datum at the state: `agreeSet` of the round's polynomial
without its pads and the honest polynomial of the product of the extensions of the bits'
weights and of the bits. Both have degree at most 2, so the test is through their values at
three points (`Polynomial.agreeTest`). The honest values are the true claims: sums over the
cube of the products of the two tables' values, which CompPoly's evaluation of a table
computes.

* `roundPoints`, `nodup_roundPoints`: three distinct points of the extension of the fp64
  field.
* `productClaimAt`: the true claim of the product of two tables' extensions after some
  challenges.
* `roundSetOfTest`, `roundSetTest`: the tests of `BitSumcheck.roundSetOf` and
  `BitSumcheck.roundSet`, with `roundSetOfTest_iff` and `roundSetTest_iff`.
* `roundDataTest`, `roundSetsTest`: the test of the set of a datum, and of `roundSets` from a
  function that gives the datum at a state.

The honest values are sums over the whole cube that is left, each term an evaluation of two
tables of the size of the grid: a program, but as much work as the prover's.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64 PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- Three points of the extension of the fp64 field: `0`, `1` and `2`. -/
def roundPoints : List Fq2 := [((0 : ℕ) : Fq2), ((1 : ℕ) : Fq2), ((2 : ℕ) : Fq2)]

/-- The three points are distinct. -/
theorem nodup_roundPoints : roundPoints.Nodup := by
  have hlt : ∀ a : ℕ, a < 3 → a < modulus := fun a ha =>
    Bitz.Bridge.lt_modulus_of_lt_two_pow (bits := 2) (by norm_num) (by omega)
  have hne : ∀ a b : ℕ, a < 3 → b < 3 → a ≠ b → ((a : ℕ) : Fq2) ≠ ((b : ℕ) : Fq2) :=
    fun a b ha hb hab h => hab (Bitz.Bridge.natCast_injOn (hlt a ha) (hlt b hb) h)
  unfold roundPoints
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with h | hmem
    · exact hne 0 1 (by norm_num) (by norm_num) (by norm_num) h
    · exact hne 0 2 (by norm_num) (by norm_num) (by norm_num) (List.mem_singleton.mp hmem)
  · intro hmem
    exact hne 1 2 (by norm_num) (by norm_num) (by norm_num) (List.mem_singleton.mp hmem)

/-- **The true claim of the product of two tables' extensions after the challenges**: the sum,
over the cube of the variables that are left, of the product of the two tables' values. -/
def productClaimAt {n : ℕ} (weights bits : CMlPolynomialEval Fq2 n) (rs : List Fq2) : Fq2 :=
  cubeSum n (fun s => weights.eval (Vector.ofFn s) * bits.eval (Vector.ofFn s)) rs

/-- **The test of the set of a round, for any two tables** (`BitSumcheck.roundSetOf`), through
the values at three points of the polynomial of the round's hidden coefficients and of the
honest polynomial. -/
def roundSetOfTest {n : ℕ} (weights bits : CMlPolynomialEval Fq2 n) (claim : Fq2)
    (rounds : List (QuadraticMessage Fq2)) (earlier : List Fq2) (x : Fq2) : Bool :=
  quadraticRoundTest roundPoints (productClaimAt weights bits) n claim rounds earlier x

/-- **The test decides the set of a round, for any two tables.** -/
theorem roundSetOfTest_iff {n : ℕ} (weights bits : CMlPolynomialEval Fq2 n) (claim : Fq2)
    (rounds : List (QuadraticMessage Fq2)) (earlier : List Fq2) (x : Fq2) :
    roundSetOfTest weights bits claim rounds earlier x = true
      ↔ x ∈ BitSumcheck.roundSetOf weights bits claim rounds earlier :=
  quadraticRoundTest_iff (degreeOf_extension_mul_le weights bits) nodup_roundPoints
    (by decide) (fun s => by rw [map_mul, eval_extension, eval_extension]) claim rounds earlier x

/-- **The test of the set of a round of the stage** (`BitSumcheck.roundSet`), for the committed
message, the proof, the mixes and the challenges of the rounds before. -/
def roundSetTest (r : Relation) (words : Array Fp) (layout : BitzLayout) (bit : ℕ → Bool)
    (proof : BitSumcheckProof) (mixes earlier : List Fq2) (x : Fq2) : Bool :=
  roundSetOfTest (BitSumcheck.weightTable r words mixes layout.grid.logBits)
    (BitSumcheck.dataTable layout bit)
    (BitSumcheck.dot mixes (BitSumcheck.clearColumns layout bit proof.columns.toList))
    (BitSumcheck.clearRounds proof.rounds (BitSumcheck.roundPads layout bit)) earlier x

/-- **The test decides the set of a round of the stage.** -/
theorem roundSetTest_iff (r : Relation) (words : Array Fp) (layout : BitzLayout)
    (bit : ℕ → Bool) (proof : BitSumcheckProof) (mixes earlier : List Fq2) (x : Fq2) :
    roundSetTest r words layout bit proof mixes earlier x = true
      ↔ x ∈ BitSumcheck.roundSet r words layout bit proof mixes earlier :=
  roundSetOfTest_iff _ _ _ _ earlier x

/-- **The test of the set of a round for a datum**: the test of the sumcheck's set, for the
weights, the columns, the rounds, the mixes and the earlier challenges of the datum, at the
bits of the message. -/
def roundDataTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool) (d : RoundData)
    (c : Fq2) : Bool :=
  roundSetTest key.relation d.words layout bits { columns := d.columns, rounds := d.rounds }
    d.mixes d.earlier c

/-- **The test decides the set of a round for a datum**, for every datum. -/
theorem roundDataTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool) (d : RoundData)
    (c : Fq2) :
    roundDataTest key layout bits d c = true
      ↔ c ∈ BitSumcheck.roundSet key.relation d.words layout bits
        { columns := d.columns, rounds := d.rounds } d.mixes d.earlier :=
  roundSetTest_iff _ _ _ _ _ _ _ c

/-- **The test of the sets of the challenge of a round** (`roundSets`), from a function that
gives the datum at a state: a state with a datum is tested with it, and a state without one
has an empty set. -/
def roundSetsTest (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) (datum? : Transcript → Option RoundData)
    (log : blake3.Log) (s : Transcript) (c : Fq2) : Bool :=
  datumTest (datum? s) fun d => roundDataTest key layout (bits log s) d c

/-- **The test decides the sets of the challenge of a round**, at a state where `datum?` gives
exactly the datum at the state. -/
theorem roundSetsTest_iff (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) {i : ℕ}
    {datum? : Transcript → Option RoundData} (log : blake3.Log) {s : Transcript}
    (hdatum : ∀ d, datum? s = some d ↔ RoundAt key i s d) (c : Fq2) :
    roundSetsTest key layout bits datum? log s c = true
      ↔ c ∈ roundSets key layout bits i log s :=
  datumTest_iff hdatum fun d =>
    (roundDataTest_iff key layout (bits log s) d c).trans Finset.mem_coe.symm

end PQZcash.Hinoki.Composition
