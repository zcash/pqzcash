module

public import PQZcash.Hinoki.Soundness.Composition.Find.Datum
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck

@[expose] public section

/-!
# A computed test of the set of a mix of the fourth stage, given the datum

The set of a mix (`mixSets`) is the set of the bridge's lemma (`Bitz.Bridge.mixSet`) for the
datum at the state. That set says that every error after the mix's column is zero, with no
bound on the column; an error past the list is zero, so the test looks at the columns of the
list.

* `mixSetTest`, `mixSetTest_iff`: the test of `Bitz.Bridge.mixSet`.
* `mixDataTest`, `mixDataTest_iff`: the test of the set of a datum.
* `mixSetsTest`, `mixSetsTest_iff`: the test of `mixSets`, from a function that gives the datum
  at a state.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The test of the set of a mix** (`Bitz.Bridge.mixSet`), for the errors of the columns and
the mixes before: the error of the mix's column is not zero, every error after it in the list
is zero, and the mixed sum of the errors up to it is zero. -/
def mixSetTest (errors earlier : List Fq2) (mix : Fq2) : Bool :=
  errors.getD earlier.length 0 != 0
    && ((List.range errors.length).all fun k =>
      !decide (earlier.length < k) || errors.getD k 0 == 0)
    && BitSumcheck.dot earlier errors + mix * errors.getD earlier.length 0 == 0

/-- **The test decides the set of a mix.** -/
theorem mixSetTest_iff (errors earlier : List Fq2) (mix : Fq2) :
    mixSetTest errors earlier mix = true ↔ mix ∈ Bitz.Bridge.mixSet errors earlier := by
  unfold mixSetTest Bitz.Bridge.mixSet
  rw [Set.mem_ofPred_eq, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    List.all_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h k hk
    by_cases hlt : k < errors.length
    · have hrow := h k (List.mem_range.mpr hlt)
      rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hrow
      exact hrow.resolve_left (not_not.mpr hk)
    · exact List.getD_eq_default _ _ (not_lt.mp hlt)
  · intro h k _
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
    by_cases hk : earlier.length < k
    · exact .inr (h k hk)
    · exact .inl hk

/-- **The test of the set of a mix for a datum**: the test of the bridge's set, for the errors
of the datum's columns at the bits of the message and the mixes before. -/
def mixDataTest (key : Key) (layout : BitzLayout) (bits : ℕ → Bool) (d : MixData) (c : Fq2) :
    Bool :=
  mixSetTest
    (Bitz.Bridge.columnErrors key.relation d.words layout bits
      (d.columns.toList.map fun column => column.toNat))
    d.earlier c

/-- **The test decides the set of a mix for a datum**, for every datum. -/
theorem mixDataTest_iff (key : Key) (layout : BitzLayout) (bits : ℕ → Bool) (d : MixData)
    (c : Fq2) :
    mixDataTest key layout bits d c = true
      ↔ c ∈ Bitz.Bridge.mixSet
        (Bitz.Bridge.columnErrors key.relation d.words layout bits
          (d.columns.toList.map fun column => column.toNat))
        d.earlier :=
  mixSetTest_iff _ _ c

/-- **The test of the sets of a mix** (`mixSets`), from a function that gives the datum at a
state: a state with a datum is tested with it, and a state without one has an empty set. -/
def mixSetsTest (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (datum? : Transcript → Option MixData) (log : blake3.Log) (s : Transcript) (c : Fq2) :
    Bool :=
  datumTest (datum? s) fun d => mixDataTest key layout (bits log s) d c

/-- **The test decides the sets of a mix**, at a state where `datum?` gives exactly the datum
at the state. -/
theorem mixSetsTest_iff (key : Key) (layout : BitzLayout)
    (bits : blake3.Log → Transcript → ℕ → Bool) {j : ℕ}
    {datum? : Transcript → Option MixData} (log : blake3.Log) {s : Transcript}
    (hdatum : ∀ d, datum? s = some d ↔ MixAt key j s d) (c : Fq2) :
    mixSetsTest key layout bits datum? log s c = true ↔ c ∈ mixSets key layout bits j log s :=
  datumTest_iff hdatum fun d => mixDataTest_iff key layout (bits log s) d c

end PQZcash.Hinoki.Composition
