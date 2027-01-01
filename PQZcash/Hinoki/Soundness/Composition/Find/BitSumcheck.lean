module

public import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
public import PQZcash.Hinoki.Soundness.Composition.Find.StageData
public import PQZcash.Hinoki.Soundness.Composition.Verifier.MixRoundReplay

@[expose] public section

/-!
# The finders of the fourth stage's classes

The ties of the fourth stage (`bitSumcheckTies`) have the classes of the 25 mixes of the columns
and of the challenges of the rounds of the fp64 bit sumcheck, and no event of their own. This
file gives each class a finder that is computed, and joins them into the stage's two.

* `mixWayFinder` and `roundWayFinder` are the finders of `Find/StageData.lean` (`mixFinder`,
  `roundFinder`) with the datum of a state found by the replay of the third stage and of the
  exchange of the bit sumcheck from the state's history (`mixAt?`, `roundAt?`). The replay
  decides the datum of every state (`mixAt?_eq_some_iff`, `roundAt?_eq_some_iff`), so nothing
  about the state is asked.
* `BitSumcheckClass` names the classes of the stage by data, and `bitSumcheckClasses P` lists the
  names in the order of the stage's ties: the 25 mixes, then a round for each bit of the grid.
  `map_way_bitSumcheckClasses` says that their classes are the stage's, in order, and
  `BitSumcheckClass.finder` is the finder of each.
* The stage's two finders: `bitSumcheckWaysFinder`, of its classes, joined in that order with the
  place of a witness at its class (`Placed.ofNames`), and `bitSumcheckExtraFinder`, of its
  events, of which there are none (`bitSumcheckTies_extra`).

The classes, the sets and the ties are specifications and are not computed: they stand only in
the properties that the finders are for.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## The finder of each class -/

/-- **The finder of the class of a mix of the columns** (`mixWay`): `mixFinder` with the datum of
a state found by the replay of the exchange before the mix. -/
def mixWayFinder (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (j : ℕ) : Finder (mixWay key layout bits j).Bad :=
  mixFinder key layout bits j (mixAt? key j) fun _ _ _ => mixAt?_eq_some_iff

/-- **The finder of the class of the challenge of a round of the bit sumcheck** (`roundWay`):
`roundFinder` with the datum of a state found by the replay of the exchange before the round's
challenge. -/
def roundWayFinder (key : Key) (layout : BitzLayout) (bits : blake3.Log → Transcript → ℕ → Bool)
    (i : ℕ) : Finder (roundWay key layout bits i).Bad :=
  roundFinder key layout bits i (roundAt? key i) fun _ _ _ => roundAt?_eq_some_iff

/-! ## The classes of the stage, by name -/

/-- **A class of the fourth stage, by name**: a mix of the columns, or the challenge of a round
of the bit sumcheck. -/
inductive BitSumcheckClass
  /-- A mix of the columns. -/
  | mix (j : ℕ)
  /-- The challenge of a round. -/
  | round (i : ℕ)

/-- The class that a name stands for. -/
def BitSumcheckClass.way (scales : ℕ) (key : Key) (P : KeyParts key) :
    BitSumcheckClass → Way
  | .mix j => mixWay key P.layout (bitsAt (.original scales) key P.toStageParts) j
  | .round i => roundWay key P.layout (bitsAt (.original scales) key P.toStageParts) i

/-- **The names of the classes of the fourth stage**, in the order of the stage's ties: the 25
mixes of the columns, then a round for each bit of the grid. -/
def bitSumcheckClasses {key : Key} (P : KeyParts key) : List BitSumcheckClass :=
  (List.range 25).map .mix ++ (List.range P.counts.grid.logBits).map .round

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- **The named classes are the classes of the stage's ties, in order.** -/
theorem map_way_bitSumcheckClasses (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitSumcheckClasses P).map (BitSumcheckClass.way scales key P)
      = (bitSumcheckTies (scales := scales) (A := A) P hdomain).ways := by
  simp only [bitSumcheckClasses, List.map_append, List.map_map, Function.comp_def,
    BitSumcheckClass.way]
  rfl

/-- **The classes of the stage's ties are the named classes**, in order. -/
theorem bitSumcheckTies_ways (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitSumcheckTies (scales := scales) (A := A) P hdomain).ways
      = (bitSumcheckClasses P).map (BitSumcheckClass.way scales key P) :=
  (map_way_bitSumcheckClasses P hdomain).symm

/-- **The stage's ties add no event**: its classes are charged the eight events of `pairEvents`
alone. -/
theorem bitSumcheckTies_extra (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (bitSumcheckTies (scales := scales) (A := A) P hdomain).extra = [] :=
  rfl

/-- **The finder of each class of the fourth stage.** -/
def BitSumcheckClass.finder (scales : ℕ) (key : Key) (P : KeyParts key) :
    (c : BitSumcheckClass) → Finder (c.way scales key P).Bad
  | .mix j => mixWayFinder key P.layout (bitsAt (.original scales) key P.toStageParts) j
  | .round i => roundWayFinder key P.layout (bitsAt (.original scales) key P.toStageParts) i

/-! ## The stage's two finders -/

/-- **The finder of the classes of the fourth stage's ties**: the finders of the named classes,
joined in the order of `bitSumcheckClasses`, with the place of a witness at its class. -/
def bitSumcheckWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ w ∈ (bitSumcheckTies (scales := scales) (A := A) P hdomain).ways,
      w.Bad log :=
  (Placed.ofNames (BitSumcheckClass.finder scales key P) (bitSumcheckClasses P)).ofIff
    fun log => by
      rw [bitSumcheckTies_ways, exists_mem_map_bad]

/-- **The finder of the events of the fourth stage's ties**: there are none, so it finds nothing
and has no part. -/
def bitSumcheckExtraFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ B ∈ (bitSumcheckTies (scales := scales) (A := A) P hdomain).extra,
      B log :=
  Placed.empty fun log => by
    rw [bitSumcheckTies_extra]
    exact not_exists_mem_nil_event log

end PQZcash.Hinoki.Composition
