module

public import PQZcash.Hinoki.Soundness.Composition.Find.Opening
public import PQZcash.Hinoki.Soundness.Composition.Find.Pairs
public import PQZcash.Hinoki.Soundness.Composition.Find.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Find.Pallas
public import PQZcash.Hinoki.Soundness.Composition.Find.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Find.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Reduction

@[expose] public section

/-!
# The break of a log, found

The classes of the soundness theorems are those of the ties of the five stages, one stage after
another (`classesOf`), and the events are the eight of `pairEvents` and those of the ties
(`pairsOf`). This file joins the finders of the parts into one, `breakFinder`, whose scan
(`breakOf`) returns the break of a log, if it holds one: the witness of the finder of its class
or event, which holds the entry of the log or the two entries, and its place, counted in the
order of the classes and then of the events (`Placed.place`).

Each stage gives a finder of its classes and one of its events. The third stage's are
`pallasStageWaysFinder` and `pallasStageExtraFinder`, the fourth's `bitSumcheckWaysFinder` and
`bitSumcheckExtraFinder`, the fifth's `BitzTie.bitzStageWaysFinder` and
`BitzTie.bitzStageExtraFinder`, the sixth's `RingSwitchTie.sixthWaysFinder` and
`RingSwitchTie.sixthExtraFinder`, the opening's `Opening.waysFinder` and `Opening.extraFinder`,
and the events' `pairsFinder`.
-/

namespace PQZcash.Hinoki.Composition

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- **The finder of a break of the soundness theorems**: the classes of the five stages one after
another, then the eight events of two answers and those of the five stages. -/
def breakFinder (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => Breaks (classesOf scales A P hdomain) (pairsOf scales A P hdomain) log :=
  ((((((pallasStageWaysFinder scales A P hdomain).or
      (bitSumcheckWaysFinder scales A P hdomain)).or
      (BitzTie.bitzStageWaysFinder scales A P hdomain)).or
      (RingSwitchTie.sixthWaysFinder scales A P hdomain)).or
      (Opening.waysFinder (scales := scales) (A := A) P)).or
    (pairsFinder.or (((((pallasStageExtraFinder scales A P hdomain).or
      (bitSumcheckExtraFinder scales A P hdomain)).or
      (BitzTie.bitzStageExtraFinder scales A P hdomain)).or
      (RingSwitchTie.sixthExtraFinder scales A P hdomain)).or
      (Opening.extraFinder (scales := scales) (A := A) P)))).ofIff
    fun log => by
      simp only [Breaks, classesOf, pairsOf, tiedOf, Tied.ofStages, exists_mem_append_bad,
        exists_mem_append_event]

/-- **The break of a log**, if it holds one: the witness of the finder of its class or event,
whose place (`Placed.place`) says which, in the order of the classes and then of the events. -/
def breakOf (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (log : blake3.Log) :
    Option ((breakFinder (scales := scales) (A := A) P hdomain).finder.Witness log) :=
  (breakFinder P hdomain).finder.find log

/-- **The scan returns a break exactly when the log breaks.** -/
theorem isSome_breakOf_iff (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (log : blake3.Log) :
    (breakOf (scales := scales) (A := A) P hdomain log).isSome
      ↔ Breaks (classesOf scales A P hdomain) (pairsOf scales A P hdomain) log :=
  Placed.isSome_find_iff _ log

end PQZcash.Hinoki.Composition
