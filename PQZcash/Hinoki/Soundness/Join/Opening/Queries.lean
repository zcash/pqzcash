module

public import PQZcash.Hinoki.Soundness.Join.Opening.Log

@[expose] public section

/-!
# The queries that an accepted opening asks

A break of the Merkle extraction is a statement about the queries of a Merkle check. The
composition bounds chances over the log of a run, so it needs those queries in the log. This
file proves that an accepted opening for a key asks them: the queries of the two checks, of the
rows of the first level against the claim's root and of the rows of the second against the root
that the exchange read, are queries of the stage (`mem_queries_of_firstCheck`,
`mem_queries_of_secondCheck`).

So a log that holds the queries of the stage holds the queries of the two checks.

## What is proved, and what is not

Proved: the two checks' queries and the two queries of the binding points are queries of an
accepted stage.

Not proved here: which query of the stage samples each challenge of the exchange, and that the sets
of the exchange are fixed before those queries. The second needs the two queries of the binding
points before the first query of the opening's transcript, which nothing makes an adversary do. The
composition proves both for the game that asks for the binding points first
(`Composition.Opening.openingStageTies`, in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Final.lean`).
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)
open PQZcash.Hinoki.Step (asked asked_bind mem_asked_bind_left mem_asked_bind_right)

/-! ## The queries of a step -/

/-- A computation with the oracles, as a step of the exchange, asks its own queries. -/
theorem asked_lift {α : Type} (c : Blake3Comp α) (O : blake3.Tables) (e : Exchange) :
    asked (liftM c : Step α) O e = c.queries O := by
  induction c with
  | pure a => rfl
  | query i t k ih => exact congrArg (List.cons _) (ih (O i t))

/-! ## The Merkle checks of the exchange -/

/-- **The queries of a level ask the queries of its Merkle check**, for the opening that the
level accepted. -/
theorem mem_asked_queries {O : blake3.Tables} {attempts queryWork : ℕ} {security : Security}
    {root : Digest} {foldPoint : List F128} {claim : F128}
    {rows : List ℕ → Step (List (List F128))} {e last : Exchange} {opening : Merkle.Opening}
    (h : (queries attempts queryWork security root foldPoint claim rows).result O e
      = .ok (opening, last))
    {x : blake3.Query} (hx : x ∈ (opening.verify root security.positions.log2).queries O) :
    x ∈ asked (queries attempts queryWork security root foldPoint claim rows) O e := by
  unfold queries at h ⊢
  obtain ⟨worked, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨indices, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨recorded, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨opened, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨siblings, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨salts, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  dsimp only at h ⊢
  refine mem_asked_bind_left ?_
  obtain ⟨authentic, state', -, h⟩ := Step.of_result_bind h
  obtain ⟨checked, state'', -, h⟩ := Step.of_result_bind h
  split at h
  · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [asked_lift, h.1]
    exact hx
  · rw [result_refuseFor] at h
    exact absurd h (by simp)

/-- **An accepted exchange asks the queries of the first level's Merkle check**: the check of
the rows that it opened against the claim's root. -/
theorem mem_asked_exchange_first {O : blake3.Tables} {attempts : ℕ} {p : Policy}
    {first second : Security} {claim : PackedClaim} {extended bindingPoints : List F128}
    {e last : Exchange} {m : Messages}
    (h : (exchange (· * ·) attempts p first second claim extended bindingPoints).result O e
      = .ok (m, last))
    {x : blake3.Query}
    (hx : x ∈ (m.folded.opening.verify claim.root first.positions.log2).queries O) :
    x ∈ asked (exchange (· * ·) attempts p first second claim extended bindingPoints) O e := by
  unfold exchange at h ⊢
  dsimp only at h ⊢
  obtain ⟨worked, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨batch, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨firstFolds, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨roots, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨pinPoints, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨pinClaims, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨firstOpening, state', hfirstQueries, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_left ?_
  obtain ⟨joined, state', -, h⟩ := Step.of_result_bind h
  obtain ⟨join, state', -, h⟩ := Step.of_result_bind h
  obtain ⟨secondFolds, state', -, h⟩ := Step.of_result_bind h
  obtain ⟨final, state', -, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · obtain ⟨secondOpening, state', -, h⟩ := Step.of_result_bind h
    obtain ⟨current, state', -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1] at hx
      exact mem_asked_queries hfirstQueries hx
    · rw [result_refuseFor] at h
      exact absurd h (by simp)

/-- **An accepted exchange asks the queries of the second level's Merkle check**: the check of
the rows that it opened against the root that it read. -/
theorem mem_asked_exchange_second {O : blake3.Tables} {attempts : ℕ} {p : Policy}
    {first second : Security} {claim : PackedClaim} {extended bindingPoints : List F128}
    {e last : Exchange} {m : Messages}
    (h : (exchange (· * ·) attempts p first second claim extended bindingPoints).result O e
      = .ok (m, last))
    {x : blake3.Query}
    (hx : x ∈ (m.opening.verify m.folded.root second.positions.log2).queries O) :
    x ∈ asked (exchange (· * ·) attempts p first second claim extended bindingPoints) O e := by
  unfold exchange at h ⊢
  dsimp only at h ⊢
  obtain ⟨worked, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨batch, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨firstFolds, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨roots, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨pinPoints, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨pinClaims, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨firstOpening, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨joined, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨join, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨secondFolds, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  obtain ⟨final, state, hstep, h⟩ := Step.of_result_bind h
  refine mem_asked_bind_right hstep ?_
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · rename_i hopens
    simp only [hopens]
    obtain ⟨secondOpening, state', hsecondQueries, h⟩ := Step.of_result_bind h
    refine mem_asked_bind_left ?_
    obtain ⟨current, state', -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1] at hx
      exact mem_asked_queries hsecondQueries hx
    · rw [result_refuseFor] at h
      exact absurd h (by simp)

/-! ## The queries of the stage -/

/-- A query of the exchange is a query of the stage that runs it. -/
theorem mem_queries_beepOpening_of_asked {O : blake3.Tables} {key : Key} {b : Bounds}
    {policy : Policy} (hpolicy : key.policy? = some policy) {claim : PackedClaim} {stream : List UInt8}
    {extended : Array F128}
    (hextend : Mask.extend (· * ·) policy.maskLayout (blake3Mixer claim.mixerSeed) b.scales
      claim.weights = .ok extended)
    {x : blake3.Query}
    (hx : x ∈ asked
      (exchange (· * ·) b.samples policy policy.firstSecurity policy.secondSecurity claim
        extended.toList ((bindingPoints policy claim).runTables O).points) O
      { start stream with
        transcript := (Transcript.new .opening).absorbAll (header policy claim extended.toList) }) :
    x ∈ (key.beepOpeningWithin b claim stream).queries O := by
  unfold Key.beepOpeningWithin
  simp only [hpolicy, queries_bind, queries_pure, List.append_nil]
  rw [F128.mulFast_eq_mul]
  unfold runExchange
  simp only [hextend, queries_bind, queries_pure, List.append_nil]
  exact List.mem_append_right _ hx

/-- **An accepted stage asks the queries of the first level's Merkle check.** -/
theorem mem_queries_of_firstCheck {O : blake3.Tables} {key : Key} {b : Bounds} {policy : Policy}
    (hpolicy : key.policy? = some policy) {claim : PackedClaim} {stream : List UInt8}
    {output : Output} (hrun : (key.beepOpeningWithin b claim stream).runTables O = some (.ok
        output))
    {x : blake3.Query}
    (hx : x ∈ (output.messages.folded.opening.verify claim.root
      (Johnson.firstCode policy).positions.log2).queries O) :
    x ∈ (key.beepOpeningWithin b claim stream).queries O := by
  obtain ⟨extended, hextend, hbinding, hexchange⟩ :=
    exchange_of_beepOpeningWithin (bounds := b) hpolicy hrun
  rw [hbinding] at hexchange
  exact mem_queries_beepOpening_of_asked hpolicy hextend (mem_asked_exchange_first hexchange hx)

/-- **An accepted stage asks the queries of the second level's Merkle check.** -/
theorem mem_queries_of_secondCheck {O : blake3.Tables} {key : Key} {b : Bounds} {policy : Policy}
    (hpolicy : key.policy? = some policy) {claim : PackedClaim} {stream : List UInt8}
    {output : Output} (hrun : (key.beepOpeningWithin b claim stream).runTables O = some (.ok
        output))
    {x : blake3.Query}
    (hx : x ∈ (output.messages.opening.verify output.messages.folded.root
      (Johnson.secondCode policy).positions.log2).queries O) :
    x ∈ (key.beepOpeningWithin b claim stream).queries O := by
  obtain ⟨extended, hextend, hbinding, hexchange⟩ :=
    exchange_of_beepOpeningWithin (bounds := b) hpolicy hrun
  rw [hbinding] at hexchange
  exact mem_queries_beepOpening_of_asked hpolicy hextend (mem_asked_exchange_second hexchange hx)

end PQZcash.Hinoki.Beep.Join
