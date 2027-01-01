module

public import PQZcash.Hinoki.Soundness.Beep

@[expose] public section

/-!
# From an accepted opening to the hypothesis of its soundness

The round-by-round soundness of the opening (`Beep.RoundByRound`) is about an accepted run of
`Beep.exchange` whose opened rows are rows of two words (`Beep.Opened`). This file gets there
from an accepted run of the stage for a key, `Key.beepOpeningWithin`.

## The run

`Key.of_beepOpeningWithin` says what an accepted stage read (`Beep.Read`), and drops the run
itself. `Beep.Read` records no lengths of the lists of challenges, so the hypothesis is about
the run. `exchange_of_beepOpeningWithin` keeps it: the weights of the claim extended, the
binding points are the two that the transcript of the witness binding gives
(`length_points_bindingPoints`), and `Beep.exchange` accepted with them, from the opening's
transcript after its header.

## The two words

The word of a level is read from a log of queries with their answers (`Beep.committedWord`).
The stage's Merkle check of a level accepted, and its rows have a field element for each lane:
`Beep.Read.first_width` at the first level, and `second_width` at the second, where a row is the
lanes that the prover sent with one lane reconstructed. So the rows are rows of the committed
word of the level, or the extraction is broken there (`Broken`): the run has a collision of
rows or of inner nodes, or a query of the check that is not in the log has an answer that the
log and the root fix (`opensFirst_or_broken`, `opensSecond_or_broken`).

`opened_or_broken` puts them together, for any two logs that the oracles answered as they say:
an accepted exchange is `Beep.Opened` for the words that the two logs give its two roots, or
the extraction is broken at a level.

## What is proved, and what is not

Proved: the three statements above, for every pair of logs. A log with fewer queries commits to
fewer rows, so the statement says more for a log that holds the prover's queries up to where
the root was fixed.

Not proved: which log that is. The composition chooses the logs, and bounds the chance of a
break.
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)

/-! ## The run -/

/-- **The exchange that an accepted stage ran**, for a key with a policy and any bounds. The
weights of the claim extended to the committed message, the binding points are the ones that
the transcript of the witness binding gives, and `Beep.exchange` accepted with those weights and
points, from the opening's transcript after its header, and left the stage's messages. -/
theorem exchange_of_beepOpeningWithin {O : blake3.Tables} {key : Key} {bounds : Bounds}
    {claim : PackedClaim} {stream : List UInt8} {policy : Policy} {output : Output}
    (hpolicy : key.policy? = some policy)
    (h : (key.beepOpeningWithin bounds claim stream).runTables O = some (.ok output)) :
    ∃ extended,
      Mask.extend (· * ·) policy.maskLayout (blake3Mixer claim.mixerSeed) bounds.scales
          claim.weights = .ok extended
        ∧ output.binding = (bindingPoints policy claim).runTables O
        ∧ (exchange (· * ·) bounds.samples policy policy.firstSecurity policy.secondSecurity
              claim extended.toList output.binding.points).result O
            { start stream with
              transcript :=
                (Transcript.new .opening).absorbAll (header policy claim extended.toList) }
          = .ok (output.messages, output.exchange) := by
  rw [Key.runTables_beepOpeningWithin O hpolicy, Option.some.injEq, F128.mulFast_eq_mul,
    runTables_runExchange] at h
  cases hextend : Mask.extend (· * ·) policy.maskLayout (blake3Mixer claim.mixerSeed)
      bounds.scales claim.weights with
  | error failure =>
    rw [hextend] at h
    cases failure <;> exact absurd h (by simp)
  | ok extended =>
    rw [hextend] at h
    dsimp only at h
    split at h
    · rename_i messages last hresult
      rw [Except.ok.injEq] at h
      rw [← h]
      exact ⟨extended, rfl, rfl, hresult⟩
    · exact absurd h (by simp)

/-- As many points are sampled as are asked for. -/
theorem length_points_samplePoints (O : blake3.Tables) : ∀ (count : ℕ) (transcript : Transcript),
    ((samplePoints count transcript).runTables O).points.length = count
  | 0, _ => rfl
  | count + 1, transcript => by
    rw [samplePoints, runTables_bind]
    obtain ⟨bytes, sampled⟩ := (transcript.sample 16).runTables O
    dsimp only
    rw [runTables_bind, runTables_pure, List.length_cons, length_points_samplePoints O count]

/-- **The binding points are two.** -/
theorem length_points_bindingPoints (O : blake3.Tables) (p : Policy) (claim : PackedClaim) :
    ((bindingPoints p claim).runTables O).points.length = 2 :=
  length_points_samplePoints O 2 _

/-! ## The rows of the second level -/

/-- A row with its left-out lane has one lane more than the prover sent, if the lane's place is
among them or just after. -/
theorem length_reconstruct (foldBasis : List F128) {omitted : ℕ} (expected : F128)
    {others : List F128} (h : omitted ≤ others.length) :
    (reconstruct (· * ·) foldBasis omitted expected others).length = others.length + 1 := by
  unfold reconstruct
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

/-- **A row of the second level has a field element for each lane.** The prover sent all lanes
but one, and the stage reconstructed that one. -/
theorem second_width {O : blake3.Tables} {p : Policy} {first second : Security}
    {claim : PackedClaim} {extended bindingPoints : List F128} {m : Messages}
    (h : Read (· * ·) O p first second claim extended bindingPoints m) :
    ∀ opened ∈ m.opening.rows, opened.row.length = 2 ^ p.second.lanesLog := by
  intro opened hopened
  obtain ⟨omitted, homitted, hrows⟩ := h.second_rows
  obtain ⟨others, hlength, hrebuilt⟩ := hrows opened hopened
  obtain ⟨hlt, -⟩ := of_omittedLane homitted
  have hsize : (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList.length
      = 2 ^ p.second.lanesLog := by
    rw [Array.length_toList, RingSwitch.size_eqTable, foldPoint, List.length_map,
      h.second_length]
  have hpos : 0 < 2 ^ p.second.lanesLog := Nat.pos_of_ne_zero (by positivity)
  rw [hrebuilt, length_reconstruct _ _ (by omega), hlength, hsize]
  omega

/-! ## The two words -/

/-- **The extraction is broken at a level**: against the oracles `O`, for a log, a root, the
level's code and the rows that the level opened. The queries of the log and of the Merkle check
have a collision of rows or of inner nodes, or a query of the check that is not in the log has
an answer among the digests that the log and the root fix (`Beep.fixedDigests`: the root, and
the halves of the log's queries to the node oracle). It says that a break exists, and is not the
break as data (`§ The break as a property` in `PQZcash/Hinoki/Soundness/Join/Opening/Stable.lean`).
-/
def Broken (O : blake3.Tables) (log : blake3.Log) (root : Digest) (code : Code)
    (opening : Merkle.Opening) : Prop :=
  Nonempty
    (Collision O .merkleSaltedLeaf
        (log.keys ++ (opening.verify root code.positions.log2).queries O)
      ⊕ Collision O .merkleNode
          (log.keys ++ (opening.verify root code.positions.log2).queries O)
        ⊕ Hit O (digestTargets (fixedDigests log root)) log.keys
            ((opening.verify root code.positions.log2).queries O))

/-- **The first level opened rows of the word that the claim's root commits to**, by any log
that the oracles answered as it says, or the extraction is broken there. -/
theorem opensFirst_or_broken {O : blake3.Tables} {p : Policy} {claim : PackedClaim}
    {extended bindingPoints : List F128} {m : Messages}
    (h : Read (· * ·) O p p.firstSecurity p.secondSecurity claim extended bindingPoints m)
    {log : blake3.Log} (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) :
    OpensWord (committedWord log claim.root (Johnson.firstCode p)) m.folded.opening
      ∨ Broken O log claim.root (Johnson.firstCode p) m.folded.opening :=
  opensWord_or_break O hlog (code := Johnson.firstCode p) h.first_authentic h.first_width

/-- **The second level opened rows of the word that its root commits to**, by any log that the
oracles answered as it says, or the extraction is broken there. The root is the one that the
exchange read. -/
theorem opensSecond_or_broken {O : blake3.Tables} {p : Policy} {claim : PackedClaim}
    {extended bindingPoints : List F128} {m : Messages}
    (h : Read (· * ·) O p p.firstSecurity p.secondSecurity claim extended bindingPoints m)
    {log : blake3.Log} (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) :
    OpensWord (committedWord log m.folded.root (Johnson.secondCode p)) m.opening
      ∨ Broken O log m.folded.root (Johnson.secondCode p) m.opening :=
  opensWord_or_break O hlog (code := Johnson.secondCode p) h.second_authentic (second_width h)

/-- **An accepted exchange is `Opened` for the words of its two roots, or the extraction is
broken.** The words are the ones that two logs give the claim's root and the root that the
exchange read, for any two logs that the oracles answered as they say. -/
theorem opened_or_broken {O : blake3.Tables} {attempts : ℕ} {p : Policy} {claim : PackedClaim}
    {extended bindingPoints : List F128} {e last : Exchange} {m : Messages}
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    {first second : blake3.Log} (hfirst : ∀ e ∈ first, O e.1.1 e.1.2 = e.2)
    (hsecond : ∀ e ∈ second, O e.1.1 e.1.2 = e.2) :
    Opened p claim extended bindingPoints (committedWord first claim.root (Johnson.firstCode p))
        (committedWord second m.folded.root (Johnson.secondCode p)) m
      ∨ Broken O first claim.root (Johnson.firstCode p) m.folded.opening
      ∨ Broken O second m.folded.root (Johnson.secondCode p) m.opening := by
  have hread := (of_exchange hrun).1
  rcases opensFirst_or_broken hread hfirst with hfirstRows | hbroken
  · rcases opensSecond_or_broken hread hsecond with hsecondRows | hbroken
    · exact Or.inl
        { run := ⟨O, attempts, e, last, hrun⟩
          second_width := length_committedWord second m.folded.root (Johnson.secondCode p)
          first_rows := hfirstRows
          second_rows := hsecondRows }
    · exact Or.inr (Or.inr hbroken)
  · exact Or.inr (Or.inl hbroken)

end PQZcash.Hinoki.Beep.Join
