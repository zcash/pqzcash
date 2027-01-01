module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Weights
public import PQZcash.Hinoki.Soundness.BinaryGates.Tests

@[expose] public section

/-!
# The computed twin of the set of the weights of the bound bits

`weightsAccept` (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Weights.lean`), the
argument of the class of the weights, is a `decide` under `open Classical` of "a run of the
lead of the seed leads to the state, and the weights are on the hyperplane of that run".
`weightsAcceptOf` is the function of the same type that is computed from a replay `lead?` of
the lead's data at the state, and `weightsAcceptOf_eq` the lemma that the two agree at every
argument, given the replay's lemma. The replay itself is not given here.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-- The weights of the bound bits in their set, from a replay of the data of the lead of the
seed: on the hyperplane of the differences of the bound bits, for the message that the log gives
the state, with the target of the data. -/
def weightsAcceptOf (lead? : Transcript → Option BinaryMessages) (scales : ℕ) (key : Key)
    (setup : Setup) (c : Circuit) (before : blake3.Log) (u : Transcript) (w : Array F128) : Bool :=
  match lead? u with
  | some d =>
    hyperplaneTest
      (differences c (bitsOf setup.masks.witnessWords (wordOf (messageAt scales key before u))))
      (weightsTarget setup c (messageAt scales key before u) d)
      (fun t : Fin (boundList c).length => w.getD t 0)
  | none => false

/-- **The computed set of the weights agrees with `weightsAccept`**, for a replay that finds the
data of exactly the runs of the seed's lead that leave the state. -/
theorem weightsAcceptOf_eq {scales : ℕ} {key : Key} {setup : Setup} {c : Circuit}
    (lead? : Transcript → Option BinaryMessages)
    (hlead : ∀ s d, lead? s = some d
      ↔ ∃ i : Lead (seedLead c), i.exchange.transcript = s ∧ i.data = d)
    (before : blake3.Log) (u : Transcript) (w : Array F128) :
    weightsAcceptOf lead? scales key setup c before u w
      = weightsAccept (.original scales) key setup c before u w := by
  apply Bool.eq_iff_iff.mpr
  rw [weightsAccept_iff]
  unfold weightsAcceptOf
  cases h : lead? u with
  | some d =>
    obtain ⟨i, hi, hdata⟩ := (hlead u d).mp h
    rw [hyperplaneTest_iff]
    constructor
    · intro hm
      exact ⟨i, hi, hdata ▸ hm⟩
    · rintro ⟨j, hj, hm⟩
      have hd := (hlead u j.data).mpr ⟨j, hj, rfl⟩
      rw [h, Option.some.injEq] at hd
      exact hd ▸ hm
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj _
    have hd := (hlead u j.data).mpr ⟨j, hj, rfl⟩
    rw [h] at hd
    cases hd

end PQZcash.Hinoki.Composition.RingSwitchTie
