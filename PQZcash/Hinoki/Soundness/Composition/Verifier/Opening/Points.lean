module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Stage

@[expose] public section

/-!
# The binding points come first, in the game that asks for them

The opening's lemma takes `PointsFirst`: at every cut of the log at a query that touches the
opening's transcript for a claim, the log before has the queries of the claim's binding
points. This file proves it of the log of the game that asks for the binding points first
(`pointsFirst scales key A`), for every claim.

A query touches the opening's transcript in one of two ways. It samples from a valid state that
starts with the claim's header: that state holds the claim's commitment, and the game asks for
the binding points before a sample from it. Or it is the work for a digest, which the log has,
of such a state: the game asks for the binding points before the query of that digest, which
is before the cut. Both are `bindingPoints_before_entry`.

## What is proved, and what is not

Proved: `pointsFirst_logOf`, for every key with a policy, every adversary and every claim.
-/

namespace PQZcash.Hinoki.Composition.Opening

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Policy)

variable {scales : ℕ}

/-- **The binding points come first in the game that asks for them**: at every cut of its log
at a query that touches the opening's transcript for a claim, the log before has the queries of
the claim's binding points. -/
theorem pointsFirst_logOf {key : Key} (A : Adversary) {policy : Policy}
    (hpolicy : key.policy? = some policy) (O : blake3.Tables) (claim : PackedClaim) :
    PointsFirst scales O policy claim (logOf scales key A O) := by
  intro after entry before hlog htouch x hx
  have hx' : x ∈ (Beep.bindingPoints policy
      (Beep.Join.seededClaim claim.root claim.mixerSeed)).queries O := by
    rw [Beep.Join.bindingPoints_seededClaim]
    exact hx
  obtain ⟨s, hvalid, hs, hsample | ⟨digest, bits, nonce, hdigest, -⟩⟩ := htouch
  · obtain ⟨query, r⟩ := entry
    dsimp only at hsample
    subst hsample
    exact bindingPoints_before_entry hpolicy hvalid (commitment_of_hasHeader hs)
      (Or.inl ⟨16, by norm_num, rfl⟩) hlog x hx'
  · obtain ⟨first, later, hsplit⟩ := List.append_of_mem hdigest
    have hlog' : (pointsFirst scales key A).logFrom O [] = (after ++ entry :: first)
        ++ (⟨⟨.transcript, s.digestQuery⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: later := by
      change logOf scales key A O = _
      rw [hlog, hsplit, List.append_assoc]
      rfl
    have hlater := bindingPoints_before_entry hpolicy hvalid (commitment_of_hasHeader hs)
      (Or.inr rfl) hlog' x hx'
    rw [hsplit, List.keys_append]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hlater)

end PQZcash.Hinoki.Composition.Opening
