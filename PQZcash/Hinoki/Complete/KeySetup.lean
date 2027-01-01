module

public import PQZcash.Hinoki.RingSwitch.Claim
public import PQZcash.Hinoki.Soundness.ProductTree.Replay
public import PQZcash.Hinoki.Soundness.ProductTree.Weights

@[expose] public section

/-!
# What the ring switch's setup of a key holds

The ring switch takes from a key its setup (`Key.ringSwitchSetup?`): the witness grid, the masks
that the committed message holds, and the binary circuit that `RingSwitch.Circuit.read?` reads
from the key's binary section. This file proves two facts of it that the honest prover's theorem
needs of every key.

* `counts_of_read?`: a circuit that `read?` returns has the section's numbers of gates and of
  products: `read?` takes the gates from the section, and refuses a circuit whose products the
  section does not count.
* `Key.masks_of_ringSwitchSetup?`: the masks of the setup's binary circuit are those of a layer of
  its rounds (`MaskLayout.forCircuit`), and its gates are the key's (`Relation.binaryGates`).
* `Key.masks_of_bitzReduction`: the claim that the BitZ reduction leaves has a weight for each mask
  of its transcript (`BitzLayout.gkr`), from the size of the product tree's mask weights.
-/

namespace PQZcash.Hinoki

open RingSwitch

/-- **A circuit that `read?` returns has the section's numbers of gates and of products.** -/
theorem RingSwitch.Circuit.counts_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : c.gates = binary.gates ∧ c.products = binary.products := by
  unfold Circuit.read? at h
  obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨bindingsAt, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨placement, last⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hcond, h⟩ := Option.ite_none_right_eq_some.mp h
  rw [Option.some.injEq] at h
  rw [← h]
  exact ⟨rfl, hcond.2.2.2.2.1⟩

/-- **The masks of a key's binary circuit are a layer of its rounds, and its gates are the
key's**, for the setup of the ring switch of the key. -/
theorem Key.masks_of_ringSwitchSetup? {key : Key} {setup : Setup}
    (h : key.ringSwitchSetup? = some setup) :
    setup.masks.circuit = setup.circuit.map (fun c => MaskLayout.forCircuit (arity c.products))
      ∧ ∀ c, setup.circuit = some c → c.gates = key.relation.binaryGates := by
  unfold Key.ringSwitchSetup? at h
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hbinary
    rw [Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun c hc => absurd hc (by simp)⟩
  · rename_i binary hbinary
    obtain ⟨c, hread, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    obtain ⟨hgates, hproducts⟩ := Circuit.counts_of_read? hread
    refine ⟨?_, fun c' hc' => ?_⟩
    · simp [BinaryMasks.ofLayout, Relation.binaryArity, hbinary, hproducts]
    · obtain rfl := Option.some.inj hc'
      simp [Relation.binaryGates, hbinary, hgates]

/-- **The verifier's claim of the BitZ reduction has a weight for each mask of its transcript.** -/
theorem Bitz.size_maskWeights_claimOf (layout : BitzLayout) (x : Bitz.Inputs) (m : Bitz.Messages) :
    (Bitz.claimOf layout x m).maskWeights.size = layout.gkr.words := by
  rw [Bitz.claimOf_eq, Bitz.ProductTree.claim_eq]
  simp only
  rw [(Bitz.ProductTree.tree_value layout.grid _ m (fun _ => 0)).1, Bitz.ProductTree.maskWords,
    MaskLayout.words, ← (Bitz.layerRounds_gkr layout).1, ← (Bitz.layerRounds_gkr layout).2]
  simp [Bitz.layerRounds]

/-- **The claim that the fifth stage of a key leaves has a weight for each mask of its
transcript**, for the key's layout. -/
theorem Key.masks_of_bitzReduction {O : blake3.Tables} {key : Key} {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal}
    {proof : Proof} {circuit : Transcript} {reduction : Bitz.Reduction}
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O = some (.ok reduction)) :
    reduction.claim.maskWeights.size = layout.gkr.words := by
  unfold Key.bitzReduction at h
  rw [Key.runTables_bitzReductionWithin O hlayout, Option.some.injEq] at h
  have hmap : ∀ {α β ε : Type} {f : α → β} {x : Except ε α} {b : β}, x.map f = .ok b →
      ∃ a, x = .ok a ∧ f a = b := by
    intro α β ε f x b hx
    cases x with
    | error e => exact absurd hx (by simp [Except.map])
    | ok a => exact ⟨a, rfl, by simpa [Except.map] using hx⟩
  obtain ⟨output, -, rfl⟩ := hmap h
  exact Bitz.size_maskWeights_claimOf _ _ _

end PQZcash.Hinoki
