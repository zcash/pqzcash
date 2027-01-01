module

public import PQZcash.Hinoki.Soundness.Bridge
public import PQZcash.Hinoki.Soundness.ProductTree

@[expose] public section

/-!
# The fifth stage, joined: the products of the leaves

The bridge of the BitZ reduction takes the products of the leaves as a hypothesis
(`Bridge.LeafProducts`), and the product tree proves them, for the same leaves written with any
table of powers (`ProductTree.Products`). This file says that the second, for the verifier's
table, is the first.

Proved: `leafProducts_of_products`, and with it the product tree's own dichotomy with the
bridge's hypothesis as its first case (`leafProducts_or_hit`). Not proved here: anything about
the challenges, which is the product tree's.
-/

namespace PQZcash.Hinoki.Bitz.Join

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The products that the product tree proves are those that the bridge takes.** The two
statements are about the same leaves: the bridge writes the witness's leaves with the verifier's
table of powers, and the product tree with any table. -/
theorem leafProducts_of_products {layout : BitzLayout} {x : Inputs} {m : Messages}
    {bit : ℕ → Bool} (h : ProductTree.Products (Powers.new (· * ·)) layout x m bit) :
    Bridge.LeafProducts layout x m bit :=
  ⟨h.folds, h.congruences⟩

/-- **The product tree, with the bridge's hypothesis for its first case.** Fix the committed
message: its bits, their values in the field and the words of its masks. If the BitZ reduction
accepts and the claim that it leaves holds of the message, as a sum over every bit of the
witness grid, then *either* the products of the leaves are what the verifier takes them to be,
*or* a challenge of the product tree is in its set (`ProductTree.forestSets`), which has at
most two elements. -/
theorem leafProducts_or_hit {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) (value masks : ℕ → F128)
    (hsized : ProductTree.Sized layout pallas terminal)
    (hvalue : ∀ address < layout.endWord * 128, value address = if bit address then 1 else 0)
    (hclear : ∀ address, layout.endWord * 128 ≤ address → address < 2 ^ layout.grid.logBits →
      value address = 0)
    (hsum : ∑ address ∈ Finset.range (2 ^ layout.grid.logBits),
          ProductTree.weight reduction.claim layout.grid.rows address * value address
        + ∑ word ∈ Finset.range reduction.claim.maskWeights.size,
          reduction.claim.maskWeights.getD word 0 * masks word
      = reduction.claim.target) :
    Bridge.LeafProducts layout (Inputs.of layout.grid pallas terminal proof.bits)
        reduction.exchange.messages bit
      ∨ ProductTree.Hit (ProductTree.forestSets (Powers.new (· * ·)) layout
        reduction.exchange.messages masks
        (ProductTree.leafTable (Powers.new (· * ·)) layout
          (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages bit)) :=
  (ProductTree.products_of_gridSum hlayout h bit value masks hsized hvalue hclear hsum).imp_left
    leafProducts_of_products

end PQZcash.Hinoki.Bitz.Join
