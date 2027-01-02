module

public import PQZcash.Hinoki.ZK.Release
public import PQZcash.Hinoki.ZK.Retry
public import PQZcash.Hinoki.ZK.PointKeysRomSpare

@[expose] public section

/-!
# A caller that retries a one-attempt prover

The prover makes one attempt and returns an error on failure. A caller may retry. This file
answers that case with one corollary: if one attempt is simulated within `β`, then `k`
independent attempts of a caller that retries on error are simulated within `k * β`.

## The model of the caller

Each attempt is one run of a one-attempt game. Its outcome is an `Option γ`, and a public map
`split` reads it as an error (`abort`) or a completed attempt (`done`). The caller stops at the
first completed attempt, or after `k` errors. The observer sees a public function `pub` of the
run (`Retry.Run`): with `pub := id`, the payload of every error, in order, and the completed
attempt. Both worlds apply the same `split` and `pub`. The bound is a hybrid that replaces one
attempt at a time (`Retry.law_eventClose`), each at the cost of one attempt.

## What is not claimed: the shared oracle

The `k` attempts are independent copies of the game. Each has fresh coins, its own lazy random
oracle and its own run of the observer, with its own query budget. An observer that spans the
attempts on one oracle is not covered. The hybrid would have to put simulated attempts inside the
observer of the one-attempt statement, and a simulated attempt programs the oracle, which the
observer's `Blake2sComp` cannot do.

An observer that sees the errors of attempts on one cache has no statement. The in-model loop
of up to `2 ^ 10` attempts on one cache (the statements with a bound `c ≤ 2 ^ 10` on the attempts)
is not a wallet's retry: it retries on the model's own failure events (its public check, search
caps and stop rules), which the Rust prover does not have, and it is a frozen proof device, due
for removal.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

namespace Release

variable {γ A V P : Type}

/-- **Independent attempts of a caller that retries.** If one attempt is `β`-close to its
simulator, the runs of `k` independent attempts, read by `split` and shown by `pub`, are
`k * β`-close. Each attempt is a fresh run of the whole game, with its own random oracle, coins
and observer; this is not the real-world case where the attempts share BLAKE2s. -/
theorem retries {actual sim : PMF (Option γ)} {β : ℝ≥0∞} (one : EventClose actual sim β)
    (split : Option γ → Result A V) (pub : Retry.Run A V → P) (k : ℕ) :
    EventClose ((Retry.law k (actual.map split)).map pub)
      ((Retry.law k (sim.map split)).map pub) (k * β) :=
  (Retry.law_eventClose (one.map split) k).map pub

/-- `retries` after `simulation`: with the premises of one attempt, rejection probability `δ` and
privacy error `ε`, the runs of `k` independent attempts are `k * (δ + ε)`-close. Each attempt is
a fresh run of the whole game, with its own random oracle, coins and observer; this is not the
real-world case where the attempts share BLAKE2s. -/
theorem simulation_retries {run : PMF (Option (Bool × γ))} {sim : PMF (Option γ)}
    {δ ε : ℝ≥0∞}
    (privacy : EventClose (run.map (Option.map Prod.snd)) sim ε)
    (reject : (run.map (Option.map Prod.fst)).toOuterMeasure {some false} ≤ δ)
    {actual : PMF (Option γ)} (agree : Agrees actual run)
    (split : Option γ → Result A V) (pub : Retry.Run A V → P) (k : ℕ) :
    EventClose ((Retry.law k (actual.map split)).map pub)
      ((Retry.law k (sim.map split)).map pub) (k * (δ + ε)) :=
  retries (simulation privacy reject agree) split pub k

end Release

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta

section KeySwitchKeyPointRetries

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits).atPoint PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
/-- **A caller that retries the key switch authorization with the flag: within `k / 2 ^ 152`
for `k` independent attempts.** It is `Release.retries` at
`keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security`, one attempt of the model
within `1 / 2 ^ 152`; same hypotheses. Each attempt has its own oracle and its own observer (see
the module docstring); what that statement does not claim, this one does not either. As in that
statement, each attempt publishes and hashes the two evaluations at the point as the weight of
the last node times their record (`Decoder.sendMap`): the pair of the Rust, by reading. -/
theorem keySwitchKey_atPoint_rustRowsContext_retries_finite_security
    {A V P : Type} {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short)
    (hf₃ : f₃.Short) (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 548 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (split : Option γ → Result A V) (pub : Retry.Run A V → P) (k : ℕ) :
    EventClose
      ((Retry.law k ((keySwitchKeyPointFirstUpperSpareProfileRealGameChk (spareAt [546])
        keySwitchKeyPointContextSites rustRowsOpeningEntries slackBits R₀ fq2 Why coord basis dual
        rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
        hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre post).map split)).map pub)
      ((Retry.law k ((keySwitchKeyPointFirstUpperSpareProfileSimGameChk (Wit := Wit)
        (spareAt [546]) keySwitchKeyPointContextSites rustRowsOpeningEntries slackBits R₀ fq2 Why
        coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post).map split)).map pub)
      (k * (1 / 2 ^ 152)) :=
  Release.retries (keySwitchKey_atPoint_rustRowsContext_profile_rom_chk_finite_security
    slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos
    hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂
    hw hpre hpost hQ₁ hQ₃) split pub k

end KeySwitchKeyPointRetries

end Recovery

end PQZcash.Hinoki.ZK
