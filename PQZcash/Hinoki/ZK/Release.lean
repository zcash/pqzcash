module

public import PQZcash.Hinoki.ZK.JointView
public import PQZcash.Hinoki.ZK.KeyProfilesSwitchDegree

@[expose] public section

/-!
# One publication, with the rank check confined to the proof

Run the checked model once. Privately mark whether it published a proof, keeping
the observer's result alongside that bit. Erasing the mark gives exactly the
ordinary game, including the observer's queries on the same cache. Reading just
the mark gives the experiment used in the exhaustion bound.

On paths where the check failed, allow an arbitrary alternative observer law.
This includes publishing instead of rejecting. The cost is at most the mass of
those paths, paid once. The proof neither retries nor conditions on success.
Applying it to Rust still requires the joint law on successful paths,
including the oracle effects. A checked capture alone cannot supply that law.

The comparison is stated here at IronwoodJoinSplit with two inputs and at the key switch
authorization. `KeySwitchOrchard/Release.lean` states it at the Orchard key switch.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

variable {Aux γ : Type}

/-- The observer first runs to completion. The experiment appends a private
publication bit to its answer, without making a further oracle query. -/
def mark (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ)
    (o : Option Blake2sPlainProof₃) (a : Aux) : Blake2sComp (Bool × γ) :=
  post o a >>= fun y => MultiOracleComp.pure (o.isSome, y)

/-- A common execution couples the proposed release to the checked observer.
On publication their answers must agree. On rejection the release can do
anything, including publishing a proof. Outer `none` is an oracle programming
failure, distinct from the observer seeing no proof, and must be preserved.
This condition concerns two real executions and never mentions a simulator. -/
def Agrees (actual : PMF (Option γ)) (run : PMF (Option (Bool × γ))) : Prop :=
  ∃ joint : PMF (Option (Bool × γ) × Option γ),
    joint.map Prod.fst = run ∧ joint.map Prod.snd = actual ∧
    ∀ z ∈ joint.support, z.1.map Prod.fst ≠ some false → z.2 = z.1.map Prod.snd

/-- To use a shared tape, prove agreement only for draws of positive support.
The tape can include the observer and all the oracle answers used in the run. -/
theorem agrees_of_shared_draw {Ω : Type} (μ : PMF Ω)
    (actual : Ω → Option γ) (checked : Ω → Option (Bool × γ))
    (agree : ∀ r ∈ μ.support, (checked r).map Prod.fst ≠ some false →
      actual r = (checked r).map Prod.snd) :
    Agrees (μ.map actual) (μ.map checked) := by
  refine ⟨μ.map (fun r => (checked r, actual r)), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; rfl
  · rw [PMF.map_comp]; rfl
  · intro z hz
    rw [PMF.support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact agree r hr

/-- The two marginals of a marked run. Erasing the mark gives the run with the observer `post`;
reading the mark gives the run that reports whether a proof was published. Both are computed on
the same pre-observer, challenger and oracle cache; no independence between publication and the
answer is required. -/
theorem mark_marginals {Ω Out : Type} (coins : PMF Ω) (pre : Blake2sComp Aux)
    (challenge : Ω → ProgComp blake2s Out) (decode : Out → Option Blake2sPlainProof₃)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    let run := coins.bind fun r => twoPhase pre (challenge r) fun o a => mark post (decode o) a
    run.map (Option.map Prod.snd) =
      (coins.bind fun r => twoPhase pre (challenge r) fun o a => post (decode o) a) ∧
    run.map (Option.map Prod.fst) =
      (coins.bind fun r => twoPhase pre (challenge r) fun o _ =>
        MultiOracleComp.pure (decode o).isSome) := by
  dsimp only
  constructor <;> simp only [twoPhase_eq, PMF.map_bind] <;>
    refine congrArg _ (funext fun r => congrArg _ (funext fun y => congrArg _ (funext fun z => ?_)))
  all_goals
    cases z with
    | none => simp [PMF.pure_map]
    | some z =>
      simp only [ProgComp.andThen_some, mark, MultiOracleComp.runRandom_bind,
        MultiOracleComp.runRandom, PMF.map_bind, PMF.pure_map, Option.map]
      first | rfl | exact PMF.bind_const _ _

/-- One-shot simulation. The ordinary model pays its ROM error. Replacing
the observer's answer on any checked rejection costs at most the rejection
probability, even when the replacement law depends on the witness. -/
theorem simulation {run : PMF (Option (Bool × γ))} {sim : PMF (Option γ)}
    {δ ε : ℝ≥0∞}
    (privacy : EventClose (run.map (Option.map Prod.snd)) sim ε)
    (reject : (run.map (Option.map Prod.fst)).toOuterMeasure {some false} ≤ δ)
    {actual : PMF (Option γ)} (agree : Agrees actual run) :
    EventClose actual sim (δ + ε) := by
  obtain ⟨joint, rfl, rfl, same⟩ := agree
  refine EventClose.trans ?_ privacy
  rw [PMF.map_comp, PMF.toOuterMeasure_map_apply] at reject
  refine EventClose.mono ?_ reject
  rw [PMF.map_comp]
  change EventClose (joint.bind fun z => PMF.pure z.2)
    (joint.bind fun z => PMF.pure (z.1.map Prod.snd)) _
  exact eventClose_bind_of_eq_off joint _ fun z hz h => congrArg PMF.pure (same z hz h)

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta

section JoinSplit2

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    (Fin 15 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- One JS2 attempt. The simulator uses only the statement and the public
model parameters. The circuit, encoding and query hypotheses are exactly those
of the profile theorem. The final premise compares two real executions. -/
theorem joinSplit2_release_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 37 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 21)
    (hread : ∀ cx, (circuit cx).Below 3792256)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 22) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 15 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 716 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (joinSplit2ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2ProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    joinSplit2ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real joinSplit2ProfileRealGame joinSplit2PallasRealGame joinSplit2RealGame
      keyPlainRealGame fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ ?_ agree
  · rw [hm.1]
    exact joinSplit2_profile_rom_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]
    simpa only [pow_one] using joinSplit2_profile_exhaustion_prob_le
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hQ₁

end JoinSplit2

section KeySwitchKey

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
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- One key switch authorization attempt. The simulator uses only the statement and the public
model parameters. The circuit, encoding and query hypotheses are exactly those
of the profile theorem. The final premise compares two real executions. -/
theorem keySwitchKey_release_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 614 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real keySwitchKeyProfileRealGame keySwitchPallasRealGame keySwitchRealGame
      keyPlainRealGame fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ ?_ agree
  · rw [hm.1]
    exact keySwitchKey_profile_rom_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]
    simpa only [pow_one] using keySwitchKey_profile_exhaustion_prob_le
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hQ₁

end KeySwitchKey

end PQZcash.Hinoki.ZK.Release
