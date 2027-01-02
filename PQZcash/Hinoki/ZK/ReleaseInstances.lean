module

public import PQZcash.Hinoki.ZK.ReleaseRustOrder

@[expose] public section

/-!
# Fixed choices for the bookkeeping parameters of the release bounds

The one-publication bounds (`Release.lean`, `ReleaseRustOrder.lean`) take a header reading, a
type of abort reasons, serializers and transcript framing as parameters, with length
hypotheses on them. This file fixes them so that those hypotheses are proved, and bundles the
hypotheses on the compiled circuit in one record per profile.

## Choices

* `unitReading`: no header coins and the header `()`. Every profile game reads the header
  through `HeaderReading.withPoints`, which adds one block for each binding point, so with
  `unitReading` the header the model samples is the binding points alone. The binding points
  `z` of `unitReading` are never read: `withPoints` replaces them. Compared with the general
  bounds this removes any header value other than the binding points, so `limbs`, `gate` and
  `circuit` can depend on the statement and the binding points only.
* `Why := Unit`: the abort reasons carry no information.
* `cap`, `capAll`, `capSer`, `capHdr`, `capHdrO`, `capFrame`: each byte string is cut to
  `2 ^ 64 - 1` bytes. A string shorter than `2 ^ 64` is unchanged (`cap_of_length_lt`), but on
  a longer one the wrapped serializer differs from the given one. That honest messages are
  never that long is not proved here; for a byte prover it is part of what `MatchesPublication`
  must establish.

## Circuit facts

`JoinSplit2CircuitFacts` and `KeySwitchKeyCircuitFacts` bundle the trace-dual basis `D` and the
hypotheses `hslot hpos hwidth hlen hlimb hshape hread hcirc hrel` of the profile bounds, with the
numerals of each profile. They are proved for no circuit of Hinoki.
`exists_joinSplit2CircuitFacts` and `exists_keySwitchKeyCircuitFacts` show only that each record
can hold, for the empty circuit and the relation `True`.

## Results

`joinSplit2_rust_release_finite_security_of_facts` and
`keySwitchKey_release_finite_security_of_facts`: the release bounds at these choices. The
remaining hypotheses are a circuit-facts record, `Satisfies x w`, the observer's query budgets
and the `Agrees` premise.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta

/-! ## Truncation -/

/-- A byte string cut to at most `2 ^ 64 - 1` bytes. -/
def cap (a : List UInt8) : List UInt8 := a.take (2 ^ 64 - 1)

/-- A string cut by `cap` is shorter than `2 ^ 64`. -/
theorem cap_length_lt (a : List UInt8) : (cap a).length < 2 ^ 64 := by
  have := List.length_take_le (2 ^ 64 - 1) a
  unfold cap
  omega

/-- `cap` does not change a string shorter than `2 ^ 64`. -/
theorem cap_of_length_lt {a : List UInt8} (h : a.length < 2 ^ 64) : cap a = a :=
  List.take_of_length_le (by omega)

/-- Every string of a list cut by `cap`. -/
def capAll (l : List (List UInt8)) : List (List UInt8) := l.map cap

/-- Every string of `capAll l` is shorter than `2 ^ 64`. -/
theorem capAll_length_lt (l : List (List UInt8)) : ∀ a ∈ capAll l, a.length < 2 ^ 64 := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact cap_length_lt b

/-- `capAll` does not change a list of strings shorter than `2 ^ 64`. -/
theorem capAll_of_length_lt {l : List (List UInt8)} (h : ∀ a ∈ l, a.length < 2 ^ 64) :
    capAll l = l := by
  unfold capAll
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun a ha => cap_of_length_lt (h a ha)

/-- A serializer whose output is cut by `cap`. -/
def capSer {α : Type} (ser : α → List UInt8) (m : α) : List UInt8 := cap (ser m)

/-- Header items of a chain, each cut by `cap`. -/
def capHdr (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (k : Context) (ms : List (List UInt8)) (bs : List Block) : List (List UInt8) :=
  capAll (hdr k ms bs)

/-- Header items of an opening chain, each cut by `cap`. -/
def capHdrO (hdrO : List (List UInt8) → List Block → List (List UInt8))
    (ms : List (List UInt8)) (bs : List Block) : List (List UInt8) :=
  capAll (hdrO ms bs)

/-- Framing whose strings are each cut by `cap`. -/
def capFrame (frame : List UInt8 → List (List UInt8)) (a : List UInt8) : List (List UInt8) :=
  capAll (frame a)

/-! ## The header -/

/-- The header reading with no header coins and the header `()`. Its binding points `z` are
never read by the profile games, which use `HeaderReading.withPoints`. -/
def unitReading (Stmt : Type) (G : Geometry) :
    HeaderReading Stmt Unit Unit (fun _ _ => ()) G where
  nh := 0
  decH _ := ()
  recH _ _ := ()
  recH_header _ _ := rfl
  z _ _ := 0

/-- Every header is read by `unitReading`. -/
theorem unitReading_hall (Stmt : Type) (G : Geometry) (x : Stmt) (hd : Unit) :
    ∃ f : Fin (unitReading Stmt G).nh → Block,
      (fun (_ : Stmt) (_ : Unit) => ()) x ((unitReading Stmt G).decH f) = hd :=
  ⟨Fin.elim0, rfl⟩

/-! ## Circuit facts -/

/-- The hypotheses of the JS2 profile bounds on the compiled circuit and the trace-dual basis:
`D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel` of
`joinSplit2_rust_release_finite_security`, word for word. Proved for no circuit of Hinoki. -/
structure JoinSplit2CircuitFacts {Stmt Wit Hd : Type} (Satisfies : Stmt → Wit → Prop)
    (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128)
    (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
    (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → List Limb)
    (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → Circuit F128) : Prop where
  D : DualBasis 128 coord basis dual rho
  hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots
  hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25
  hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20
  hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58
  hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 37 * 2 ^ 16
  hshape : ∀ cx, (circuit cx).WellFormed 21
  hread : ∀ cx, (circuit cx).Below 3792256
  hcirc : ∀ x w, Satisfies x w →
    ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
      (circuit cx).Holds (2 ^ 22) (bitsOf (data x w))
  hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
    ∀ e : Fin 15 → PallasBaseField,
      gateSum [2, 3, 4, 5, 3] 15
          ((gate cx e).table slots fun s =>
            (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
        -(gate cx e).constant -
          (gate cx e).linear slots fun s =>
            (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)

/-- The hypotheses of the key switch authorization profile bounds on the compiled circuit and the
trace-dual basis: `D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel` of
`keySwitchKey_release_finite_security`, word for word. Proved for no circuit of Hinoki. -/
structure KeySwitchKeyCircuitFacts {Stmt Wit Hd : Type} (Satisfies : Stmt → Wit → Prop)
    (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128)
    (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
    (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) → List Limb)
    (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) → Circuit F128) : Prop where
  D : DualBasis 128 coord basis dual rho
  hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots
  hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25
  hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20
  hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55
  hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14
  hshape : ∀ cx, (circuit cx).WellFormed 17
  hread : ∀ cx, (circuit cx).Below 357248
  hcirc : ∀ x w, Satisfies x w →
    ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
      (circuit cx).Holds (2 ^ 20) (bitsOf (data x w))
  hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
    ∀ e : Fin 11 → PallasBaseField,
      gateSum [2] 11
          ((gate cx e).table slots fun s =>
            (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
        -(gate cx e).constant -
          (gate cx e).linear slots fun s =>
            (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)

/-- The JS2 circuit record is satisfiable: for some trace-dual basis it holds for the statement and
witness `()`, the relation `True`, the empty circuit, the zero gate and no limb. A consistency
check only; that circuit is not the compiled relation of any key. -/
theorem exists_joinSplit2CircuitFacts :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      JoinSplit2CircuitFacts (Stmt := Unit) (Wit := Unit) (Hd := Unit) (fun _ _ => True)
        (fun x i => Trace.tr 128 (dual i * x)) basis dual rho (fun _ _ _ => false) 0
        (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  refine ⟨basis, dual, rho, D, by simp, by simp, by simp, by simp, by simp,
    fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩,
    fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩,
    fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩, ?_⟩
  intro cx w _ e
  simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ]

/-- The key switch authorization circuit record is satisfiable, for the same trivial data as
`exists_joinSplit2CircuitFacts`. A consistency check only. -/
theorem exists_keySwitchKeyCircuitFacts :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      KeySwitchKeyCircuitFacts (Stmt := Unit) (Wit := Unit) (Hd := Unit) (fun _ _ => True)
        (fun x i => Trace.tr 128 (dual i * x)) basis dual rho (fun _ _ _ => false) 0
        (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  refine ⟨basis, dual, rho, D, by simp, by simp, by simp, by simp, by simp,
    fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩,
    fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩,
    fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩, ?_⟩
  intro cx w _ e
  simp [gateSum, Gate.table, Gate.linear]

/-! ## The release bounds at the fixed choices -/

section JoinSplit2

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → List Limb)
  (gate : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    (Fin 15 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- One JS2 attempt at the Rust's Pallas pad order, with the header `unitReading`, `Why := Unit`
and every serializer and framing string cut by `cap`. The header, encoding and length
hypotheses of `joinSplit2_rust_release_finite_security` are proved; what remains is the circuit
record `facts`, `Satisfies x w`, the query budgets and the `Agrees` premise. The bound is the
same. -/
theorem joinSplit2_rust_release_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop}
    (facts : JoinSplit2CircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits)
        (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w
        1 pre (mark post))) :
    EventClose actual
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits)
        (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre post)
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_release_finite_security slackBits (unitReading Stmt Geometry.joinSplit2) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame) facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.joinSplit2) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 716 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt) (capAll_length_lt head)
    (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ agree

end JoinSplit2

section KeySwitchKey

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- One key switch authorization attempt, with the header `unitReading`, `Why := Unit` and every
serializer and framing string cut by `cap`. The header, encoding and length hypotheses of
`keySwitchKey_release_finite_security` are proved; what remains is the circuit record `facts`,
`Satisfies x w`, the query budgets and the `Agrees` premise. The bound is the same, and its first
term `2601 / 10 ^ 4` makes it weak. -/
theorem keySwitchKey_release_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop}
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyProfileRealGame slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyProfileSimGame slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_release_finite_security slackBits (unitReading Stmt Geometry.keySwitch) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame) facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 614 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt) (capAll_length_lt head)
    (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ agree

end KeySwitchKey

end PQZcash.Hinoki.ZK.Release
