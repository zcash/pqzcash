module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.Finite.Basic
public import PQZcash.Fields.Binary128.Product
meta import PQZcash.Fields.Binary128.Product

@[expose] public section

/-!
# The trace of the 128-bit field, and its dual basis

The ring switch of Hinoki's verifier turns a claim about the bits of the committed message into
a claim about its words of 128 bits. A word is an element of the field with `2 ^ 128` elements,
and its bits are its coordinates in the basis `1, X, …, X ^ 127`. The trace of the field over the
field of two elements reads a coordinate: there is a dual basis `d` with the trace of
`X ^ i * d j` equal to 1 if `i = j` and to 0 if not. So the bit `j` of a word `w` is the trace
of `w * d j`.

This file has the trace, the test that the verifier makes of it, the dual basis, and the maps
that are linear in the bits of a word. `PQZcash/Hinoki/RingSwitch/Claim.lean` computes the
packed claim with them.

The specification, `writeups/PIOP.md` of halo2, says under "Masked ring switch and trace
packing" that "the verifier rejects any value whose trace is not zero". It does not say how the
trace is taken or what the dual basis is. Those follow the Rust,
`halo2_proofs/src/plonk/hinoki/pcs/ring_switch/trace_packing.rs`:

| Here | The Rust |
| --- | --- |
| `traceMask`, `traceZero` | `TraceBasis::trace`, `trace_zero` |
| `rho` | `rho` in `reduce` |
| `dualBasis` | `TraceBasis::dual` |
| `BitLinear` | `BitLinearMap` in `pcs/mod.rs` |

The Rust computes the mask of the trace when it first needs it, as the traces of the 128 basis
elements. Here the mask is a number, `traceMask`, and `trace_basis` says that it is those
traces.

## What is proved, and what is checked

The trace is additive (`trace_add`), the mask holds the traces of the basis (`trace_basis`), and
so the verifier's test is that the trace is zero (`traceZero_iff`).

`§ Small cases` checks, when this file is built, that the basis that the elimination gives is
dual to `1, X, …, X ^ 127` under the trace, which determines it, and that a map that is linear in
bits takes a word to the sum of the coefficients of its set bits.
-/

namespace PQZcash.Hinoki.RingSwitch

open PQZcash.Fields BF128Ghash

/-! ## The trace -/

/-- The sum of the first `count` conjugates of `x`: `x`, `x ^ 2`, `x ^ 4` and so on, each the
square of the one before, by the product `mul`. -/
def conjugateSum (mul : F128 → F128 → F128) (x : F128) : ℕ → F128
  | 0 => 0
  | count + 1 => x + conjugateSum mul (mul x x) count

/-- **The trace** of a field element over the field of two elements: the sum of its 128
conjugates `x ^ 2 ^ i`. -/
def trace (x : F128) : F128 := conjugateSum (· * ·) x 128

/-- **The traces of the basis**, as an integer (`TraceBasis::trace`): bit `i` is the trace of
`X ^ i`. Only `X ^ 121` and `X ^ 127` have the trace 1. -/
def traceMask : ℕ := 0x82000000000000000000000000000000

/-- Whether an integer has an even number of set bits among its low 128. -/
def evenBits (bits : ℕ) : Bool := (List.range 128).countP bits.testBit % 2 == 0

/-- **Whether a field element passes the verifier's test of its trace** (`trace_zero`): an even
number of its coordinates are at basis elements of trace 1. -/
def traceZero (x : F128) : Bool := evenBits (x.toBitVec.toNat &&& traceMask)

/-- The first basis element whose trace is 1, `X ^ 121` (`rho` in `reduce`). -/
def rho : F128 := fieldOfNat (2 ^ 121)

/-! ## The mask holds the traces of the basis

The trace of `s ^ 2 + s` is zero for every `s`, since squaring only permutes the conjugates. So
the trace of a basis element is certified by one square: `traceWitnesses` has, for each `i`, an
`s` with `s ^ 2 + s = X ^ i`, or `= X ^ i + X ^ 121` where the mask has the bit. The kernel
checks those 128 squares, and computes one trace in full, that of `X ^ 121`. -/

/-- The sums of conjugates by `F128.mulFast` are those by the product of the field. -/
theorem conjugateSum_mulFast : conjugateSum F128.mulFast = conjugateSum (· * ·) := by
  rw [F128.mulFast_eq_mul]

/-- A sum of conjugates is additive: squaring is, in a field of characteristic two. -/
theorem conjugateSum_add (a b : F128) (count : ℕ) :
    conjugateSum (· * ·) (a + b) count
      = conjugateSum (· * ·) a count + conjugateSum (· * ·) b count := by
  induction count generalizing a b with
  | zero => simp [conjugateSum]
  | succ count ih =>
    simp only [conjugateSum]
    rw [CharTwo.add_mul_self, ih]
    ring

/-- **The trace is additive.** -/
theorem trace_add (a b : F128) : trace (a + b) = trace a + trace b := conjugateSum_add a b 128

/-- A sum of conjugates of zero is zero. -/
theorem conjugateSum_zero (count : ℕ) : conjugateSum (· * ·) (0 : F128) count = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [conjugateSum, ih]

/-- The trace of zero is zero. -/
theorem trace_zero : trace 0 = 0 := conjugateSum_zero 128

/-- One more conjugate: the sum of the first `count + 1` is the sum of the first `count`, and
`x ^ 2 ^ count`. -/
theorem conjugateSum_succ (x : F128) (count : ℕ) :
    conjugateSum (· * ·) x (count + 1) = conjugateSum (· * ·) x count + x ^ 2 ^ count := by
  induction count generalizing x with
  | zero => simp [conjugateSum]
  | succ count ih =>
    rw [conjugateSum, ih (x * x), conjugateSum, ← pow_two, ← pow_mul, ← pow_succ']
    ring

/-- **The trace of a square is the trace.** Squaring takes each conjugate to the next, and the
last to the first, since `x ^ 2 ^ 128 = x`. -/
theorem trace_mul_self (x : F128) : trace (x * x) = trace x := by
  have h := conjugateSum_succ x 128
  have hpow : x ^ 2 ^ 128 = x := by
    have hcard := FiniteField.pow_card x
    rwa [F128.card] at hcard
  rw [conjugateSum, hpow] at h
  exact add_left_cancel (h.trans (_root_.add_comm _ _))

/-- The trace of `s ^ 2 + s` is zero. -/
theorem trace_mul_self_add (s : F128) : trace (s * s + s) = 0 := by
  rw [trace_add, trace_mul_self]
  exact CharTwo.add_self_eq_zero _

/-- For each `i` below 128, an integer whose element `s` has `s ^ 2 + s = X ^ i`, or
`s ^ 2 + s = X ^ i + X ^ 121` where `traceMask` has the bit `i`. -/
def traceWitnesses : Array ℕ :=
  #[
    0x295ac0b1f4731af9676aac9fa4b20b08, 0xe5da5595ee970b89929959af766af404,
    0xe5da5595ee970b89929959af766af406, 0x4e9826c74350bfe67783f7333404a20c,
    0xe5da5595ee970b89929959af766af402, 0x2aaea79ad7da34b07dc714cb83074e6a,
    0x4e9826c74350bfe67783f7333404a204, 0xcc8095241ae41171f5f3f531d2d9fe18,
    0xe5da5595ee970b89929959af766af412, 0x4e983687d159ce9677cb862e8ac85b44,
    0x2aaea79ad7da34b07dc714cb83074e4a, 0xaae2ab6aaf144aaff73fcb3c06aaff56,
    0x4e9826c74350bfe67783f7333404a244, 0xe62f327ccd5792dd893fe9ca40603f62,
    0xcc8095241ae41171f5f3f531d2d9fe98, 0xab52f0323f47c90be1336bc7d453b626,
    0xe5da5595ee970b89929959af766af512, 0x2abe34bad75338b479a6a089abf4573a,
    0x4e983687d159ce9677cb862e8ac85944, 0x01e8ccb9dcc72f2e1a9cbef8232562fc,
    0x2aaea79ad7da34b07dc714cb83074a4a, 0x02442c3221f3dc1a0ce869b24a80e48c,
    0xaae2ab6aaf144aaff73fcb3c06aaf756, 0xcf64612f39c4323deb3ff936dd9aa228,
    0x4e9826c74350bfe67783f7333404b244, 0xcc911696880d4909f0d5382a57572458,
    0xe62f327ccd5792dd893fe9ca40601f62, 0x4d7cd7cc29d28cf2697f6478e5db2834,
    0xcc8095241ae41171f5f3f531d2d9be98, 0xccc99127569146a7fc0956ca1a5b86a4,
    0xab52f0323f47c90be1336bc7d4533626, 0x65cece94dacd5b1c14f5986b001eeb82,
    0xe5da5595ee970b89929959af766bf512, 0x2b0e7fa2d509ca746fe27169c7c3e73a,
    0x2abe34bad75338b479a6a089abf6573a, 0x65df4d264824132411d3553885980142,
    0x4e983687d159ce9677cb862e8acc5944, 0xcf74f70e70ef2af7ef6fd21d2af671a4,
    0x01e8ccb9dcc72f2e1a9cbef8232d62fc, 0xcec4b9173b16cdf9f91a9d8499490f58,
    0x2aaea79ad7da34b07dc714cb83174a4a, 0x83f16f99175f624799a6cf206b513bdc,
    0x02442c3221f3dc1a0ce869b24aa0e48c, 0x03f562a96a2aa9081b9e27ebe84671c0,
    0xaae2ab6aaf144aaff73fcb3c06eaf756, 0xccc9c07ae11bcce3fcd6d526cddeebd4,
    0xcf64612f39c4323deb3ff936dd1aa228, 0xa95fc803c09556f7e461dfebe8467196,
    0x4e9826c74350bfe67783f7333504b244, 0x4cdc1ab0f0ab5b2e7b20ee03c15c7384,
    0xcc911696880d4909f0d5382a55572458, 0xaaba68961da11d79fb48c8c7fe68cf6a,
    0xe62f327ccd5792dd893fe9ca44601f62, 0xe5db5416ee209847938b5c70638d3bee,
    0x4d7cd7cc29d28cf2697f6478eddb2834, 0x6437818b95e2e76e0b49fa26a7e512ce,
    0xcc8095241ae41171f5f3f531c2d9be98, 0x4cd9020746184ba27868a299022ddf34,
    0xccc99127569146a7fc0956ca3a5b86a4, 0x824171dcefbe4a8b8f1d24e407e8e76c,
    0xab52f0323f47c90be1336bc794533626, 0xe62e22af1f6bf32b88711e202cdc3b5e,
    0x65cece94dacd5b1c14f5986b801eeb82, 0x83f4672b23a92e499aadb85427b54520,
    0xe5da5595ee970b89929959ae766bf512, 0x00001040920971720048711dbeccf94c,
    0x2b0e7fa2d509ca746fe2716bc7c3e73a, 0x81edd40a7a7437cb99d6b267d0d7976c,
    0x2abe34bad75338b479a6a08dabf6573a, 0xe46a1e8deccdf96d84dd884d1a5d4462,
    0x65df4d264824132411d3553085980142, 0x804c1cb1eac70f698ab1aeeb3a605920,
    0x4e983687d159ce9677cb863e8acc5944, 0xa94f4b3252499e01e04514377dbd55aa,
    0xcf74f70e70ef2af7ef6fd23d2af671a4, 0xe7d77da5831189d3978a93f3f56f619e,
    0x01e8ccb9dcc72f2e1a9cbeb8232d62fc, 0x4cdd0f362b68e52a7a5109eab0a16ef4,
    0xcec4b9173b16cdf9f91a9d0499490f58, 0xe4329c3d7bf233698830781e88d05912,
    0x2aaea79ad7da34b07dc715cb83174a4a, 0x82082082597387418618bcbfcff334e0,
    0x83f16f99175f624799a6cd206b513bdc, 0x294b124ed1181a846297e291f4adcc3a,
    0x02442c3221f3dc1a0ce86db24aa0e48c, 0xe78fff41144664939b696b666550119e,
    0x03f562a96a2aa9081b9e2febe84671c0, 0xcd78dbfd54a1436beb568d9e63d55a14,
    0xaae2ab6aaf144aaff73fdb3c06eaf756, 0xccdd4e7b1ce38d0ffacabbbeed722b64,
    0xccc9c07ae11bcce3fcd6f526cddeebd4, 0x03e5e1ccb1bf89c61fb4754fa43bbf3c,
    0xcf64612f39c4323deb3fb936dd1aa228, 0xe5da00893461b455926f68f4172caea2,
    0xa95fc803c09556f7e4615febe8467196, 0xe78ae2a77b3e87b1981cf1dccb9d1fd2,
    0x4e9826c74350bfe67782f7333504b244, 0x2912d4222a675b0a6fd777b6c15f72c6,
    0x4cdc1ab0f0ab5b2e7b22ee03c15c7384, 0xe7d6682e58d237f196f8740f85956fd2,
    0xcc911696880d4909f0d1382a55572458, 0xab4366b0764a0b4be46143c933474626,
    0xaaba68961da11d79fb40c8c7fe68cf6a, 0xe7d77d718378aeb397849bb7f7de0d9e,
    0xe62f327ccd5792dd892fe9ca44601f62, 0x64231d9efb5729d60d13f9bd382e380e,
    0xe5db5416ee20984793ab5c70638d3bee, 0x81b51ab7a5fe1499959811bd9a557220,
    0x4d7cd7cc29d28cf2693f6478eddb2834, 0x295ab4bb43072c12678a4ee975a08406,
    0x6437818b95e2e76e0bc9fa26a7e512ce, 0xab0eead38eb165ebef9e1acd25989a26,
    0xcc8095241ae41171f4f3f531c2d9be98, 0x03ba7996db230c0010185b9b29b00000,
    0x4cd9020746184ba27a68a299022ddf34, 0x8210932010890d058261f45338765990,
    0xccc99127569146a7f80956ca3a5b86a4, 0x2a88e0fbb92f0c2c7f14722e3db361fa,
    0x824171dcefbe4a8b871d24e407e8e76c, 0x29b11e87b8989fd86fb067f47d17578a,
    0xab52f0323f47c90bf1336bc794533626, 0x00000000000000000000000000000000,
    0xe62e22af1f6bf32ba8711e202cdc3b5e, 0x862e22af1f6bf32ba8711e202cdc3b6c,
    0x65cece94dacd5b1c54f5986b801eeb82, 0x8e8cbdc6770aef73b1ef36f7c270bdac,
    0x83f4672b23a92e491aadb85427b54520, 0x38b21c09fae1613c0db7ed8c3891e6fa]

/-- The witnesses are what they are for: the kernel takes the 128 squares. -/
theorem traceWitnesses_spec :
    ((List.range 128).all fun i =>
      F128.mulFast (fieldOfNat (traceWitnesses.getD i 0)) (fieldOfNat (traceWitnesses.getD i 0))
          + fieldOfNat (traceWitnesses.getD i 0)
        == fieldOfNat (2 ^ i) + if traceMask.testBit i then rho else 0) = true := by
  decide +kernel

/-- The trace of `X ^ 121` is 1: the kernel sums its 128 conjugates. -/
theorem trace_rho : trace rho = 1 := by
  rw [trace, ← conjugateSum_mulFast]
  decide +kernel

/-- **The mask holds the traces of the basis**: the trace of `X ^ i` is 1 exactly if `traceMask`
has the bit `i`. -/
theorem trace_basis {i : ℕ} (hi : i < 128) :
    trace (fieldOfNat (2 ^ i)) = if traceMask.testBit i then 1 else 0 := by
  have h := List.all_eq_true.mp traceWitnesses_spec i (List.mem_range.mpr hi)
  rw [beq_iff_eq, F128.mulFast_eq] at h
  have hbasis : fieldOfNat (2 ^ i)
      = fieldOfNat (traceWitnesses.getD i 0) * fieldOfNat (traceWitnesses.getD i 0)
        + fieldOfNat (traceWitnesses.getD i 0) + if traceMask.testBit i then rho else 0 := by
    rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hbasis, trace_add, trace_mul_self_add, zero_add]
  split
  · exact trace_rho
  · exact trace_zero

/-! ## The verifier's test is that the trace is zero -/

/-- The element of the exclusive or of two integers is the sum of their elements. -/
theorem fieldOfNat_xor (a b : ℕ) : fieldOfNat (a ^^^ b) = fieldOfNat a + fieldOfNat b := by
  apply ConcreteBF128Ghash.ext
  apply BitVec.eq_of_toNat_eq
  rw [toBitVec_add]
  simp only [fieldOfNat, toBitVec_ofBitVec, BitVec.toNat_xor, BitVec.toNat_ofNat,
    Nat.xor_mod_two_pow]

/-- The element of the low `k` bits of an integer is the sum of the basis elements at its set
bits. -/
theorem fieldOfNat_mod_two_pow (bits k : ℕ) :
    fieldOfNat (bits % 2 ^ k)
      = (((List.range k).filter bits.testBit).map fun i => fieldOfNat (2 ^ i)).sum := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.mod_one]
    rfl
  | succ k ih =>
    rw [F128.mod_two_pow_succ_xor, fieldOfNat_xor, ih, List.range_succ, List.filter_append,
      List.map_append, List.sum_append]
    by_cases hbit : bits.testBit k
    · simp [hbit]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, List.filter_cons_of_neg, List.filter_nil,
        List.map_nil, List.sum_nil, not_false_eq_true]
      rfl

/-- The trace of a sum is the sum of the traces. -/
theorem trace_sum (elements : List F128) : trace elements.sum = (elements.map trace).sum := by
  induction elements with
  | nil => exact trace_zero
  | cons head tail ih => rw [List.sum_cons, trace_add, ih, List.map_cons, List.sum_cons]

/-- The traces of the basis elements at the set bits of an integer, among the places of a list,
sum to the number of those places where the mask has the bit too. -/
theorem sum_trace_basis (bits : ℕ) (places : List ℕ) (hplaces : ∀ i ∈ places, i < 128) :
    ((places.filter bits.testBit).map fun i => trace (fieldOfNat (2 ^ i))).sum
      = ((places.countP fun i => bits.testBit i && traceMask.testBit i : ℕ) : F128) := by
  induction places with
  | nil => simp
  | cons i places ih =>
    have hi := hplaces i List.mem_cons_self
    have ih := ih fun j hj => hplaces j (List.mem_cons_of_mem _ hj)
    by_cases hbit : bits.testBit i
    · rw [List.filter_cons_of_pos hbit, List.map_cons, List.sum_cons, ih, trace_basis hi,
        List.countP_cons]
      by_cases hmask : traceMask.testBit i
      · simp only [hbit, hmask, Bool.and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hbit, hmask]
    · rw [List.filter_cons_of_neg hbit, ih, List.countP_cons]
      simp [hbit]

/-- **The verifier's test is that the trace is zero.** A field element passes `traceZero`
exactly if the sum of its 128 conjugates is zero. -/
theorem traceZero_iff (x : F128) : traceZero x = true ↔ trace x = 0 := by
  have hx : x = fieldOfNat (x.toBitVec.toNat % 2 ^ 128) := by
    apply ConcreteBF128Ghash.ext
    apply BitVec.eq_of_toNat_eq
    simp only [fieldOfNat, toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.mod_mod]
    exact (Nat.mod_eq_of_lt x.toBitVec.isLt).symm
  have htrace : trace x
      = (((List.range 128).countP fun i =>
          x.toBitVec.toNat.testBit i && traceMask.testBit i : ℕ) : F128) := by
    conv_lhs => rw [hx]
    rw [fieldOfNat_mod_two_pow, trace_sum, List.map_map]
    exact sum_trace_basis _ _ fun i hi => List.mem_range.mp hi
  have hcount : (List.range 128).countP (x.toBitVec.toNat &&& traceMask).testBit
      = (List.range 128).countP fun i => x.toBitVec.toNat.testBit i && traceMask.testBit i := by
    congr 1
    funext i
    exact Nat.testBit_and _ _ _
  rw [htrace, CharP.cast_eq_zero_iff F128 2, traceZero, evenBits, hcount, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero]

/-! ## The dual basis -/

/-- The matrix of the trace of the products of two basis elements, a row as an integer: bit `j`
of row `i` is the trace of `X ^ i * X ^ j`. -/
def gram (mul : F128 → F128 → F128) : Array ℕ :=
  (Array.range 128).map fun i =>
    (List.range 128).foldl
      (fun row j =>
        if traceZero (mul (fieldOfNat (2 ^ i)) (fieldOfNat (2 ^ j))) then row else row ||| 2 ^ j)
      0

/-- A matrix in the middle of its inversion: what is left of it, and what the same row
operations have made of the identity. -/
structure Elimination where
  /-- The matrix, a row as an integer. -/
  matrix : Array ℕ
  /-- The identity under the same operations. -/
  inverse : Array ℕ

/-- One step of the inversion, for the column `column`: the first row from `column` on with that
bit is swapped into its place, and added to every other row that has the bit. -/
def Elimination.step (e : Elimination) (column : ℕ) : Elimination :=
  let pivot :=
    ((List.range 128).find? fun row =>
      column ≤ row && (e.matrix.getD row 0).testBit column).getD column
  let matrix := e.matrix.swapIfInBounds column pivot
  let inverse := e.inverse.swapIfInBounds column pivot
  let pivotRow := matrix.getD column 0
  let pivotInverse := inverse.getD column 0
  { matrix := matrix.mapIdx fun row value =>
      if row ≠ column ∧ value.testBit column then value ^^^ pivotRow else value
    inverse := inverse.mapIdx fun row value =>
      if row ≠ column ∧ (matrix.getD row 0).testBit column then value ^^^ pivotInverse
      else value }

/-- **The dual basis** (`TraceBasis::dual`): the rows of the inverse of the matrix of the trace,
which Gauss–Jordan elimination gives. Entry `j` is the element `d` with the trace of `X ^ i * d`
equal to 1 for `i = j`, and to 0 for every other `i`. -/
def dualBasis (mul : F128 → F128 → F128) : Array F128 :=
  ((List.range 128).foldl Elimination.step
    { matrix := gram mul, inverse := (Array.range 128).map (2 ^ ·) }).inverse.map fieldOfNat

/-! ## Maps that are linear in the bits of a word -/

/-- The sums of up to eight coefficients, for each byte (a table of `BitLinearMap`): entry `b` is
the sum of the coefficients at the set bits of `b`. With fewer than eight coefficients, the
higher bits of `b` count for nothing. -/
def bitTable (coefficients : List F128) : Array F128 :=
  let sums := coefficients.foldl (fun table coefficient => table ++ table.map (· + coefficient))
    #[0]
  (Array.range 256).map fun byte => sums.getD (byte % sums.size) 0

/-- A map that is linear in the bits of a word, with a coefficient for each bit
(`BitLinearMap`): a table for each eight coefficients. -/
structure BitLinear where
  /-- The tables: table `k` is for the bits `8 k` to `8 k + 7`. -/
  tables : Array (Array F128)

/-- The map with the coefficients `coefficients` (`BitLinearMap::new`). -/
def BitLinear.new (coefficients : Array F128) : BitLinear where
  tables := (Array.range ((coefficients.size + 7) / 8)).map fun group =>
    bitTable (coefficients.extract (8 * group) (8 * group + 8)).toList

/-- **The value of the map at a word** (`BitLinearMap::at`): the sum of the coefficients at the
set bits of the word, taken a byte at a time. -/
def BitLinear.at (map : BitLinear) (word : F128) : F128 :=
  let bits := word.toBitVec.toNat
  (List.range 16).foldl
    (fun sum k => sum + (map.tables.getD k #[]).getD (bits >>> (8 * k) &&& 255) 0) 0

/-! ## Small cases -/

-- The basis that the elimination gives is the dual basis: the trace of `X ^ i * d j` is zero
-- exactly if `i` is not `j` (`trace_dual_extracts_each_coordinate` in the Rust).
#guard
  let dual := dualBasis F128.mulFast
  dual.size == 128
    && (List.range 128).all fun i => (List.range 128).all fun j =>
      traceZero (F128.mulFast (fieldOfNat (2 ^ i)) (dual.getD j 0)) == (i != j)

-- The first two elements of the dual basis and the last, as the Rust has them.
#guard
  let dual := dualBasis F128.mulFast
  dual.getD 0 0 == fieldOfNat 0x2082082082082082082082082082083
    && dual.getD 1 0 == fieldOfNat 0x830c30c30c30c30c30c30c30c30c3081
    && dual.getD 127 0 == fieldOfNat 0x4104104104104104104104104104106

-- With 12 coefficients the map has two tables, and the bits of a word from the 12th on count
-- for nothing.
#guard
  let coefficients := (Array.range 12).map fun k => fieldOfNat (k + 1)
  let map := BitLinear.new coefficients
  map.tables.size == 2
    && map.at (fieldOfNat 0xf805) == fieldOfNat 1 + fieldOfNat 3 + fieldOfNat 12
    && map.at (fieldOfNat 0x1000) == 0

-- A map that is linear in bits takes a word to the sum of the coefficients of its set bits.
#guard
  let coefficients := (Array.range 128).map fun k => fieldOfNat ((k + 1) * 0x9E3779B97F4A7C15)
  let map := BitLinear.new coefficients
  let word := 0x8000000000000000000000000000f00d
  map.tables.size == 16
    && map.at (fieldOfNat word)
      == ((List.range 128).filter word.testBit).foldl (fun sum k => sum + coefficients.getD k 0) 0

end PQZcash.Hinoki.RingSwitch
