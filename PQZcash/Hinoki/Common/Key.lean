module

public import PQZcash.Hinoki.Common.Policy
public import PQZcash.Hinoki.Relation.WriteBytes
public import PQZcash.Hinoki.RingSwitch.Circuit

@[expose] public section

/-!
# The chunked S1 circuit digest

The interchange format of `Relation.parse` carries field elements at each
use. The S1 key instead stores a table in compiler order and writes indices
into it. Reconstruct those indices from the relation. For binary circuits
this covers listed gates with no temporary products, word additions or
permutation of the separated witness, as in the upstream known answers.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Hinoki.Relation RingSwitch CompPoly.Bytes

/-- A section is a sequence of tagged hashes of nonempty chunks followed
by the end tag and the total length before hashing. -/
def chunked (bytes : ByteArray) : ByteArray := Id.run do
  let size := 65536
  let mut out := ByteArray.empty
  for i in [0:bytes.size:size] do
    let chunk := bytes.extract i (i + size)
    let hash := Hash.Blake2s.digest #v[72, 105, 110, 111, 107, 105, 75, 67] chunk.toList
    out := (out.push 1) ++ ⟨hash.toArray⟩
  return putU64 (out.push 0) bytes.size

namespace CircuitDigest

def putIndexedForm (indices : Std.HashMap ℕ ℕ) (out : ByteArray) (form : List Term) :
    Option ByteArray := do
  let mut buf := putU32 out form.length
  for term in form do
    buf := putU32 (putU32 buf term.slot) (← indices[term.coefficient.val]?)
  return buf

/-- Short slot numbers and indexed coefficients of `relation_fields`. -/
def fields (r : Relation) (coefficients : ByteArray) : Option ByteArray := do
  guard (coefficients.size % 32 = 0)
  let mut indices : Std.HashMap ℕ ℕ := {}
  for i in [0:coefficients.size:32] do
    let value := ofListLE (coefficients.extract i (i + 32)).toList
    guard (!indices.contains value)
    indices := indices.insert value (i / 32)
  let mut buf := headerBytes r ++ "Pallas relation in short numbers v1".toUTF8
  for slot in r.slots do
    buf := putU32 (putU32 buf slot.bit) slot.width
  buf := putU64 (buf ++ "Pallas coefficients by index v1".toUTF8) indices.size ++ coefficients
  for eq in r.equations do
    buf ← putIndexedForm indices (putU32 buf (← indices[eq.constant.val]?)) eq.linear
  buf := buf ++ factoredBytes r
  for prod in r.products do
    buf := putU32 (putU32 buf prod.equation) prod.forms.length
    for form in prod.forms do
      buf ← putIndexedForm indices buf form
    buf := putU32 buf (← indices[prod.coefficient.val]?)
  for cell in r.publicCells do
    buf := buf ++ publicCellBytes cell
  return buf

def varint (buf : ByteArray) (n : ℕ) : ByteArray :=
  if h : n < 128 then buf.push n.toUInt8
  else varint (buf.push (n.toUInt8 ||| 128)) (n / 128)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The low bit of the wire count carries the constant. The wires themselves
have the same encoding as in the interchange format. -/
def affine (c : Circuit) (buf : ByteArray) (pos : ℕ) : ByteArray × ℕ :=
  let n := wordAt c.bytes (pos + 1)
  let stop := Circuit.afterForm c.bytes c.tagged pos
  let buf := varint buf (2 * n + byteAt c.bytes pos)
  (buf ++ c.bytes.extract (pos + 9) stop, stop)

def gates (c : Circuit) : ByteArray × ℕ := Id.run do
  let mut pos := c.gatesAt
  let mut buf := ByteArray.empty
  for _ in [:c.gates] do
    buf := buf ++ c.bytes.extract pos (pos + 4)
    pos := pos + 4
    if c.tagged then
      buf := varint buf (wordAt c.bytes pos)
      pos := pos + 8
    (buf, pos) := affine c buf pos
    let flag := byteAt c.bytes pos
    buf := buf.push flag.toUInt8
    pos := pos + 1
    if flag = 1 then
      (buf, pos) := affine c buf pos
      (buf, pos) := affine c buf pos
  return (buf, pos)

/-- For consecutive binary addresses the word-addition mask of every block
is zero. Check every address before using that encoding. -/
def placement (c : Circuit) (p : Placement) : Option ByteArray := do
  let header := p.addressesAt - 32
  let first := wordAt c.bytes header
  let mut blocks := ByteArray.empty
  for i in [:c.bits] do
    guard (c.address i = first + i)
    if i % 64 = 0 then
      blocks := putU32 (putU32 (putU64 blocks 0) (first + i)) c.start
  let bindings := c.bytes.extract (p.addressesAt + 4 * c.bits) c.bytes.size
  return "separated binary witness v4".toUTF8 ++ (c.bytes.extract header p.addressesAt).push 0
    ++ chunked blocks ++ bindings

def binary (section_ : BinarySection) : Option ByteArray := do
  guard (section_.additions = 0)
  let c ← Circuit.read? section_
  let mut buf := "bitz-binary-circuit-v7".toUTF8
  let mut pos := c.derivedAt
  if c.tagged then
    let mut forms := ByteArray.empty
    for _ in [:c.derived] do
      (forms, pos) := affine c forms pos
    buf := putU64 "bitz-binary-circuit-v8".toUTF8 c.derived ++ chunked forms
  let (gateBytes, bindingsAt) := gates c
  let stop := bindingsAt + 8 + 32 * wordAt c.bytes bindingsAt
  buf := buf ++ c.bytes.extract pos c.gatesAt ++ chunked gateBytes ++ c.bytes.extract bindingsAt stop
  let out := putU64 "binary circuit placement v2".toUTF8 c.start ++ chunked buf
  match c.placement with
  | none => return out.push 0
  | some p => return out.push 1 ++ chunked (← placement c p)

end CircuitDigest

/-- Compute the S1 circuit digest from the compiled equations and the
coefficient table, without using a digest or a hash state from Rust. -/
def circuitDigest? (r : Relation) (coefficients : ByteArray) : Option Digest := do
  let fields ← CircuitDigest.fields r coefficients
  let binary ← match r.binary with
    | none => some ByteArray.empty
    | some b => CircuitDigest.binary b
  let buf := "Pallas relation in chunks v1".toUTF8 ++ chunked fields
    ++ instanceRuleBytes r.instanceRule ++ binary ++ bitProductsBytes r ++ selectionsBytes r
  return domain "zcash/halo2-bitz/native-pallas-key/v1" buf.toList

end PQZcash.Hinoki.Common
