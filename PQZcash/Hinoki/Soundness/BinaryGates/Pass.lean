module

public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.Soundness.BinaryGates.Gates

@[expose] public section

/-!
# A pass over the gates of the binary circuit is the sum that it is for

`Circuit.pass` in `PQZcash/Hinoki/RingSwitch/Circuit.lean` is the verifier's pass over the gates
of the binary circuit. It reads the gates from the circuit's bytes and takes its sums block by
block, so that the high weight of a block is multiplied in once. That file checks on small
circuits that a pass gives the sum that it is for, and proves nothing of it. This file proves
it, with the product of the field, and proves that a pass is linear.

## What is proved

* **A pass is the sum** (`pass_eq_flat`): it is `flat` of the gates that it reads (`readGates`),
  the sum with a term for each gate and two for each product, and no blocks.
* **A pass is linear** (`pass_linear`) in the values of the bits and the value of the constant
  of a form, together.
* **A pass is a weighted sum of the bits plus a constant** (`pass_eq_sum`). The weight of a bit
  is `coefficient`, the pass at the bits that are all zero but this one. The constant is
  `Circuit.constant`.

The three hold of any bytes and any weights. The circuit need not be one that `Circuit.read?`
returns, and the halves of the weights may have any sizes.

## How a pass is followed

One gate of a pass (`Circuit.gate`) is taken here in two halves. `join` adds the values of the
gate that `read` reads to the sums of the open blocks, and ends a block of products. `close`
ends a block of gates.

`worth` is what the sums are worth before a gate: the total, plus the sum of each open block
times the high weight that the block joins the total with. `join` adds the gate's terms of the
sum to it (`worth_join`), and `close` does not change it (`worth_close`). So after the last gate
the sums are worth the whole sum (`worth_gatesFrom`), which is what a pass returns
(`worth_last`).

Where a pass finds no block of products open, it leaves the sums over the factors out of the
total. It loses nothing, as those sums are then zero (`Settled`).

## What is not proved

Nothing here says what the sum means for the committed bits. Nothing is proved of
`F128.mulFast` either: that a pass with it is the pass with the product of the field is
`Circuit.answer_eq`.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields
open Finset

/-! ## The products of a pass, and the gates that it reads -/

/-- A weight times a value, by the product of the field, is the product. -/
theorem timesValue_mul (weight value : F128) :
    timesValue (· * ·) weight value = weight * value := by
  unfold timesValue
  split
  · rename_i hzero
    rw [hzero, mul_zero]
  · split
    · rename_i hone
      rw [hone, mul_one]
    · rfl

/-- `count` gates are read, from any position. -/
private theorem length_reads (c : Circuit) (slots derived : Array F128) (unit : F128)
    (count position : ℕ) : (reads c slots derived unit count position).length = count := by
  induction count generalizing position with
  | zero => rfl
  | succ count ih => simp only [reads, List.length_cons, ih]

/-- There is a gate read for each gate of the circuit. -/
theorem length_readGates (c : Circuit) (slots : Array F128) (unit : F128) :
    (readGates c slots unit).length = c.gates :=
  length_reads c slots (derived c slots unit) unit c.gates c.gatesAt

/-! ## One gate of a pass, in two halves

`Circuit.gate` adds the values of a gate to its sums and then, if a block of gates ends, adds
the block to the total. The two halves are apart here, for a gate as `read` reads it and with
the product of the field, so that each is followed alone. -/

/-- The first half of one gate of a pass (`Circuit.gate`), for the gate as it is read. The
gate's value joins the sum of its block of gates, and the values of its factors join the left
and the right sum. A block of products that ends joins the total. -/
private def join (w : Projection) (index : ℕ) (gate : Read) (sums : Circuit.Sums) :
    Circuit.Sums :=
  let place := index % w.gate.low.size
  let high := w.gate.high.getD (index / w.gate.low.size) 0
  let gates := sums.gates + w.gate.low.getD place 0 * gate.sum
  match gate.factors with
  | some (left, right) =>
    let productPlace := sums.products % w.product.low.size
    let lefts := sums.left + w.product.low.getD productPlace 0 * left
    let rights :=
      sums.right + w.product.low.getD productPlace 0 * (w.gate.low.getD place 0 * right)
    if productPlace + 1 = w.product.low.size then
      let productHigh := w.product.high.getD (sums.products / w.product.low.size) 0
      { total := sums.total + lefts * productHigh + rights * (productHigh * (w.eta * high))
        gates := gates, left := 0, right := 0, products := sums.products + 1
        next := gate.next }
    else
      { sums with
        gates := gates, left := lefts, right := rights, products := sums.products + 1
        next := gate.next }
  | none => { sums with gates := gates, next := gate.next }

/-- The second half of one gate of a pass (`Circuit.gate`). If the block of gates ends with the
gate `index`, or the gate is the last of `count`, the sum of the block joins the total, and so
does what there is of the right sum. -/
private def close (w : Projection) (count index : ℕ) (after : Circuit.Sums) : Circuit.Sums :=
  let high := w.gate.high.getD (index / w.gate.low.size) 0
  if index % w.gate.low.size + 1 = w.gate.low.size ∨ index + 1 = count then
    let total := after.total + after.gates * high
    { after with
      total :=
        if after.products % w.product.low.size = 0 then total
        else
          total + after.right
            * (w.product.high.getD (after.products / w.product.low.size) 0 * (w.eta * high))
      gates := 0, right := 0 }
  else after

/-- **One gate of a pass is its two halves**, with the product of the field: `join` for the gate
that `read` reads at the position of the sums, and then `close`. -/
private theorem gate_eq_close_join (c : Circuit) (w : Projection) (slots derived : Array F128)
    (unit : F128) (count index : ℕ) (sums : Circuit.Sums) :
    c.gate (Scale.of (· * ·) w) w slots derived unit count index sums
      = close w count index (join w index (read c slots derived unit sums.next) sums) := by
  unfold Circuit.gate close join read
  simp only [Scale.of, timesValue_mul]
  -- Both sides branch on the byte that says whether the gate has a product.
  by_cases hflag : byteAt c.bytes
      (c.form slots derived unit (sums.next + if c.tagged then 12 else 4)).next = 1
  · simp only [hflag, ↓reduceIte]
  · simp only [hflag, ↓reduceIte]

/-! ## What the sums are worth -/

/-- If `n` is not in the last place of a block of `L`, then `n + 1` is in the same block, one
place on. The hypothesis is the test that a pass makes. For `L = 0` it holds of every `n`, and
so does the claim, which is why nothing here asks that a block has a place. -/
private theorem succ_div_mod {n L : ℕ} (h : n % L + 1 ≠ L) :
    (n + 1) / L = n / L ∧ (n + 1) % L = n % L + 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hlt : n % L + 1 < L := by
      have := Nat.mod_lt n hL
      omega
    have hn : n + 1 = n % L + 1 + L * (n / L) := by
      have := Nat.mod_add_div n L
      omega
    rw [hn, Nat.add_mul_div_left _ _ hL, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt, Nat.zero_add]
    exact ⟨rfl, rfl⟩

/-- **What the sums of a pass are worth** before the gate `index`: the total, plus the sum of
each open block times the high weight that the block joins the total with. For the right sum
that is the high weight of the block of products, times `eta` and the high weight of the block
of gates. -/
private def worth (w : Projection) (index : ℕ) (sums : Circuit.Sums) : F128 :=
  let high := w.gate.high.getD (index / w.gate.low.size) 0
  let productHigh := w.product.high.getD (sums.products / w.product.low.size) 0
  sums.total + sums.gates * high + sums.left * productHigh
    + sums.right * (productHigh * (w.eta * high))

/-- The sums over the factors are zero where no block of products is open: if the products so
far fill their blocks, the left and the right sum are zero. A pass leaves these sums out of the
total where it finds no block of products open, and by this it loses nothing. -/
private def Settled (w : Projection) (sums : Circuit.Sums) : Prop :=
  sums.products % w.product.low.size = 0 → sums.left = 0 ∧ sums.right = 0

/-- After the first half of a gate, the next gate is where the gate that was read ends. -/
private theorem next_join (w : Projection) (index : ℕ) (gate : Read) (sums : Circuit.Sums) :
    (join w index gate sums).next = gate.next := by
  rcases gate with ⟨sum, _ | ⟨left, right⟩, next⟩
  · rfl
  · simp only [join]
    split <;> rfl

/-- The first half of a gate keeps `Settled`: a block of products that ends has its sums set to
zero, and one that goes on is open. -/
private theorem settled_join {w : Projection} {sums : Circuit.Sums} (h : Settled w sums)
    (index : ℕ) (gate : Read) : Settled w (join w index gate sums) := by
  rcases gate with ⟨sum, _ | ⟨left, right⟩, next⟩
  · exact h
  · simp only [join]
    split
    · exact fun _ => ⟨rfl, rfl⟩
    · rename_i hplace
      intro hzero
      have hmod : (sums.products + 1) % w.product.low.size = 0 := hzero
      rw [(succ_div_mod hplace).2] at hmod
      omega

/-- **The first half of a gate adds the gate's terms of the sum to what the sums are worth.**
What the sums are worth after it, with the sum over the gates that follow, is what they were
worth with the sum over the gates from this one on. -/
private theorem worth_join (w : Projection) (index : ℕ) (gate : Read) (rest : List Read)
    (sums : Circuit.Sums) :
    worth w index (join w index gate sums)
        + flat w rest (index + 1) (join w index gate sums).products
      = worth w index sums + flat w (gate :: rest) index sums.products := by
  rcases gate with ⟨sum, _ | ⟨left, right⟩, next⟩
  · -- No product: the gate's value joins the sum of its block.
    simp only [join, worth, weight, flat]
    ring
  · simp only [join]
    split
    · -- The block of products ends: its sums join the total with their high weights.
      simp only [worth, weight, flat]
      ring
    · -- The block of products goes on: the next product has the same high weight.
      rename_i hplace
      simp only [worth, weight, flat, (succ_div_mod hplace).1]
      ring

/-- The second half of a gate keeps the position of the next gate. -/
private theorem next_close (w : Projection) (count index : ℕ) (after : Circuit.Sums) :
    (close w count index after).next = after.next := by
  unfold close
  split <;> rfl

/-- The second half of a gate keeps the number of products. -/
private theorem products_close (w : Projection) (count index : ℕ) (after : Circuit.Sums) :
    (close w count index after).products = after.products := by
  unfold close
  split <;> rfl

/-- The second half of a gate keeps `Settled`: it changes neither the left sum nor the number
of products, and leaves the right sum or sets it to zero. -/
private theorem settled_close {w : Projection} {after : Circuit.Sums} (h : Settled w after)
    (count index : ℕ) : Settled w (close w count index after) := by
  unfold close
  split
  · exact fun hzero => ⟨(h hzero).1, rfl⟩
  · exact h

/-- The last gate ends its block of gates: after it the sum of the block and the right sum are
zero. -/
private theorem gates_close (w : Projection) {count index : ℕ} (h : index + 1 = count)
    (after : Circuit.Sums) :
    (close w count index after).gates = 0 ∧ (close w count index after).right = 0 := by
  unfold close
  rw [ite_eq_left (Or.inr h)]
  exact ⟨rfl, rfl⟩

/-- **The second half of a gate does not change what the sums are worth**, from before the gate
`index` to before the next one. A block of gates that goes on has the same high weight for the
next gate. One that ends has joined the total, and the right sum with it, unless no block of
products is open, where the right sum is zero (`Settled`). -/
private theorem worth_close {w : Projection} {after : Circuit.Sums} (h : Settled w after)
    (count index : ℕ) : worth w (index + 1) (close w count index after) = worth w index after := by
  unfold close
  split
  · simp only [worth]
    split
    · rename_i hzero
      rw [(h hzero).2]
      ring
    · ring
  · rename_i hblock
    simp only [worth, (succ_div_mod fun hplace => hblock (Or.inl hplace)).1]

/-! ## A pass is the sum -/

/-- The gates of a pass keep `Settled`. -/
private theorem settled_gatesFrom (c : Circuit) (w : Projection) (slots derived : Array F128)
    (unit : F128) (count remaining index : ℕ) {sums : Circuit.Sums} (h : Settled w sums) :
    Settled w
      (c.gatesFrom (Scale.of (· * ·) w) w slots derived unit count remaining index sums) := by
  induction remaining generalizing index sums with
  | zero => exact h
  | succ remaining ih =>
    rw [Circuit.gatesFrom, gate_eq_close_join]
    exact ih (index + 1) (settled_close (settled_join h index _) count index)

/-- After the gates from `index` to the last of `count`, the sum of the block of gates and the
right sum are zero, as the last gate ends its block. If no gate is left, they have to be zero
before. -/
private theorem gates_gatesFrom (c : Circuit) (w : Projection) (slots derived : Array F128)
    (unit : F128) {count remaining index : ℕ} (hcount : index + remaining = count)
    {sums : Circuit.Sums} (h : index = count → sums.gates = 0 ∧ sums.right = 0) :
    (c.gatesFrom (Scale.of (· * ·) w) w slots derived unit count remaining index sums).gates = 0
      ∧ (c.gatesFrom (Scale.of (· * ·) w) w slots derived unit count remaining index
        sums).right = 0 := by
  induction remaining generalizing index sums with
  | zero => exact h hcount
  | succ remaining ih =>
    rw [Circuit.gatesFrom, gate_eq_close_join]
    exact ih (by omega) fun hlast => gates_close w hlast _

/-- **The gates of a pass add their sum to what the sums are worth.** After the gates from
`index` to the last of `count`, the sums are worth what they were worth before, plus `flat` of
the gates that are read from the position of the sums on. -/
private theorem worth_gatesFrom (c : Circuit) (w : Projection) (slots derived : Array F128)
    (unit : F128) {count remaining index : ℕ} (hcount : index + remaining = count)
    {sums : Circuit.Sums} (h : Settled w sums) :
    worth w count
        (c.gatesFrom (Scale.of (· * ·) w) w slots derived unit count remaining index sums)
      = worth w index sums
        + flat w (reads c slots derived unit remaining sums.next) index sums.products := by
  induction remaining generalizing index sums with
  | zero =>
    rw [← hcount]
    simp only [Circuit.gatesFrom, reads, flat, add_zero]
  | succ remaining ih =>
    -- The gates after this one add their sum, by induction, and this gate adds its terms.
    rw [Circuit.gatesFrom, gate_eq_close_join,
      ih (by omega) (settled_close (settled_join h index _) count index), next_close, next_join,
      products_close, worth_close (settled_join h index _), worth_join]
    rfl

/-- After the last gate, the sums are worth what a pass returns: the total, plus what is left
of the left sum if a block of products is open. -/
private theorem worth_last {w : Projection} {last : Circuit.Sums} (hsettled : Settled w last)
    (hgates : last.gates = 0) (hright : last.right = 0) (count : ℕ) :
    (if last.products % w.product.low.size = 0 then last.total
      else last.total
        + last.left * w.product.high.getD (last.products / w.product.low.size) 0)
      = worth w count last := by
  simp only [worth, hgates, hright, zero_mul, add_zero]
  split
  · rename_i hzero
    rw [(hsettled hzero).1, zero_mul, add_zero]
  · rfl

/-- **A pass is the sum that it is for**, with the product of the field: `flat` of the gates
that it reads, from the first gate and the first product on. It holds of any bytes and any
weights. The sums start worth nothing, the gates add their sum (`worth_gatesFrom`), and after
the last gate the sums are worth what the pass returns (`worth_last`). -/
theorem pass_eq_flat (c : Circuit) (w : Projection) (slots : Array F128) (unit : F128) :
    c.pass (Scale.of (· * ·) w) w slots unit = flat w (readGates c slots unit) 0 0 := by
  -- At the start no block is open, and the sums are worth nothing.
  have hstart : Settled w ⟨0, 0, 0, 0, 0, c.gatesAt⟩ := fun _ => ⟨rfl, rfl⟩
  have hzero : worth w 0 ⟨0, 0, 0, 0, 0, c.gatesAt⟩ = 0 := by
    simp only [worth, zero_mul, add_zero]
  -- After the last gate the sums are worth the sum over the gates.
  have hworth :=
    worth_gatesFrom c w slots (derived c slots unit) unit (Nat.zero_add c.gates) hstart
  rw [hzero, zero_add] at hworth
  -- And they are worth what the pass returns.
  have hlast := gates_gatesFrom c w slots (derived c slots unit) unit (Nat.zero_add c.gates)
    (sums := ⟨0, 0, 0, 0, 0, c.gatesAt⟩) fun _ => ⟨rfl, rfl⟩
  rw [readGates, ← hworth]
  exact worth_last (settled_gatesFrom c w slots _ unit c.gates c.gates 0 hstart) hlast.1 hlast.2 _

/-! ## A pass is linear

A pass takes the values of the bits from a table, where an entry past the end counts as zero.
Below, the table `x` is `a` times the table `u` plus the table `v`, and the constant of a form
is `a * unitU + unitV`. Each value that a pass reads is then `a` times its value for `u` and
`unitU`, plus its value for `v` and `unitV`: the wires, the forms, the derived wires and the
gates. The bytes say where a form ends and which gates have a product, so the three readings
agree on that. -/

/-- The table `x` is `a` times the table `u` plus the table `v`, entry by entry. An entry past
the end of a table counts as zero, as it does for a pass. -/
private def Combines (a : F128) (x u v : Array F128) : Prop :=
  ∀ i, x.getD i 0 = a * u.getD i 0 + v.getD i 0

/-- Three tables that combine still do with one more entry each, if the entries combine. The
tables have to have one size, so that the new entries have one index. -/
private theorem Combines.push {a : F128} {x u v : Array F128} (h : Combines a x u v)
    (hx : x.size = u.size) (hv : v.size = u.size) {yx yu yv : F128} (hy : yx = a * yu + yv) :
    Combines a (x.push yx) (u.push yu) (v.push yv) := by
  intro i
  have hi := h i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hx, hv] at hi ⊢
  split
  · exact hy
  · exact hi

/-- The sum of the values of wires, read byte by byte, is linear in the values of the bits and
of the derived wires, and in the sum that the wires are added to. -/
private theorem wires_linear (bytes : ByteArray) (tagged : Bool) {a : F128}
    {x u v dx du dv : Array F128} (h : Combines a x u v) (hd : Combines a dx du dv)
    (count position : ℕ) {sx su sv : F128} (hs : sx = a * su + sv) :
    Circuit.wires bytes tagged x dx count position sx
      = a * Circuit.wires bytes tagged u du count position su
        + Circuit.wires bytes tagged v dv count position sv := by
  induction count generalizing position sx su sv with
  | zero => exact hs
  | succ count ih =>
    simp only [Circuit.wires]
    split
    · apply ih
      split
      · rw [hs, h _]
        ring
      · rw [hs, hd _]
        ring
    · apply ih
      rw [hs, h _]
      ring

/-- `wires_linear` for the wires of a circuit with derived wires, read eight bytes at a time. -/
private theorem wiresTagged_linear (bytes : ByteArray) {a : F128} {x u v dx du dv : Array F128}
    (h : Combines a x u v) (hd : Combines a dx du dv) (count position : ℕ) {sx su sv : F128}
    (hs : sx = a * su + sv) :
    Circuit.wiresTagged bytes x dx count position sx
      = a * Circuit.wiresTagged bytes u du count position su
        + Circuit.wiresTagged bytes v dv count position sv := by
  induction count generalizing position sx su sv with
  | zero => exact hs
  | succ count ih =>
    simp only [Circuit.wiresTagged]
    apply ih
    split
    · rw [hs, h _]
      ring
    · rw [hs, hd _]
      ring

/-- `wires_linear` for the wires of a circuit without derived wires, read eight bytes at a
time. -/
private theorem wiresPlain_linear (bytes : ByteArray) {a : F128} {x u v : Array F128}
    (h : Combines a x u v) (count position : ℕ) {sx su sv : F128} (hs : sx = a * su + sv) :
    Circuit.wiresPlain bytes x count position sx
      = a * Circuit.wiresPlain bytes u count position su
        + Circuit.wiresPlain bytes v count position sv := by
  induction count generalizing position sx su sv with
  | zero => exact hs
  | succ count ih =>
    simp only [Circuit.wiresPlain]
    apply ih
    rw [hs, h _]
    ring

/-- A form ends at the same position whatever the values are. -/
private theorem form_next (c : Circuit) (slots derived : Array F128) (unit : F128)
    (position : ℕ) :
    (c.form slots derived unit position).next = Circuit.afterForm c.bytes c.tagged position :=
  rfl

/-- **The value of a form is linear** in the values of the bits, of the derived wires and of the
constant, together. The bytes alone say which of the three ways the wires are read. -/
private theorem form_linear (c : Circuit) {a : F128} {x u v dx du dv : Array F128}
    (h : Combines a x u v) (hd : Combines a dx du dv) (unitU unitV : F128) (position : ℕ) :
    (c.form x dx (a * unitU + unitV) position).value
      = a * (c.form u du unitU position).value + (c.form v dv unitV position).value := by
  have hconstant : (if byteAt c.bytes position = 0 then 0 else a * unitU + unitV)
      = a * (if byteAt c.bytes position = 0 then 0 else unitU)
        + if byteAt c.bytes position = 0 then 0 else unitV := by
    split <;> ring
  simp only [Circuit.form]
  split
  · split
    · exact wiresTagged_linear c.bytes h hd _ _ hconstant
    · exact wiresPlain_linear c.bytes h _ _ hconstant
  · exact wires_linear c.bytes c.tagged h hd _ _ hconstant

/-- The values of the derived wires are linear in the values of the bits and of the constant:
derived wires that combine still do after `count` more. The three tables have one size
throughout, and the next derived wire is at one position. -/
private theorem derive_linear (c : Circuit) {a : F128} {x u v : Array F128}
    (h : Combines a x u v) (unitU unitV : F128) (count : ℕ) {dx du dv : Array F128} (next : ℕ)
    (hx : dx.size = du.size) (hv : dv.size = du.size) (hd : Combines a dx du dv) :
    Combines a (c.derive x (a * unitU + unitV) count ⟨dx, next⟩).values
      (c.derive u unitU count ⟨du, next⟩).values (c.derive v unitV count ⟨dv, next⟩).values := by
  induction count generalizing dx du dv next with
  | zero => exact hd
  | succ count ih =>
    simp only [Circuit.derive, form_next]
    exact ih _ (by rw [Array.size_push, Array.size_push, hx])
      (by rw [Array.size_push, Array.size_push, hv])
      (hd.push hx hv (form_linear c h hd unitU unitV next))

/-- **The sum over the gates that are read is linear** in the values of the bits, of the derived
wires and of the constant. The three readings have a product at the same gates, as the byte that
says so is at a position that the values do not move. -/
private theorem flat_reads_linear (c : Circuit) (w : Projection) {a : F128}
    {x u v dx du dv : Array F128} (h : Combines a x u v) (hd : Combines a dx du dv)
    (unitU unitV : F128) (count position index product : ℕ) :
    flat w (reads c x dx (a * unitU + unitV) count position) index product
      = a * flat w (reads c u du unitU count position) index product
        + flat w (reads c v dv unitV count position) index product := by
  induction count generalizing position index product with
  | zero => simp only [reads, flat, mul_zero, add_zero]
  | succ count ih =>
    by_cases hflag : byteAt c.bytes
        (Circuit.afterForm c.bytes c.tagged (position + if c.tagged then 12 else 4)) = 1
    · simp only [reads, read, form_next, hflag, ↓reduceIte, flat, ih, form_linear c h hd,
        h (wordAt c.bytes position % 4294967296)]
      ring
    · simp only [reads, read, form_next, hflag, ↓reduceIte, flat, ih, form_linear c h hd,
        h (wordAt c.bytes position % 4294967296)]
      ring

/-- **A pass is linear in the values of the bits and of the constant.** If each entry of the
table `x` is `a` times the entry of `u` plus the entry of `v`, where an entry past the end
counts as zero, then the pass at `x` with the constant `a * unitU + unitV` is `a` times the pass
at `u` with `unitU`, plus the pass at `v` with `unitV`. The tables may have any sizes. -/
theorem pass_linear (c : Circuit) (w : Projection) {x u v : Array F128} (a unitU unitV : F128)
    (h : ∀ i, x.getD i 0 = a * u.getD i 0 + v.getD i 0) :
    c.pass (Scale.of (· * ·) w) w x (a * unitU + unitV)
      = a * c.pass (Scale.of (· * ·) w) w u unitU + c.pass (Scale.of (· * ·) w) w v unitV := by
  -- The derived wires combine, from none on.
  have hderived : Combines a (derived c x (a * unitU + unitV)) (derived c u unitU)
      (derived c v unitV) :=
    derive_linear c h unitU unitV c.derived c.derivedAt rfl rfl fun i => by simp
  rw [pass_eq_flat, pass_eq_flat, pass_eq_flat]
  exact flat_reads_linear c w h hderived unitU unitV c.gates c.gatesAt 0 0

/-! ## A pass is a weighted sum of the bits -/

/-- Entry `i` of the table of the first `k` values of `f` is `f i`, and zero from `k` on. -/
private theorem getD_map_range (f : ℕ → F128) (k i : ℕ) :
    ((Array.range k).map f).getD i 0 = if i < k then f i else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split <;> rfl

/-- The table `single slot` is one at `slot` and zero elsewhere. -/
private theorem getD_single (slot i : ℕ) :
    (single slot).getD i 0 = if i = slot then 1 else 0 := by
  rw [single, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_replicate,
    Array.getElem?_replicate]
  split
  · rfl
  · split <;> rfl

/-- Every entry of a table of zeros is zero. -/
private theorem getD_replicate_zero (n i : ℕ) :
    (Array.replicate n (0 : F128)).getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **A pass takes the values of the bits by their entries alone**: two tables with the same
entries, where an entry past the end counts as zero, give the same pass. So a pass does not see
the size of the table. -/
theorem pass_congr (c : Circuit) (w : Projection) {x y : Array F128}
    (h : ∀ i, x.getD i 0 = y.getD i 0) (unit : F128) :
    c.pass (Scale.of (· * ·) w) w x unit = c.pass (Scale.of (· * ·) w) w y unit := by
  have hpass := pass_linear c w 0 0 unit (x := x) (u := y) (v := y) fun i => by
    rw [h i, zero_mul, zero_add]
  simp only [zero_mul, zero_add] at hpass
  exact hpass

/-- A pass at bits that are all zero, with zero for the constant of a form, is zero: it is
linear, so it is its own double. -/
private theorem pass_zero (c : Circuit) (w : Projection) {x : Array F128}
    (h : ∀ i, x.getD i 0 = 0) : c.pass (Scale.of (· * ·) w) w x 0 = 0 := by
  have hpass := pass_linear c w 1 0 0 (x := x) (u := x) (v := x) fun i => by
    rw [h i, mul_zero, add_zero]
  rw [mul_zero, add_zero, one_mul] at hpass
  exact left_eq_add.mp hpass

/-- A pass at the table of the first `k` values of `f`, with zero for the constant of a form, is
the sum of those values, each with the weight that the gates give its bit. One more value adds
that value times the pass at `single k`. -/
private theorem pass_map_range (c : Circuit) (w : Projection) (f : ℕ → F128) (k : ℕ) :
    c.pass (Scale.of (· * ·) w) w ((Array.range k).map f) 0
      = ∑ slot ∈ range k, coefficient c w slot * f slot := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    exact pass_zero c w fun i => by rw [getD_map_range, ite_eq_right (Nat.not_lt_zero i)]
  | succ k ih =>
    -- The table of `k + 1` values is `f k` times `single k`, plus the table of `k` values.
    have hpass := pass_linear c w (f k) 0 0 (x := (Array.range (k + 1)).map f) (u := single k)
      (v := (Array.range k).map f) fun i => by
        rw [getD_map_range, getD_map_range, getD_single]
        rcases Nat.lt_trichotomy i k with hlt | heq | hgt
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hlt, mul_zero,
            zero_add]
        · rw [ite_eq_left (by omega), ite_eq_left heq, ite_eq_right (by omega), heq, mul_one,
            add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            mul_zero, zero_add]
    rw [mul_zero, add_zero] at hpass
    rw [hpass, ih, Finset.sum_range_succ, coefficient, add_comm, mul_comm]

/-- **A pass is a weighted sum of the bits plus a constant.** The weight of a bit is
`coefficient`, the pass at the bits that are all zero but this one. The constant is the value
`unit` of a form's constant times `Circuit.constant`, the pass at the bits that are all zero
with one for that value. The table of the bits may have any size. -/
theorem pass_eq_sum (c : Circuit) (w : Projection) (slots : Array F128) (unit : F128) :
    c.pass (Scale.of (· * ·) w) w slots unit
      = ∑ slot ∈ range slots.size, coefficient c w slot * slots.getD slot 0
        + unit * c.constant (Scale.of (· * ·) w) w := by
  -- The pass is `unit` times the pass at no bits with the constant one, plus the pass at the
  -- bits with the constant zero.
  have hunit := pass_linear c w unit 1 0 (x := slots) (u := Array.replicate c.bits 0)
    (v := slots) fun i => by rw [getD_replicate_zero, mul_zero, zero_add]
  rw [mul_one, add_zero] at hunit
  rw [hunit, Circuit.constant, ← pass_map_range c w (fun slot => slots.getD slot 0) slots.size,
    add_comm]
  -- The table of the bits has the entries of the table of its own values.
  congr 1
  apply pass_congr
  intro i
  rw [getD_map_range]
  by_cases hi : i < slots.size
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl

end PQZcash.Hinoki.RingSwitch.Gates
