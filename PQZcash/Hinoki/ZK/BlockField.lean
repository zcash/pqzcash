module

public import PQZcash.Hinoki.ZK.SaltSeedBlake2s
public import PQZcash.Hinoki.ZK.Sampling
public import PQZcash.Fields.Binary128
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The coins that the Rust reads from the bytes of a sample

A sample of the Rust transcript squeezes the requested number of bytes from one state
(`fill_sampling_bytes`, `transcript/mod.rs:67-73`). This file has the readings of those bytes as
coins, on blocks of 32 bytes of the model, and their laws for uniform blocks.

* `leNat f`: the little-endian integer of the bytes `f`.
* `f128OfBlock b`: the element of `F128` whose bits are the little-endian integer of the first
  16 bytes of `b`. This is `F128::from_bytes`, `F128(u128::from_le_bytes(bytes))`
  (`binary_field.rs:25-27`), on the 16 bytes of `Blake2sTranscript::field`
  (`transcript/mod.rs:75-79`).
* `posOfBlock h b`: the low `h` bits of the low 64 bits of that integer. This is
  `field().bits() as usize & (positions - 1)` for `positions = 2 ^ h` on a target with 64-bit
  `usize` (`pcs/beep/mod.rs:690`, `binary_field.rs:17-19`).
* `pallasOfBlocks b₀ b₁`: the little-endian integer of the 64 bytes `b₀ ‖ b₁`, as an element of
  the field. For the Pallas base field this is `Fp::from_uniform_bytes` on 64 sampled bytes
  (`proof/reductions/sumcheck.rs:20-24`).

## Results

* `map_f128OfBlock`: `(uniform Block).map f128OfBlock = uniform F128`. The reading is a
  bijection of 16 bytes, so the coin is exactly uniform.
* `map_posOfBlock`: for `h ≤ 64` the position of a uniform block is a uniform position.
* `map_pallasOfBlocks`: the Pallas coin of two uniform blocks has the law `Sampling.castLaw
  (2 ^ 512)`, the reduction of a uniform integer below `2 ^ 512`. It is not uniform:
  `Sampling.pallasPadLaw_error_bound` bounds its distance from uniform by `pallasError`.

## The blocks of the model against the bytes of the Rust

The transcript oracle of the model answers with 32 bytes whatever the coin. The Rust asks for
16 bytes for a field element and writes the length in the query. `f128OfBlock` and `posOfBlock`
read bytes `0` to `15` of the block and no other byte: bytes `16` to `31` are answered, hashed
into the next query by the model, and never read by a decoder of this file. So the law of the
coin is that of the Rust, and the hashed transcript is not: it holds 16 bytes more for each
field coin.

A Pallas coin of the Rust is one sample of 64 bytes, the blocks `0` and `1` of one squeeze.
A decoder of this file reads it from two blocks of the game. The law of the coin is that of
the Rust, 64 uniform bytes reduced. Whether the two blocks are those of one stream is a
matter of the layout of the transcript: in `Recovery.recoveryWorkChains`
(`RecoverySites.lean`) they are, and the transcript holds one sample of 64 bytes.
-/

namespace PQZcash.Hinoki.ZK.BlockField

open PQZcash.Oracle PQZcash.Fields BF128Ghash Sampling
open scoped ENNReal

/-! ## Bytes -/

/-- The little-endian integer of `n` bytes. -/
def leNat {n : ℕ} (f : Fin n → UInt8) : ℕ := ∑ i : Fin n, (f i).toNat * 256 ^ (i : ℕ)

/-- A byte as a number below `256`. -/
def byteEquiv : UInt8 ≃ Fin 256 where
  toFun x := x.toFin
  invFun i := UInt8.ofFin i
  left_inv _ := rfl
  right_inv _ := rfl

/-- The little-endian reading of `n` bytes is a bijection onto the numbers below `256 ^ n`. -/
def leEquiv (n : ℕ) : (Fin n → UInt8) ≃ Fin (256 ^ n) :=
  (Equiv.piCongrRight fun _ => byteEquiv).trans finFunctionFinEquiv

/-- The bijection `leEquiv` computes `leNat`: its value is the little-endian integer of the bytes.
This ties the bijection to the integer the decoders read, for `leNat_lt`, `map_leFin` and
`pairEquiv_val`. -/
theorem leEquiv_val {n : ℕ} (f : Fin n → UInt8) : (leEquiv n f : ℕ) = leNat f := by
  simp only [leEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply]
  rfl

/-- The little-endian integer of `n` bytes is below `256 ^ n`, which lets `leFin` land in
`Fin (256 ^ n)`. -/
theorem leNat_lt {n : ℕ} (f : Fin n → UInt8) : leNat f < 256 ^ n :=
  leEquiv_val f ▸ (leEquiv n f).isLt

/-- The bytes of a block. -/
def blockEquiv : Block ≃ (Fin 32 → UInt8) where
  toFun b i := b[(i : ℕ)]
  invFun f := Vector.ofFn f
  left_inv b := Vector.ext fun i hi => by simp
  right_inv f := funext fun i => by simp

/-- The first `n` bytes of a block. -/
def firstBytes (n : ℕ) (hn : n ≤ 32) (b : Block) : Fin n → UInt8 :=
  fun i => b[(i : ℕ)]'(by omega)

/-- **The first bytes of a uniform block are uniform bytes.** -/
theorem map_firstBytes (n : ℕ) (hn : n ≤ 32) :
    (uniform Block).map (firstBytes n hn) = uniform (Fin n → UInt8) := by
  have h : firstBytes n hn = (fun u : Fin 32 → UInt8 => u ∘ Fin.castLE hn) ∘ blockEquiv := rfl
  rw [h, ← PMF.map_comp, map_uniform_equiv,
    map_uniform_comp_injective _ (Fin.castLE_injective hn)]

/-- The little-endian integer of the first `n` bytes of a block, as a number below `256 ^ n`. -/
def leFin (n : ℕ) (hn : n ≤ 32) (b : Block) : Fin (256 ^ n) :=
  ⟨leNat (firstBytes n hn b), leNat_lt _⟩

/-- **The integer of the first bytes of a uniform block is uniform below `256 ^ n`.** -/
theorem map_leFin (n : ℕ) (hn : n ≤ 32) :
    (uniform Block).map (leFin n hn) = uniform (Fin (256 ^ n)) := by
  have h : leFin n hn = leEquiv n ∘ firstBytes n hn :=
    funext fun b => Fin.ext (leEquiv_val _).symm
  rw [h, ← PMF.map_comp, map_firstBytes, map_uniform_equiv]

/-! ## The field coin -/

/-- **The field element of a sample**: `F128::from_bytes` on the first 16 bytes of the block
(`binary_field.rs:25-27`, `transcript/mod.rs:75-79`). Its bits are the little-endian integer of
these bytes. Bytes `16` to `31` of the block are not read. -/
def f128OfBlock (b : Block) : F128 :=
  ofBitVec (BitVec.ofNat 128 (leNat (firstBytes 16 (by decide) b)))

/-- The numbers below `256 ^ 16` as elements of `F128`: a bijection. -/
def f128Equiv : Fin (256 ^ 16) ≃ F128 :=
  (finCongr (by norm_num : 256 ^ 16 = 2 ^ 128)).trans
    ((⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩ : Fin (2 ^ 128) ≃ BitVec 128).trans
      equivBitVec.symm)

/-- The field coin is `f128Equiv` applied to the integer of the first 16 bytes. The integer is below
`2 ^ 128`, so `BitVec.ofNat 128` loses no bit; this factors `f128OfBlock` through bijections for
`map_f128OfBlock`. -/
theorem f128OfBlock_eq (b : Block) : f128OfBlock b = f128Equiv (leFin 16 (by decide) b) := by
  have hlt : leNat (firstBytes 16 (by decide) b) < 2 ^ 128 := by
    have := leNat_lt (firstBytes 16 (by decide) b)
    norm_num at this ⊢
    exact this
  change ofBitVec _ = ofBitVec _
  refine congrArg ofBitVec (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rfl

/-- **The field coin of a uniform block is a uniform element of `F128`.** This is the statement
that 16 uniform bytes, read as the Rust reads them, are an exactly uniform field element. -/
theorem map_f128OfBlock : (uniform Block).map f128OfBlock = uniform F128 := by
  have h : f128OfBlock = f128Equiv ∘ leFin 16 (by decide) := funext f128OfBlock_eq
  rw [h, ← PMF.map_comp, map_leFin, map_uniform_equiv]

/-! ## The position of a sample -/

/-- **The position of a sample** among `2 ^ h`: the low `h` bits of the low 64 bits of the
integer of its first 16 bytes. This is `field().bits() as usize & (positions - 1)`
(`pcs/beep/mod.rs:690`) with a `usize` of 64 bits. -/
def posOfBlock (h : ℕ) (b : Block) : Fin (2 ^ h) :=
  ⟨leNat (firstBytes 16 (by decide) b) % 2 ^ 64 % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

/-- **The position of a uniform block is a uniform position**, for at most `2 ^ 64`
positions. -/
theorem map_posOfBlock {h : ℕ} (hh : h ≤ 64) :
    (uniform Block).map (posOfBlock h) = uniform (Fin (2 ^ h)) := by
  have hfun : posOfBlock h = reduce (2 ^ 128) (2 ^ h) ∘
      finCongr (by norm_num : 256 ^ 16 = 2 ^ 128) ∘ leFin 16 (by decide) := by
    funext b
    refine Fin.ext ?_
    change leNat _ % 2 ^ 64 % 2 ^ h = leNat _ % 2 ^ h
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hh)
  have hred := reduceLaw_two_pow_eq_uniform (w := h) (n := 128) (by omega)
  rw [reduceLaw] at hred
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, map_leFin, map_uniform_equiv, hred]

/-! ## The Pallas coin -/

section Pallas

variable {Fp : Type} [AddGroupWithOne Fp]

/-- 64 bytes hold the numbers below `2 ^ 512`. -/
theorem bytes64 : 256 ^ 32 * 256 ^ 32 = 2 ^ 512 := by
  rw [← pow_add, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

/-- The little-endian integer of the 64 bytes `b₀ ‖ b₁`, as a number below `2 ^ 512`: a
bijection. -/
def pairEquiv : Block × Block ≃ Fin (2 ^ 512) :=
  (Equiv.prodComm Block Block).trans
    ((Equiv.prodCongr (blockEquiv.trans (leEquiv 32)) (blockEquiv.trans (leEquiv 32))).trans
      (finProdFinEquiv.trans (finCongr bytes64)))

/-- **The Pallas coin of a sample of 64 bytes**, which the model holds as the two blocks `b₀`
and `b₁`: the little-endian integer of the bytes `b₀ ‖ b₁`, as an element of the field. For
the Pallas base field it is `Fp::from_uniform_bytes`, the reduction of the integer modulo `p`
(`proof/reductions/sumcheck.rs:20-24`). -/
def pallasOfBlocks (b₀ b₁ : Block) : Fp :=
  ((leNat (firstBytes 32 le_rfl b₀) + 256 ^ 32 * leNat (firstBytes 32 le_rfl b₁) : ℕ) : Fp)

/-- The bijection `pairEquiv` takes `(b₀, b₁)` to the integer that `pallasOfBlocks` casts into the
field. `map_pallasOfBlocks` uses it to read the Pallas coin as the cast of a uniform number below
`2 ^ 512`. -/
theorem pairEquiv_val (b₀ b₁ : Block) :
    (pairEquiv (b₀, b₁) : ℕ) =
      leNat (firstBytes 32 le_rfl b₀) + 256 ^ 32 * leNat (firstBytes 32 le_rfl b₁) := by
  change ((leEquiv 32 (blockEquiv b₀) : ℕ)) + 256 ^ 32 * (leEquiv 32 (blockEquiv b₁) : ℕ) = _
  rw [leEquiv_val, leEquiv_val]
  rfl

/-- **The Pallas coin of two uniform blocks has the law of a reduced uniform integer below
`2 ^ 512`.** It is not the uniform law of the field. -/
theorem map_pallasOfBlocks [Fintype Fp] :
    (uniform (Block × Block)).map (fun bb => pallasOfBlocks (Fp := Fp) bb.1 bb.2) =
      castLaw (2 ^ 512) Fp := by
  have hfun : (fun bb : Block × Block => pallasOfBlocks (Fp := Fp) bb.1 bb.2) =
      (fun x : Fin (2 ^ 512) => (x.val : Fp)) ∘ pairEquiv :=
    funext fun bb => by
      change ((_ : ℕ) : Fp) = ((pairEquiv (bb.1, bb.2) : ℕ) : Fp)
      rw [pairEquiv_val]
  rw [hfun, ← PMF.map_comp, map_uniform_equiv]
  rfl

end Pallas

end PQZcash.Hinoki.ZK.BlockField
