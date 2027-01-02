module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.LawfulXor.Basic
public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.ZK.Stage

@[expose] public section

/-!
# Bounded integers masked by XOR with committed bit pads

Hinoki sends several bounded integers across fields: the 25 bridge column sums, the integer column
folds and the six quotients of the bridge congruences. The prover sends each clear value `s` as
`m = s XOR p` for a pad `p` of `b` bits drawn with the witness. This file proves the step once: the
masked word is uniform for every private state, and the clear value is an affine function of the
pad bits with public coefficients.

## Words

A word of width `b` is a `BitVec b`. It is finite, so `uniform (BitVec b)` exists. Its `toNat` is
the integer on the wire and `getLsbD` reads its bits, so the Rust expression `clear ^ pad` is
`BitVec.ofNat b clear ^^^ pad` read back by `toNat`. A family of words, each at
its own width `w i`, is `Words w`.

## The cross-field identity

For bits embedded as `0` or `1` in any commutative ring, `s_j = m_j + (1 - 2 m_j) p_j`
(`bit_xor`). Summing with weights `2^j` gives the clear value as the public value of `m` plus a sum
of the pad bits with the public coefficients `coeff R m j = 2^j (1 - 2 m_j)` (`cast_toNat_xor`).
This holds in the Pallas field and in `F_{q^2}` at once, with the same pad bits. So both fields can
check the same integer without a new random draw.

## The stage

`stage` computes the clear values from an arbitrary private state, draws all pads, sends the
masked words and runs an arbitrary public challenge kernel, which may abort. `simLaw` draws the
masked words uniformly instead. Results:

* `stage_eq_recover`: the real stage is the simulated one with the pads recovered as `s XOR m`;
* `stage_view_eq`: the view has the law `simLaw`, for every private state;

## Pads

The pads are assumed uniform on `Words w`: independent words, each uniform at its own width. In
Hinoki they are bit ranges of a uniform tail. The layout must show that the ranges are disjoint, so
that the tail restricted to them is uniform on `Words w`.

## Bounds

The width bound `s < 2^b` is a hypothesis (`Fits`), and the file does not prove Hinoki's bounds. The
simulation holds without it, since XOR by any word is a permutation. The bound is what makes the
model faithful: the Rust message `s ^ p` is below `2^b` exactly when `s` is.
-/

namespace PQZcash.Hinoki.ZK.Xor

open PQZcash.Oracle

variable {b : ℕ} {γ σ : Type*}

/-! ## XOR with one word -/

/-- XOR with a fixed word `s` cancels itself: `s ^^^ (s ^^^ p) = p`. -/
theorem xor_xor_cancel (s p : BitVec b) : s ^^^ (s ^^^ p) = p := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- XOR with a fixed word, as a permutation of the words of width `b`. It is its own inverse. -/
def xorEquiv (s : BitVec b) : BitVec b ≃ BitVec b where
  toFun p := s ^^^ p
  invFun p := s ^^^ p
  left_inv p := xor_xor_cancel s p
  right_inv p := xor_xor_cancel s p

/-! ## The cross-field identity -/

section Ring

variable (R : Type*) [CommRing R]

/-- Bit `j` of the word `x`, embedded as `0` or `1` in the ring `R`. -/
def bit (x : BitVec b) (j : Fin b) : R := ((x.getLsbD j).toNat : R)

/-- The public coefficient of pad bit `j` for the masked word `m`: `2^j` if bit `j` of `m` is
`0`, and `-2^j` if it is `1`. These are the signed terms of `pallas_bridge` and `Fp64Equation` in
`pcs/bitz/mod.rs`. -/
def coeff (m : BitVec b) (j : Fin b) : R := 2 ^ (j : ℕ) * (1 - 2 * bit R m j)

/-- An integer below `2^b` is the sum of its bits with weights `2^j`. -/
theorem nat_eq_sum_testBit : ∀ (b n : ℕ), n < 2 ^ b →
    n = ∑ j : Fin b, 2 ^ (j : ℕ) * (n.testBit j).toNat
  | 0, n, h => by simpa using h
  | b + 1, n, h => by
    -- Split off bit `0`. The remaining bits are those of `n / 2`.
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Nat.testBit_succ, pow_succ]
    have ih := nat_eq_sum_testBit b (n / 2) (by rw [pow_succ] at h; omega)
    rw [Nat.testBit_zero]
    have hsum : ∑ j : Fin b, 2 ^ (j : ℕ) * 2 * ((n / 2).testBit j).toNat =
        2 * ∑ j : Fin b, 2 ^ (j : ℕ) * ((n / 2).testBit j).toNat := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, ← ih]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

/-- **The value of a word in a ring.** The integer value of `x`, cast to `R`, is the sum of its
bits with weights `2^j`. -/
theorem cast_toNat_eq_sum (x : BitVec b) :
    (x.toNat : R) = ∑ j : Fin b, 2 ^ (j : ℕ) * bit R x j := by
  conv_lhs => rw [nat_eq_sum_testBit b x.toNat x.isLt]
  push_cast
  rfl

/-- **The bit identity.** For bits `m` and `p` embedded as `0` or `1`, the bit `m XOR p` is
`m + (1 - 2 m) p`. For `m = 1` it reads `1 - p`. -/
theorem bit_xor (m p : Bool) :
    ((m ^^ p).toNat : R) = (m.toNat : R) + (1 - 2 * (m.toNat : R)) * (p.toNat : R) := by
  cases m <;> cases p <;> norm_num

/-- **The cross-field identity, bit by bit.** With clear word `m ^^^ p`, the weighted sum of its
bits is the weighted sum of the bits of `m` plus the pad bits with the public coefficients
`coeff R m j`. -/
theorem sum_bit_xor (m p : BitVec b) :
    ∑ j : Fin b, 2 ^ (j : ℕ) * bit R (m ^^^ p) j =
      ∑ j : Fin b, 2 ^ (j : ℕ) * bit R m j + ∑ j : Fin b, coeff R m j * bit R p j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bit, coeff, BitVec.getLsbD_xor, bit_xor]
  ring

/-- **The cross-field identity on integers.** The value of the clear word `m ^^^ p` in `R` is the
public value of `m` plus the pad bits with the public coefficients `coeff R m j`. It is affine in
the pad bits, so the Pallas field and `F_{q^2}` can both check it with the same pad bits. -/
theorem cast_toNat_xor (m p : BitVec b) :
    ((m ^^^ p).toNat : R) = (m.toNat : R) + ∑ j : Fin b, coeff R m j * bit R p j := by
  rw [cast_toNat_eq_sum, cast_toNat_eq_sum, sum_bit_xor]

/-- **A clear integer from its masked word.** Let the clear value `s` fit in `b` bits and let
`m = s XOR p` be its masked word. Then `s = m + ∑ j, coeff R m j * p_j` in every commutative ring
`R`. -/
theorem cast_clear_eq {s : ℕ} (hs : s < 2 ^ b) (p : BitVec b) :
    (s : R) = ((BitVec.ofNat b s ^^^ p).toNat : R) +
      ∑ j : Fin b, coeff R (BitVec.ofNat b s ^^^ p) j * bit R p j := by
  rw [← cast_toNat_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs]

end Ring

/-! ## Families of words at their own widths -/

section Words

variable {ι : Type*} (w : ι → ℕ)

/-- A family of words, word `i` of width `w i`. Each masked integer has its own width: a 24-bit
quotient stored in a 64-bit slot is a word of width `24`. -/
abbrev Words := (i : ι) → BitVec (w i)

/-- The clear values `v` fit their widths. -/
def Fits (v : ι → ℕ) : Prop := ∀ i, v i < 2 ^ w i

variable {w}

/-- The clear values `v` as words, each at its own width. -/
def encode (w : ι → ℕ) (v : ι → ℕ) : Words w := fun i => BitVec.ofNat (w i) (v i)

/-- The masked words: each clear word XOR its own pad. -/
def maskAll (s pad : Words w) : Words w := fun i => s i ^^^ pad i

/-- XOR with a fixed family, as a permutation of families. -/
def xorAll (s : Words w) : Words w ≃ Words w := Equiv.piCongrRight fun i => xorEquiv (s i)

end Words

/-! ## The stage -/

section Stage

variable {ι : Type*} {w : ι → ℕ}
variable {P S E V C P' S' : Type*}

/-- What is public about an aborted stage: the public state before it, the masked words and the
verifier's reason. -/
abbrev Abort (P : Type*) (w : ι → ℕ) (E : Type*) := P × Words w × E

/-- The public state after the stage. On the verifier's answer `r` the next public state is
`extend p m r`, which should record the masked words `m`. An abort records them too. -/
def advance (extend : P → Words w → V → P') (p : P) (m : Words w) :
    Result E V → Result (Abort P w E) P'
  | .done r => .done (extend p m r)
  | .abort e => .abort (p, m, e)

/-- The end of the real stage: `advance` on the public side, and the private state updated by
`next` from the old state, the pads and the answer. -/
def finish (extend : P → Words w → V → P') (next : S → Words w → V → S') (p : P) (s : S)
    (m pad : Words w) : Result E V → Result (Abort P w E) (P' × S')
  | .done r => .done (extend p m r, next s pad r)
  | .abort e => .abort (p, m, e)

/-- The public part of `finish` is `advance`. -/
theorem map_fst_finish (extend : P → Words w → V → P') (next : S → Words w → V → S') (p : P)
    (s : S) (m pad : Words w) (res : Result E V) :
    (finish extend next p s m pad res).map Prod.fst = advance extend p m res := by
  cases res <;> rfl

/-! ### The outgoing invariant -/

/-- The kernel of a verifier that draws a tape with law `vcoins` and computes its answer or abort
from the public state, the masked words and the tape. -/
noncomputable def publicCoin (vcoins : PMF C) (challenge : P → Words w → C → Result E V) :
    P → Words w → PMF (Result E V) :=
  fun p m => vcoins.map (challenge p m)

variable (w) in
/-- The simulated stage on explicit coins: the masked words and the verifier's tape. It applies
the verifier's rule and `advance`, and reads the public state only. -/
def simStage (challenge : P → Words w → C → Result E V) (extend : P → Words w → V → P') :
    SimStage P (Words w × C) (Abort P w E) P' :=
  fun p coins => advance extend p coins.1 (challenge p coins.1 coins.2)

/-! ### The real and the simulated stage -/

variable [Fintype ι] [DecidableEq ι]

variable (w) in
/-- The real stage. It computes the clear values `clear s` from the private state, draws all
pads uniformly, sends the masked words and runs the verifier kernel `chal` on the public state and
those words. The kernel may abort, for example on a range rejection. -/
noncomputable def stage (clear : S → ι → ℕ) (chal : P → Words w → PMF (Result E V))
    (extend : P → Words w → V → P') (next : S → Words w → V → S') :
    Stage P S (Abort P w E) P' S' :=
  fun p s => (uniform (Words w)).bind fun pad =>
    (chal p (maskAll (encode w (clear s)) pad)).map
      (finish extend next p s (maskAll (encode w (clear s)) pad) pad)

variable (w) in
/-- The simulated stage. It draws the masked words uniformly, each at its own width, and runs the
verifier kernel. It reads the public state only. -/
noncomputable def simLaw (chal : P → Words w → PMF (Result E V)) (extend : P → Words w → V → P') :
    SimLaw P (Abort P w E) P' :=
  fun p => (uniform (Words w)).bind fun m => (chal p m).map (advance extend p m)

/-- **The real stage with the pads recovered.** The real stage draws the masked words `m`
uniformly, runs the kernel, and takes the pads to be `clear XOR m`. The proof is the change of
variables by the permutation `xorAll`. -/
theorem stage_eq_recover (clear : S → ι → ℕ) (chal : P → Words w → PMF (Result E V))
    (extend : P → Words w → V → P') (next : S → Words w → V → S') (p : P) (s : S) :
    stage w clear chal extend next p s =
      (uniform (Words w)).bind fun m =>
        (chal p m).map (finish extend next p s m (maskAll (encode w (clear s)) m)) :=
  bind_uniform_equiv_hidden (xorAll (encode w (clear s)))
    fun m pad => (chal p m).map (finish extend next p s m pad)

/-- **The view of the real stage is simulated.** For every private state, the view has the law
`simLaw` of the public state. No bound on the clear values is needed here. -/
theorem stage_view_eq (clear : S → ι → ℕ) (chal : P → Words w → PMF (Result E V))
    (extend : P → Words w → V → P') (next : S → Words w → V → S') (p : P) (s : S) :
    (stage w clear chal extend next).view p s = simLaw w chal extend p := by
  rw [Stage.view, stage_eq_recover, PMF.map_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext (map_fst_finish extend next p s m _))

/-- Every completed outcome of the real stage comes from some pads and an answer `r`: the next
public state is `extend p (clear XOR pad) r` and the next private state is `next s pad r`. -/
theorem exists_of_done_mem_support_stage {clear : S → ι → ℕ}
    {chal : P → Words w → PMF (Result E V)} {extend : P → Words w → V → P'}
    {next : S → Words w → V → S'} {p : P} {s : S} {p' : P'} {s' : S'}
    (h : .done (p', s') ∈ (stage w clear chal extend next p s).support) :
    ∃ (pad : Words w) (r : V),
      p' = extend p (maskAll (encode w (clear s)) pad) r ∧ s' = next s pad r := by
  rw [stage, PMF.mem_support_bind_iff] at h
  obtain ⟨pad, -, h⟩ := h
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨res, -, h⟩ := h
  cases res with
  | abort e => cases h
  | done r =>
    simp only [finish, Result.done.injEq, Prod.mk.injEq] at h
    exact ⟨pad, r, h.1.symm, h.2.symm⟩

/-- **The XOR stage is a simulated stage, for any invariants.** The view has the law `simLaw`,
and the invariants are arbitrary provided one real step takes `Inv` to `Inv'` (`hstep`). -/
theorem stage_hvzk (clear : S → ι → ℕ) (chal : P → Words w → PMF (Result E V))
    (extend : P → Words w → V → P') (next : S → Words w → V → S') {Inv : P → S → Prop}
    {Inv' : P' → S' → Prop}
    (hstep : ∀ p s, Inv p s → ∀ (pad : Words w) (r : V),
      Inv' (extend p (maskAll (encode w (clear s)) pad) r) (next s pad r)) :
    StageHVZK Inv (stage w clear chal extend next) (simLaw w chal extend) Inv' where
  view_eq p s _ := stage_view_eq clear chal extend next p s
  inv p s hp p' s' hmem := by
    obtain ⟨pad, r, rfl, rfl⟩ := exists_of_done_mem_support_stage hmem
    exact hstep p s hp pad r

/-- For a verifier with a tape, `simLaw` is the law of `simStage` on uniform words and an
independent tape. -/
theorem simStage_law (vcoins : PMF C) (challenge : P → Words w → C → Result E V)
    (extend : P → Words w → V → P') :
    (simStage w challenge extend).law (prodLaw (uniform (Words w)) vcoins) =
      simLaw w (publicCoin vcoins challenge) extend := by
  funext p
  simp only [SimStage.law, simLaw, publicCoin, prodLaw_map, PMF.map_comp]
  rfl

end Stage

end PQZcash.Hinoki.ZK.Xor
