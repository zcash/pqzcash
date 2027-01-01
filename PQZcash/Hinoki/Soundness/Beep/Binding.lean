module

public import Mathlib.Data.Set.Card.Arithmetic
public import PQZcash.Hinoki.Soundness.Beep

@[expose] public section

/-!
# The binding evaluations pin one message of a list

The proof's header has two evaluations of the committed message, at two points that are sampled
for the root. This file bounds the pairs of points at which the evaluations fail to tell two
messages of a word's list apart. That is the round `binding` of
`PQZcash/Hinoki/Soundness/Beep/Rounds.lean`. It is counting: it takes the zero evader's error
and a list bound, and nothing else of the paper's analysis.

## The count

Two different messages of `2 ^ packedLog` words have the same binding evaluation at no more
than `2 ^ packedLog - 1` points, by the zero evader's error: their difference is a message that
is not zero. So they have the same two evaluations at no more than `(2 ^ packedLog - 1) ^ 2`
pairs of points (`encard_sameSums_le`). The list of a word has at most `L₁` messages, and so
`C(L₁, 2)` pairs of them. `encard_bindingSet_le`: the set of the binding points of a word has
at most `L₁ ^ 2 * (2 ^ packedLog - 1) ^ 2 / 2` pairs of points, which is `Round.setSize` of the
round `binding`. Outside that set the binding evaluations pin one message of the list
(`subsingleton_candidates`).

## What is proved, and what is not

Proved: the bound, for a key's policy, from the list bound of
`PQZcash/Hinoki/Soundness/Johnson.lean` and the zero evader's error.
`RoundByRound.encard_bindingSet_le` is the bound under the hypothesis.

Not proved in this file: the zero evader's error, which is the field `evader` of the hypothesis.
`PQZcash/Hinoki/Soundness/Beep/Analysis/Evader.lean` proves it. Nothing here
is about chance. That the two points are sampled after the word is fixed, and how likely a pair
in the set is, belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

/-! ## Sums with a message are linear in the message -/

/-- The sum of weights with the difference of two messages of one length is the difference of
the sums. -/
theorem dot_zipWith_sub (weights : List F128) {message other : List F128}
    (h : message.length = other.length) :
    dot (· * ·) weights (List.zipWith (· - ·) message other)
      = dot (· * ·) weights message - dot (· * ·) weights other := by
  induction weights generalizing message other with
  | nil => simp [dot_nil_left]
  | cons weight weights ih =>
    cases message with
    | nil =>
      cases other with
      | nil => simp [dot_nil_right]
      | cons entry other => simp at h
    | cons word message =>
      cases other with
      | nil => simp at h
      | cons entry other =>
        rw [List.zipWith_cons_cons, dot_cons, dot_cons, dot_cons, ih (by simpa using h)]
        ring

/-- Two different lists of one length differ at an entry. -/
theorem exists_ne_zero_of_ne : ∀ {message other : List F128},
    message.length = other.length → message ≠ other →
      ∃ x ∈ List.zipWith (· - ·) message other, x ≠ 0
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: message, b :: other, h, hne => by
    by_cases hab : a = b
    · have htail : message ≠ other := fun heq => hne (by rw [hab, heq])
      obtain ⟨x, hx, hzero⟩ := exists_ne_zero_of_ne (by simpa using h) htail
      exact ⟨x, by rw [List.zipWith_cons_cons]; exact List.mem_cons_of_mem _ hx, hzero⟩
    · exact ⟨a - b, by rw [List.zipWith_cons_cons]; exact List.mem_cons_self,
        sub_ne_zero.mpr hab⟩

/-! ## The binding points -/

/-- **Two different messages have the same two evaluations at few pairs of points.** With the
weights of a zero evader on messages of `2 ^ log` words, two different messages have the same
sums at both points of a pair for at most `(2 ^ log - 1) ^ 2` pairs. -/
theorem encard_sameSums_le {weights : F128 → List F128} {log : ℕ}
    (hevader : ZeroEvader weights log) {message other : List F128}
    (hmessage : message.length = 2 ^ log) (hother : other.length = 2 ^ log)
    (hne : message ≠ other) :
    {points : List F128 | points.length = 2
        ∧ points.map (fun z => dot (· * ·) (weights z) message)
          = points.map (fun z => dot (· * ·) (weights z) other)}.encard
      ≤ ((2 ^ log - 1) ^ 2 : ℕ) := by
  have hlength : message.length = other.length := hmessage.trans hother.symm
  have hzero := hevader (List.zipWith (· - ·) message other)
    (by rw [List.length_zipWith, hmessage, hother, Nat.min_self])
    (exists_ne_zero_of_ne hlength hne)
  set zeros : Set F128 :=
    {z | dot (· * ·) (weights z) (List.zipWith (· - ·) message other) = 0} with hzeros
  have hsub : {points : List F128 | points.length = 2
      ∧ points.map (fun z => dot (· * ·) (weights z) message)
        = points.map (fun z => dot (· * ·) (weights z) other)}
        ⊆ (fun pair : F128 × F128 => [pair.1, pair.2]) '' (zeros ×ˢ zeros) := by
    rintro points ⟨hpoints, hsame⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hpoints
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsame
    refine ⟨(a, b), ⟨?_, ?_⟩, rfl⟩
    · show dot (· * ·) (weights a) (List.zipWith (· - ·) message other) = 0
      rw [dot_zipWith_sub _ hlength, hsame.1, sub_self]
    · show dot (· * ·) (weights b) (List.zipWith (· - ·) message other) = 0
      rw [dot_zipWith_sub _ hlength, hsame.2, sub_self]
  calc _ ≤ ((fun pair : F128 × F128 => [pair.1, pair.2]) '' (zeros ×ˢ zeros)).encard :=
        Set.encard_le_encard hsub
    _ ≤ (zeros ×ˢ zeros).encard := Set.encard_image_le _ _
    _ = zeros.encard * zeros.encard := Set.encard_prod
    _ ≤ ((2 ^ log - 1 : ℕ) : ℕ∞) * ((2 ^ log - 1 : ℕ) : ℕ∞) := mul_le_mul' hzero hzero
    _ = ((2 ^ log - 1) ^ 2 : ℕ) := by rw [sq, Nat.cast_mul]

/-- **The set of the binding points is small.** For a key's policy and the zero evader's error
of the binding evaluation: two different messages of a word's list have the same binding
evaluations at no more than `L₁ ^ 2 * (2 ^ packedLog - 1) ^ 2 / 2` pairs of points, with `L₁`
the list bound of the first level. That is `Round.setSize` of the round `binding`, the paper's
`κ'₁`, of the `(2 ^ 128) ^ 2` pairs of points. -/
theorem encard_bindingSet_le_of_list {p : Policy}
    (hevader : ZeroEvader
      (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        p.first.lanesLog) p.packedLog)
    (word : Fin (Johnson.firstCode p).positions → List F128)
    (hlist : (listOf p word).encard ≤ Tier.first.list p) :
    (bindingSet p word).encard ≤ (Round.setSize p .binding : ℕ) := by
  classical
  have hfinite : (listOf p word).Finite := Set.finite_of_encard_le_coe hlist
  have hcard : hfinite.toFinset.card
      ≤ (Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).list := by
    rw [hfinite.encard_eq_coe_toFinset_card] at hlist
    exact_mod_cast hlist
  set pairs := hfinite.toFinset.powersetCard 2 with hpairs
  set same : Finset (List F128) → Set (List F128) := fun pair =>
    {points | points.length = 2 ∧ ∃ message ∈ pair, ∃ other ∈ pair,
      message ≠ other ∧ evaluationsAt p points message = evaluationsAt p points other}
    with hsame
  have hsub : bindingSet p word ⊆ ⋃ pair ∈ pairs, same pair := by
    rintro points ⟨hpoints, message, hmessage, other, hother, hne, heq⟩
    refine Set.mem_iUnion₂.mpr ⟨{message, other}, ?_, hpoints, message, by simp, other, by simp,
      hne, heq⟩
    rw [hpairs, Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair hne⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hfinite.mem_toFinset.mpr hmessage
    · rw [Finset.mem_singleton.mp hx]
      exact hfinite.mem_toFinset.mpr hother
  have hpair : ∀ pair ∈ pairs, (same pair).encard ≤ ((2 ^ p.packedLog - 1) ^ 2 : ℕ) := by
    intro pair hmem
    obtain ⟨hlisted, htwo⟩ := Finset.mem_powersetCard.mp hmem
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp htwo
    have hx : x ∈ listOf p word := hfinite.mem_toFinset.mp (hlisted (by simp))
    have hy : y ∈ listOf p word := hfinite.mem_toFinset.mp (hlisted (by simp))
    refine (Set.encard_le_encard ?_).trans (encard_sameSums_le hevader hx.1 hy.1 hxy)
    rintro points ⟨hpoints, message, hmessage, other, hother, hne, heq⟩
    rcases Finset.mem_insert.mp hmessage with rfl | hmessage
    · rcases Finset.mem_insert.mp hother with rfl | hother
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hother] at heq
        exact ⟨hpoints, heq⟩
    · rw [Finset.mem_singleton.mp hmessage] at heq hne
      rcases Finset.mem_insert.mp hother with rfl | hother
      · exact ⟨hpoints, heq.symm⟩
      · exact absurd (Finset.mem_singleton.mp hother).symm hne
  have hchoose : pairs.card
      ≤ ((Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).list).choose 2 := by
    rw [hpairs, Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 hcard
  have hhalf : ∀ L : ℕ, L.choose 2 * 2 ≤ L ^ 2 := fun L => by
    rw [Nat.choose_two_right]
    calc L * (L - 1) / 2 * 2 ≤ L * (L - 1) := Nat.div_mul_le_self _ _
      _ ≤ L * L := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = L ^ 2 := (sq L).symm
  have hcount : pairs.card * (2 ^ p.packedLog - 1) ^ 2 ≤ Round.setSize p .binding := by
    show _ ≤ (Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).list ^ 2
      * (2 ^ p.packedLog - 1) ^ 2 / 2
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc pairs.card * (2 ^ p.packedLog - 1) ^ 2 * 2
        ≤ ((Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).list).choose 2
          * (2 ^ p.packedLog - 1) ^ 2 * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = ((Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).list).choose 2 * 2
          * (2 ^ p.packedLog - 1) ^ 2 := by ring
      _ ≤ (Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).list ^ 2
          * (2 ^ p.packedLog - 1) ^ 2 := Nat.mul_le_mul_right _ (hhalf _)
  calc (bindingSet p word).encard ≤ (⋃ pair ∈ pairs, same pair).encard :=
        Set.encard_le_encard hsub
    _ ≤ ∑ pair ∈ pairs, (same pair).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ pairs.card • (((2 ^ p.packedLog - 1) ^ 2 : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ hpair
    _ = ((pairs.card * (2 ^ p.packedLog - 1) ^ 2 : ℕ) : ℕ∞) := by
        rw [nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (Round.setSize p .binding : ℕ) := Nat.cast_le.mpr hcount

/-- Specialization to the original frame. -/
theorem encard_bindingSet_le {logWords dataWords : ℕ} {frame : Vector UInt8 6} {p : Policy}
    (h : Policy.ofFrame? logWords dataWords frame = some p)
    (hevader : ZeroEvader
      (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        p.first.lanesLog) p.packedLog)
    (word : Fin (Johnson.firstCode p).positions → List F128) :
    (bindingSet p word).encard ≤ (Round.setSize p .binding : ℕ) :=
  encard_bindingSet_le_of_list hevader word (Johnson.encard_messages_first_le h word)

/-- **The set of the binding points is small, under the hypothesis**, for a key's policy. -/
theorem RoundByRound.encard_bindingSet_le {logWords dataWords : ℕ} {frame : Vector UInt8 6}
    {p : Policy} (hyp : RoundByRound p)
    (h : Policy.ofFrame? logWords dataWords frame = some p)
    (word : Fin (Johnson.firstCode p).positions → List F128) :
    (bindingSet p word).encard ≤ (Round.setSize p .binding : ℕ) :=
  Beep.encard_bindingSet_le h hyp.evader word

end PQZcash.Hinoki.Beep
