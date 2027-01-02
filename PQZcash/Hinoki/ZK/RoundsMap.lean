module

public import PQZcash.Hinoki.ZK.PrefixRoundsS

@[expose] public section

/-!
# A public map on the messages of a prefix in rounds

A prefix in rounds (`Interactive.PrefixRounds`) gives the message of the prover before each
challenge, and the same messages as public values of the final state of a completed prefix
(`msg_shown`). This file lets a message be sent in another form: the message of round `i`
becomes `g i v m`, for the message `m` and the verifier's coins `v` of the prefix.

The map is public. It is applied to the messages of the prover and to the messages shown by
the final public state alike, so a statement about the two that holds for the prefix holds
for the mapped prefix, with no condition on `g` other than `hg` below: nothing is asked of
its values, and it need not be injective.

## What is here

* `Interactive.PrefixRounds.mapMsg`: the prefix in rounds with the messages mapped. Its
  hypothesis `hg` says that `g i` reads of the coins only what the first `i` challenges
  decide, which the prover needs: it sends message `i` before challenge `i`.
* `Schedule.tapeAt`: the coins of the first step with a given label on a verifier's tape, and
  `Schedule.roundsTo`: the number of challenges up to the last of that step.
  `Schedule.tapeAt_decTape_congr`: these coins read those challenges only. This is how a map
  that reads the coins of one step meets `hg`.
* `Schedule.tapeAt_recTape`: on the tape read from a log (`recTape`), the coins are those of
  the record of the step.
* `Schedule.evChunk_roundsTo`: in a log, the chunk before the challenge that follows the last
  challenge of a step of coins starts with the values that the next step sends before its own
  coins. So a map that changes the first values of that chunk changes the message of the
  next step.

## What is not here

Any use of the map. `RecoveryRom.lean` applies it to the two evaluations at the point of the
product trees.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

namespace Interactive

section MapMsg

variable {B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data : Type*} [CommRing B] [AddCommGroup Data]
  [Module B Data]
  {Γ : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data} {τ : Tapes HC TP TV CS}
  {nh np : ℕ} {C Mp Mp' : Type*} [Fintype C] [Inhabited C] {εh εv : ℝ≥0∞}

/-- **A prefix in rounds with its messages mapped by a public function.** The message of round
`i` is `g i v m`, for the message `m` of `Pr` and the verifier's coins `v` of the prefix: the
coins decoded from the challenges so far for the prover, and the coins read from the final
public state for the messages that it shows. `hg` asks that `g i` reads of the coins only what
the first `i` challenges decide. The coins and their decoding are those of `Pr`. -/
def PrefixRounds.mapMsg (Pr : PrefixRounds Γ τ nh np C Mp εh εv) (g : ℕ → TV → Mp → Mp')
    (hg : ∀ (cs : Fin np → C) (i : ℕ), i ≤ np → ∀ m,
      g i (Pr.decV fun j => ((List.ofFn cs).take i).getD j default) m = g i (Pr.decV cs) m) :
    PrefixRounds Γ τ nh np C Mp' εh εv where
  decH := Pr.decH
  decH_close := Pr.decH_close
  recH := Pr.recH
  recH_header := Pr.recH_header
  decV := Pr.decV
  decV_close := Pr.decV_close
  recV := Pr.recV
  recV_real := Pr.recV_real
  msg x w hd h s cs := g cs.length (Pr.decV fun j => cs.getD j default) (Pr.msg x w hd h s cs)
  shown x hd h pub i := g i (Pr.recV x hd h pub) (Pr.shown x hd h pub i)
  msg_shown x w hd h s cs pub hreal i hi := by
    have hlen : ((List.ofFn cs).take i).length = i := by
      rw [List.length_take, List.length_ofFn]
      exact min_eq_left hi
    rw [Pr.msg_shown x w hd h s cs pub hreal i hi, Pr.recV_real x w hd h s _ pub hreal, hlen]
    exact hg cs i hi _

end MapMsg

end Interactive

namespace Schedule

section TapeAt

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {L : Type} [DecidableEq L] {kind : L → Kind Φ Γ}
  {C : Type} [Inhabited C] (cnt : Γ → ℕ) (d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c)

/-- The coins of the first step with the label `l₀` on a verifier's tape, or `dflt` if the
schedule has no such step. -/
def tapeAt (l₀ : L) (dflt : (kind l₀).VCoin 𝔖) :
    (sch : List L) → VerifierTape 𝔖 kind sch → (kind l₀).VCoin 𝔖
  | [], _ => dflt
  | l :: r, v => if h : l = l₀ then h ▸ v.1 else tapeAt l₀ dflt r v.2

variable (kind) in
/-- The rounds of a schedule up to the first step with the label `l₀`, that step included: the
number of challenges up to the last challenge of that step. -/
def roundsTo (l₀ : L) : List L → ℕ
  | [] => 0
  | l :: r => (kind l).rounds cnt + if l = l₀ then 0 else roundsTo l₀ r

variable {cnt d} in
/-- **The coins of the first step with the label `l₀` read the challenges up to its last.** -/
theorem tapeAt_decTape_congr (l₀ : L) (dflt : (kind l₀).VCoin 𝔖) :
    ∀ (sch : List L) {cs cs' : List C},
      (∀ j < roundsTo kind cnt l₀ sch, cs.getD j default = cs'.getD j default) →
        tapeAt l₀ dflt sch (decTape cnt d sch cs) = tapeAt l₀ dflt sch (decTape cnt d sch cs')
  | [], _, _, _ => rfl
  | l :: r, cs, cs', h => by
    by_cases hl : l = l₀
    · subst hl
      simp only [tapeAt, decTape, ↓reduceDIte]
      exact decCoin_congr (kind l) fun j hj => h j (by
        simp only [roundsTo, ↓reduceIte, Nat.add_zero]
        exact hj)
    · simp only [tapeAt, decTape, hl, ↓reduceDIte]
      refine tapeAt_decTape_congr l₀ dflt r fun j hj => ?_
      rw [getD_drop, getD_drop]
      exact h _ (by
        simp only [roundsTo, hl, ↓reduceIte]
        omega)

variable (dflt : (l : L) → (kind l).VCoin 𝔖)

/-- **On the tape read from a log, the coins of a step are those of its record**: for a log
whose first record with the label `l₀` is `r₀`, and the schedule of its labels. -/
theorem tapeAt_recTape {l₀ : L} (r₀ : (kind l₀).Record 𝔖) (rest : List (Ev 𝔖 kind)) :
    ∀ (pre : List (Ev 𝔖 kind)), (∀ e ∈ pre, e.1 ≠ l₀) → ∀ {sch : List L},
      (pre ++ ⟨l₀, r₀⟩ :: rest).map Sigma.fst = sch →
        tapeAt l₀ (dflt l₀) sch (recTape dflt sch (pre ++ ⟨l₀, r₀⟩ :: rest)) =
          (kind l₀).recCoin r₀
  | [], _, _, hs => by
    subst hs
    change tapeAt l₀ (dflt l₀) (l₀ :: rest.map Sigma.fst)
      (recTape dflt (l₀ :: rest.map Sigma.fst) (⟨l₀, r₀⟩ :: rest)) = _
    simp only [tapeAt, recTape, ↓reduceDIte]
  | e :: pre, hpre, _, hs => by
    subst hs
    have he : e.1 ≠ l₀ := hpre e List.mem_cons_self
    change tapeAt l₀ (dflt l₀) (e.1 :: (pre ++ ⟨l₀, r₀⟩ :: rest).map Sigma.fst)
      (recTape dflt (e.1 :: (pre ++ ⟨l₀, r₀⟩ :: rest).map Sigma.fst)
        (e :: (pre ++ ⟨l₀, r₀⟩ :: rest))) = _
    simp only [tapeAt, recTape, he, ↓reduceDIte]
    exact tapeAt_recTape r₀ rest pre (fun e' he' => hpre e' (List.mem_cons_of_mem _ he')) rfl

variable {cnt}

/-- A record shows no value before a round after the last round of its step. -/
theorem recPart_eq_nil (k : Kind Φ Γ) (e : k.Record 𝔖) {i : ℕ} (h : k.rounds cnt < i) :
    k.recPart cnt e i = [] := by
  have h0 : i ≠ 0 := by omega
  have hm : i ≠ k.midAt cnt := by
    cases k <;> simp only [Kind.midAt, Kind.rounds] at h ⊢ <;> omega
  simp only [Kind.recPart, h0, hm, (show i ≠ k.rounds cnt by omega), ↓reduceIte, List.append_nil]

/-- The record of a step of coins shows no value. -/
theorem recPart_coins {k : Kind Φ Γ} {c : Γ} (hk : k = .coins c) (e : k.Record 𝔖) (i : ℕ) :
    k.recPart cnt e i = [] := by
  subst hk
  simp only [Kind.recPart, Kind.recPre, Kind.recMid, Kind.recPost, ite_self, List.append_nil]

/-- A schedule with a step of the label `l₀` has at least the rounds of that step up to it. -/
theorem le_roundsTo (l₀ : L) (r : List L) :
    ∀ pre : List L, (kind l₀).rounds cnt ≤ roundsTo kind cnt l₀ (pre ++ l₀ :: r)
  | [] => by simp only [List.nil_append, roundsTo, ↓reduceIte, Nat.add_zero, le_refl]
  | l :: pre => by
    simp only [List.cons_append, roundsTo]
    split
    · next hl => rw [hl]; omega
    · exact le_trans (le_roundsTo l₀ r pre) (Nat.le_add_left _ _)

/-- **The chunk after a step of coins starts with the values of the next step.** Let a log
have a first record with the label `l₀`, of a step of coins with at least one challenge,
followed by a record `r₁` with the label `l₁`. Then the chunk before the challenge that
follows the last challenge of `l₀` starts with the values that `l₁` sends before its own
coins (`Kind.recPre`). -/
theorem evChunk_roundsTo {l₀ l₁ : L} {c : Γ} (hk : kind l₀ = .coins c) (hc : 0 < cnt c)
    (r₀ : (kind l₀).Record 𝔖) (r₁ : (kind l₁).Record 𝔖) (rest : List (Ev 𝔖 kind)) :
    ∀ (pre : List (Ev 𝔖 kind)), (∀ e ∈ pre, e.1 ≠ l₀) →
      ∃ tail, (evChunk kind cnt (pre ++ ⟨l₀, r₀⟩ :: ⟨l₁, r₁⟩ :: rest)
          (roundsTo kind cnt l₀
            ((pre ++ ⟨l₀, r₀⟩ :: ⟨l₁, r₁⟩ :: rest).map Sigma.fst))).vals =
        (kind l₁).recPre r₁ ++ tail
  | [], _ => by
    simp only [List.nil_append, List.map_cons, roundsTo, ↓reduceIte, Nat.add_zero]
    obtain ⟨X, hp⟩ : ∃ X, (kind l₁).recPart cnt r₁ 0 = (kind l₁).recPre r₁ ++ X :=
      ⟨_, by simp only [Kind.recPart, ↓reduceIte, List.append_assoc]; rfl⟩
    rw [evChunk, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _)), Nat.sub_self,
      recPart_coins hk, evChunk]
    split
    · exact ⟨X, by simp only [Chunk.cons, List.nil_append, hp]⟩
    · exact ⟨X ++ (evChunk kind cnt rest (0 - (kind l₁).rounds cnt)).vals, by
        simp only [Chunk.cons, List.nil_append, hp, List.append_assoc]⟩
  | e :: pre, hpre => by
    have he : e.1 ≠ l₀ := hpre e List.mem_cons_self
    have hpos : 0 < roundsTo kind cnt l₀
        ((pre ++ ⟨l₀, r₀⟩ :: ⟨l₁, r₁⟩ :: rest).map Sigma.fst) := by
      have h := le_roundsTo (kind := kind) (cnt := cnt) l₀
        ((⟨l₁, r₁⟩ :: rest : List (Ev 𝔖 kind)).map Sigma.fst) (pre.map Sigma.fst)
      have hr : (kind l₀).rounds cnt = cnt c := by rw [hk]; rfl
      have e : (pre ++ ⟨l₀, r₀⟩ :: ⟨l₁, r₁⟩ :: rest).map Sigma.fst =
          pre.map Sigma.fst ++ l₀ :: (⟨l₁, r₁⟩ :: rest : List (Ev 𝔖 kind)).map Sigma.fst := by
        rw [List.map_append, List.map_cons]
      rw [e]
      omega
    obtain ⟨tail, ht⟩ := evChunk_roundsTo hk hc r₀ r₁ rest pre
      fun e' he' => hpre e' (List.mem_cons_of_mem _ he')
    refine ⟨tail, ?_⟩
    simp only [List.cons_append, List.map_cons, roundsTo, he, ↓reduceIte]
    rw [evChunk, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left,
      recPart_eq_nil _ _ (by omega)]
    simpa only [Chunk.cons, List.nil_append] using ht

end TapeAt

end Schedule

end PQZcash.Hinoki.ZK
