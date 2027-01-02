module

public import PQZcash.Hinoki.ZK.Blake2sTreesBridge
public import PQZcash.Hinoki.ZK.FiatShamirOpenRounds
public import PQZcash.Hinoki.ZK.FiatShamirOpenRun

@[expose] public section

/-!
# The bridge from a game in rounds, over BLAKE2s with an early opening

`Blake2sOpen.lean` proves the retry theorem for `blake2sProver₃`, with its interactive hypothesis
stated about `openView`. This file states that hypothesis about the interleaved game of a
prover in rounds, as `Blake2sTreesBridge.lean` does for two trees that are opened at the end.
The error is `blake2sOpenBound`, in closed form.

## Objects

* `G : Rounds.Prover Ω Block M Z` is the game in rounds. `rows₁` and `rows₂` are the columns
  that the prover commits. `ser` encodes a message. `serO` encodes the message that is sent with the
  first opening, the first message of the third stage. It is a separate encoding because the
  format absorbs the opened columns, the siblings and the salts itself (`openingEntries`): with
  `serO` an encoding that leaves the opened columns out, they are absorbed once.
* `blake2sRoundsProver₃` is `blake2sProver₃` for these columns and encoded messages. `opened₁R`
  reads the positions of the first opening from the rounds before it, and `openedR` those of
  the last opening from all rounds and the final response. It is a prover of the format for
  every choice of these: the columns that it opens are columns that it committed, in every run.
* `blake2sStageView` is the view of the format that is read from a view in rounds. It reads the
  columns of both openings with `rowR`, from the rounds and the final response.

## What is not covered

The scope of `Blake2sOpen.lean`: one context, one block of 32 bytes for each round, no proof of
work, independent uniform salts, and a last opening that is not absorbed.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

section Reading

variable {M Z Ω : Type} {h₁ h₂ : ℕ}

/-- The encoded messages of the rounds of the third stage: the first by `serO`, the others by
`ser`. -/
def headMap (serO ser : M → List UInt8) : List (M × Block) → List (List UInt8)
  | [] => []
  | e :: tail => serO e.1 :: tail.map fun e => ser e.1

/-- The encoded message of the hashed prover after the blocks `pre` and then `bs`: by `serO` if
`bs` is empty, and by `ser` if not. -/
def headMsg (serO ser : M → List UInt8) (G : Rounds.Prover Ω Block M Z) (ω : Ω)
    (pre bs : List Block) : List UInt8 :=
  if bs.isEmpty then serO (G.msg ω (pre ++ bs)) else ser (G.msg ω (pre ++ bs))

/-- The encoded messages of the rounds after the blocks `pre ++ bs`, for a nonempty `bs`, are
encoded by `ser`. -/
theorem msgsFrom_headMsg_of_ne (serO ser : M → List UInt8) (G : Rounds.Prover Ω Block M Z)
    (ω : Ω) (pre : List Block) :
    ∀ (tail bs : List Block), bs ≠ [] →
      msgsFrom (headMsg serO ser G ω pre) bs tail =
        (G.rounds ω (pre ++ bs) tail).map fun e => ser e.1
  | [], _, _ => rfl
  | c :: tail, bs, hbs => by
    have hne : bs.isEmpty = false := by
      cases bs with
      | nil => exact absurd rfl hbs
      | cons _ _ => rfl
    rw [msgsFrom, Rounds.Prover.rounds, List.map_cons,
      msgsFrom_headMsg_of_ne serO ser G ω pre tail (bs ++ [c]) (by simp), headMsg, hne,
      List.append_assoc]
    rfl

/-- The encoded messages of the third stage of the hashed prover are `headMap` of its
rounds. -/
theorem msgsFrom_headMsg (serO ser : M → List UInt8) (G : Rounds.Prover Ω Block M Z) (ω : Ω)
    (pre tail : List Block) :
    msgsFrom (headMsg serO ser G ω pre) [] tail = headMap serO ser (G.rounds ω pre tail) := by
  cases tail with
  | nil => rfl
  | cons c tail =>
    rw [msgsFrom, Rounds.Prover.rounds, headMap,
      msgsFrom_headMsg_of_ne serO ser G ω pre tail ([] ++ [c]) (by simp), headMsg]
    simp

/-- An encoded message of the third stage is short if both encodings are. -/
theorem length_headMsg_lt (serO ser : M → List UInt8) (G : Rounds.Prover Ω Block M Z)
    (hser : ∀ ω bs, (ser (G.msg ω bs)).length < 2 ^ 64)
    (hserO : ∀ ω bs, (serO (G.msg ω bs)).length < 2 ^ 64) (ω : Ω) (pre bs : List Block) :
    (headMsg serO ser G ω pre bs).length < 2 ^ 64 := by
  rw [headMsg]
  split_ifs
  · exact hserO ω _
  · exact hser ω _

/-- Two views of the format with an early opening that have the same positions of the two
openings are equal if their other parts are. -/
theorem Blake2sView₃.mk_congr {a a' c c' e e' : List (List UInt8)} {b b' d d' f f' : List Block}
    {o o₁ : Finset (Fin (2 ^ h₁ + 2 ^ h₂))}
    {r r' : (j : Fin (2 ^ h₁ + 2 ^ h₂)) → j ∈ o → List F128}
    {r₁ r₁' : (j : Fin (2 ^ h₁ + 2 ^ h₂)) → j ∈ o₁ → List F128}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    (hr : r = r') (hr₁ : r₁ = r₁') :
    ({ msgs₁ := a, coins₁ := b, msgs₂ := c, coins₂ := d, opened := o, rows := r, opened₁ := o₁,
        rows₁ := r₁, msgs₃ := e, coins₃ := f } : Blake2sView₃ h₁ h₂) =
      { msgs₁ := a', coins₁ := b', msgs₂ := c', coins₂ := d', opened := o, rows := r',
        opened₁ := o₁, rows₁ := r₁', msgs₃ := e', coins₃ := f' } := by
  subst ha hb hc hd he hf hr hr₁
  rfl

variable (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)

/-- The view of the format of BLAKE2s with an early opening that is read from a view in rounds:
the encoded messages and the blocks of the three stages, the positions of the two openings, and
at these positions the columns that `rowR` reads from the rounds and the final response. -/
def blake2sStageView (t₁ t₂ t₃ : List (M × Block)) (z : Z) : Blake2sView₃ h₁ h₂ :=
  { msgs₁ := t₁.map fun e => ser e.1
    coins₁ := t₁.map Prod.snd
    msgs₂ := t₂.map fun e => ser e.1
    coins₂ := t₂.map Prod.snd
    opened := openedR t₁ t₂ t₃ z
    rows := fun j _ => rowR t₁ t₂ t₃ z j
    opened₁ := opened₁R t₁ t₂
    rows₁ := fun j _ => rowR t₁ t₂ t₃ z j
    msgs₃ := headMap serO ser t₃
    coins₃ := t₃.map Prod.snd }

variable (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)

/-- The hashed prover with an early opening of a prover in rounds: `blake2sProver₃` with the
columns `rows₁` and `rows₂`, the encoded messages of `G`, and the positions that `opened₁R` and
`openedR` read from its rounds. The columns that it opens are columns that it committed, in
every run. -/
def blake2sRoundsProver₃ : FSProver₃ (blake2sFormat₃ ctx h₁ h₂ paths₁ paths₂) Ω :=
  blake2sProver₃ ctx h₁ h₂ paths₁ paths₂ rows₁ rows₂ (fun ω bs => ser (G.msg ω bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω (b₁ ++ b₂) bs)
    (fun ω (b₁ b₂ : List Block) => opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂))
    (fun ω (b₁ b₂ b₃ : List Block) => openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
      (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃)))

/-- The view of the hashed prover, in terms of the rounds of `G`: it differs from
`blake2sStageView` of these rounds only in the columns, which are the committed columns. -/
theorem blake2sRoundsProver₃_view (ω : Ω) (b₁ b₂ b₃ : List Block) :
    (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view ω b₁ b₂
        b₃ =
      { msgs₁ := (G.rounds ω [] b₁).map fun e => ser e.1
        coins₁ := (G.rounds ω [] b₁).map Prod.snd
        msgs₂ := (G.rounds ω b₁ b₂).map fun e => ser e.1
        coins₂ := (G.rounds ω b₁ b₂).map Prod.snd
        opened := openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
          (G.last ω (b₁ ++ b₂ ++ b₃))
        rows := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j
        opened₁ := opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
        rows₁ := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j
        msgs₃ := headMap serO ser (G.rounds ω (b₁ ++ b₂) b₃)
        coins₃ := (G.rounds ω (b₁ ++ b₂) b₃).map Prod.snd } :=
  Blake2sView₃.mk_congr (map_ser_rounds ser G ω [] b₁).symm (G.map_snd_rounds ω [] b₁).symm
    (map_ser_rounds_shift ser G ω b₁ b₂).symm (G.map_snd_rounds ω b₁ b₂).symm
    (msgsFrom_headMsg serO ser G ω (b₁ ++ b₂) b₃) (G.map_snd_rounds ω (b₁ ++ b₂) b₃).symm rfl rfl

/-- **On a run that passes, the view of the hashed prover is the view read from its rounds.**
Let the reader `rowR` find the committed columns at the positions of both openings, whenever one
of the two views passes `good` (`hrow`). Then `forgetView good` keeps the same of the two
views. On a run in which both fail, both are forgotten. -/
theorem blake2sRoundsProver₃_forget_view (good : Blake2sView₃ h₁ h₂ → Bool) (ω : Ω)
    (b₁ b₂ b₃ : List Block)
    (hrow : (good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁
          rows₂).view ω b₁ b₂ b₃) = true ∨
        good (blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
          (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))) = true) →
      ∀ j, (j ∈ opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) ∨
          j ∈ openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
            (G.last ω (b₁ ++ b₂ ++ b₃))) →
        rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
          (G.last ω (b₁ ++ b₂ ++ b₃)) j = Fin.append (rows₁ ω) (rows₂ ω b₁) j) :
    forgetView good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁
        rows₂).view ω b₁ b₂ b₃) =
      forgetView good (blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁)
        (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))) := by
  by_cases hg : good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁
        rows₂).view ω b₁ b₂ b₃) = true ∨
      good (blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
        (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))) = true
  · have e : (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁
          rows₂).view ω b₁ b₂ b₃ =
        blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
          (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃)) := by
      rw [blake2sRoundsProver₃_view]
      exact Blake2sView₃.mk_congr rfl rfl rfl rfl rfl rfl
        (funext₂ fun j hj => (hrow hg j (Or.inr hj)).symm)
        (funext₂ fun j hj => (hrow hg j (Or.inl hj)).symm)
    rw [e]
  · rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hg
    simp only [forgetView, hg.1, hg.2, Bool.false_eq_true, ↓reduceIte]

end Reading

end PQZcash.Hinoki.ZK
