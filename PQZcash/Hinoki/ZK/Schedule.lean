module

public import PQZcash.Hinoki.ZK.Compose

@[expose] public section

/-!
# A schedule of masked messages as one prefix game

A proof system of Hinoki's kind sends a long list of messages, and each message hides its clear
value behind a fresh draw of the prover. The stage files prove for each kind of message that the
verifier's view has a law that does not depend on the clear value. This file runs any list of such
steps as one game and proves that its prefix is simulated from public data (`simulated`).

## The objects

* `Kind` is the shape of one step: `coins` (only the verifier acts), `free` (committed bits that
  no message reads), `mask` (field elements with additive pads), `xor` (bounded integers with XOR
  pads), `triple` (a sacrificed product) and `trace` (trace packing).
* `Sorts` gives the types of the field elements and of the verifier's coins, with the field
  operations. `Sorts.Finite` adds that the fields are finite. Only laws and theorems take it.
* A schedule is a list of labels with a `kind` for each label. Each step has its own draw, so no
  pad hides two messages. This holds by construction, for every list.
* The public state `Pub` is the log of all completed steps, with the statement, the header and the
  pins. A record of the log holds the messages of its step and the verifier's raw coins. The
  private state `Sec` is the witness and the list of all draws so far.
* `Replay` is the verifier's side: the rule of each step (challenges and public aborts), and the
  query and the target of the final claim. All its fields read public data.
* `ProverModel` is the honest prover's clear side: `clear l` gives the clear values of step `l`
  from the public state, the witness and the earlier draws, or `none` when the prover fails. `data`
  gives the committed vector from the witness and all draws.
* `run` is the real prover and `simulate` the simulator, as functions of their tapes. `simulate`
  takes the `Replay` and no `ProverModel`, so it cannot read a witness or a clear value. Both use
  the same rules.

## What is proved

`Honest` states two facts about every state that the real run can reach from a satisfying witness
and a possible header (`Reach`): the clear values of the next step are defined and admissible
(`ready`), and at the end the committed data satisfy the final claim (`claim`). A header is
possible when its coins are in the support of `Laws.header`. Under `Honest`:

* `prefix_eq` and `claim_eq`: the two facts of `PrefixGame.Simulated` at every possible header.
* `simulated`: `PrefixGame.Simulated`, when every header is possible. The theorems of the opening
  layer take this form.

## What is not proved

* `Honest` is a hypothesis. For a model of a concrete prover its two fields are the deterministic
  facts of the protocol: bounds, trace zero, completeness of the prover's own checks, and the
  correctness of the public replay. `Kind.Sent` says what a completed step added to the log.
* That a `ProverModel` agrees with an implementation is not a statement of this file.
* The pads of a model are uniform on their types, and the verifier's coins are independent of
  them and of each other.
* A product has one abort. See `§ Stopped steps`.

## Stopped steps

A stopped step shows the log before it, the messages of the step, a reason and the verifier's raw
coins of the step. The verifier's tape holds both coins of trace packing from the start, so a run
that stops at the first shows the second too. A stopped product shows its operands and its coins
and no reason, because `Triple.stage` aborts only on a zero challenge. A rule can stop a product
for another public reason only by returning zero.

## Raw coins in the view

The theorems of `Triple` and `Trace` are stated for a view with the challenge. `Kind.real` runs
these stages for each fixed value of the coins, with a verifier that has no coins, and writes the
value into the record and the abort data. `map_expose` then draws the coins: laws that are equal
for each value stay equal.
-/

namespace PQZcash.Hinoki.ZK.Schedule

open PQZcash.Oracle

/-! ## Kinds of steps -/

/-- The shape of one step. `Φ` has a code for each field and `Γ` a code for each type of
verifier's coins. The counts are numbers of field elements or of integers. -/
inductive Kind (Φ Γ : Type) where
  /-- Only the verifier acts: it draws coins of code `c`. -/
  | coins (c : Γ)
  /-- The prover draws `n` words of the widths `w` and sends nothing. They are committed bits that
  no message reads. -/
  | free (n : ℕ) (w : Fin n → ℕ)
  /-- `n` elements of the field `φ`, each plus its own pad, and then coins of code `c`. -/
  | mask (φ : Φ) (n : ℕ) (c : Γ)
  /-- `n` integers of the widths `w`, each XOR its own pad, and then coins of code `c`. -/
  | xor (n : ℕ) (w : Fin n → ℕ) (c : Γ)
  /-- A sacrificed product in the field `φ`: two masked operands, a challenge from coins of code
  `c`, and two differences. -/
  | triple (φ : Φ) (c : Γ)
  /-- Trace packing of `n` words of the binary field: the words, batch weights from coins `c₁`,
  the blinded combination, and a scalar from coins `c₂`. -/
  | trace (n : ℕ) (c₁ c₂ : Γ)

/-- The types behind the codes. `El φ` is a field for each field code. `B` is the binary field of
trace packing and of the final claim, and `N` its degree over the field with two elements. `Coin c`
is the type of the verifier's coins of code `c`. The structure holds what an algorithm needs: the
field operations and decidable equality. What only a law or a proof needs is in `Sorts.Finite`. -/
structure Sorts (Φ Γ : Type) where
  /-- The field of each field code. -/
  El : Φ → Type
  /-- The binary field. -/
  B : Type
  /-- The verifier's coins of each coin code. -/
  Coin : Γ → Type
  /-- The degree of `B` over the field with two elements. -/
  N : ℕ
  [elField : ∀ φ, Field (El φ)]
  [elDecEq : ∀ φ, DecidableEq (El φ)]
  [bField : Field B]
  [bDecEq : DecidableEq B]

attribute [instance] Sorts.elField Sorts.elDecEq Sorts.bField Sorts.bDecEq

/-- The fields of `𝔖` are finite, and `B` has characteristic two and `2 ^ N` elements. The laws of
the coins and the theorems need this. The real run and the simulator, as functions of their tapes,
do not, so they stay computable when a `Fintype` instance is not. -/
class Sorts.Finite {Φ Γ : Type} (𝔖 : Sorts Φ Γ) where
  /-- Each field is finite. -/
  elFintype : ∀ φ, Fintype (𝔖.El φ)
  /-- The binary field is finite. -/
  bFintype : Fintype 𝔖.B
  /-- The binary field has characteristic two. -/
  bCharP : CharP 𝔖.B 2
  /-- `B` has `2 ^ N` elements. -/
  card_B : Fintype.card 𝔖.B = 2 ^ 𝔖.N

attribute [instance_reducible, instance] Sorts.Finite.elFintype Sorts.Finite.bFintype

attribute [instance] Sorts.Finite.bCharP

variable {Φ Γ : Type}

/-- The private state of a schedule: the witness and every draw of the prover so far, the earliest
first. -/
@[ext]
structure Priv (Wit PadEv : Type) where
  /-- The witness. -/
  wit : Wit
  /-- The draws of the completed steps, in order. -/
  pads : List PadEv

/-- Record one more draw. -/
def Priv.push {Wit PadEv : Type} (t : Priv Wit PadEv) (e : PadEv) : Priv Wit PadEv :=
  ⟨t.wit, t.pads ++ [e]⟩

/-- The verifier's decision as a result: it continues with its coins `v`, or aborts with a reason
and the same coins. -/
def verdict {Why V : Type} (r : Option Why) (v : V) : Result (Why × V) V :=
  match r with
  | none => .done v
  | some e => .abort (e, v)

/-- The verifier continues exactly when its rule gave no reason to abort. -/
theorem verdict_eq_done {Why V : Type} {r : Option Why} {v v' : V} :
    verdict r v = .done v' ↔ r = none ∧ v' = v := by
  cases r <;> simp [verdict, eq_comm]

/-! ### Laws of independent coins -/

section Laws

variable {α β γ κ V X : Type*}

/-- The image of an independent pair, with the second part drawn first. -/
theorem map_prodLaw_swap (μ : PMF α) (ν : PMF β) (f : α × β → γ) :
    (prodLaw μ ν).map f = ν.bind fun b => μ.map fun a => f (a, b) := by
  rw [prodLaw_eq_bind_swap, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

/-- A pair whose second part is constant is the image of its first part. -/
theorem map_prodLaw_pure (μ : PMF α) (u : β) (f : α × β → γ) :
    (prodLaw μ (PMF.pure u)).map f = μ.map fun a => f (a, u) := by
  rw [prodLaw_map]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- A pair whose first part is constant is the image of its second part. -/
theorem map_pure_prodLaw (u : α) (μ : PMF β) (f : α × β → γ) :
    (prodLaw (PMF.pure u) μ).map f = μ.map fun b => f (u, b) := by
  rw [prodLaw_map, PMF.pure_bind]

/-- Two constants are a constant pair. -/
theorem prodLaw_pure_pure (a : α) (b : β) :
    prodLaw (PMF.pure a) (PMF.pure b) = PMF.pure (a, b) := by
  rw [prodLaw, PMF.pure_bind, PMF.pure_map]

/-- **Showing an independent coin keeps equal laws equal.** Let two experiments `f b` and `g b`
have the same law for each value `b` of a coin. Then they have the same law when `b` is drawn
independently, and the outcome may contain `b`. This puts the verifier's raw coins into the view
of a stage whose theorem is stated for the challenge only. -/
theorem map_expose (μ : PMF α) (μ' : PMF κ) (ν : PMF V) (f : V → α → X) (g : V → κ → X)
    (h : ∀ b, μ.map (f b) = μ'.map (g b)) :
    (prodLaw μ ν).map (fun c => f c.2 c.1) = (prodLaw μ' ν).map fun k => g k.2 k.1 := by
  rw [map_prodLaw_swap, map_prodLaw_swap]
  exact congrArg _ (funext h)

end Laws

namespace Kind

variable (𝔖 : Sorts Φ Γ)

/-- The prover's fresh draws of a step. -/
abbrev Pad : Kind Φ Γ → Type
  | coins _ => Unit
  | free _ w => Xor.Words w
  | mask φ n _ => Fin n → 𝔖.El φ
  | xor _ w _ => Xor.Words w
  | triple φ _ => Triple.Factors (𝔖.El φ)
  | trace n _ _ => (Fin n → 𝔖.B) × 𝔖.B

/-- The clear values of a step: what the prover would send without masks. For a product they are
the two operands, and for trace packing the words of trace zero. -/
abbrev Clear : Kind Φ Γ → Type
  | coins _ => Unit
  | free _ _ => Unit
  | mask φ n _ => Fin n → 𝔖.El φ
  | xor n _ _ => Fin n → ℕ
  | triple φ _ => 𝔖.El φ × 𝔖.El φ
  | trace n _ _ => Fin n → 𝔖.B

/-- The verifier's coins of a step. -/
abbrev VCoin : Kind Φ Γ → Type
  | coins c => 𝔖.Coin c
  | free _ _ => Unit
  | mask _ _ c => 𝔖.Coin c
  | xor _ _ c => 𝔖.Coin c
  | triple _ c => 𝔖.Coin c
  | trace _ c₁ c₂ => 𝔖.Coin c₁ × 𝔖.Coin c₂

/-- What a completed step adds to the public log: the messages and the verifier's raw coins. A
product also records its challenge, which the rule computes from the coins, and the two
differences. Trace packing records its transcript and both coins. -/
abbrev Record : Kind Φ Γ → Type
  | coins c => 𝔖.Coin c
  | free _ _ => Unit
  | mask φ n c => (Fin n → 𝔖.El φ) × 𝔖.Coin c
  | xor _ w c => Xor.Words w × 𝔖.Coin c
  | triple φ c => (𝔖.El φ × 𝔖.El φ) × 𝔖.El φ × (𝔖.El φ × 𝔖.El φ) × 𝔖.Coin c
  | trace n c₁ c₂ => Trace.Transcript (Fin n) 𝔖.B × (𝔖.Coin c₁ × 𝔖.Coin c₂)

/-- What is public about a step that the verifier stopped: the messages sent so far, the reason,
and the verifier's raw coins of the step. A product stops only on a zero challenge, after the
operands. Trace packing shows both coins, also when it stopped before the second was used. A
step of coins may stop without a reason, as a product does: its reason is optional. -/
abbrev Stopped (Why : Type) : Kind Φ Γ → Type
  | coins c => Option Why × 𝔖.Coin c
  | free _ _ => Empty
  | mask φ n c => (Fin n → 𝔖.El φ) × Why × 𝔖.Coin c
  | xor _ w c => Xor.Words w × Why × 𝔖.Coin c
  | triple φ c => (𝔖.El φ × 𝔖.El φ) × 𝔖.Coin c
  | trace n c₁ c₂ => Trace.Abort (Fin n) 𝔖.B Why × (𝔖.Coin c₁ × 𝔖.Coin c₂)

/-- The simulator's coins of a step: a value for each message, and the verifier's coins. For a
product the values are the operands and the differences of a stopped run. -/
abbrev SimCoin : Kind Φ Γ → Type
  | coins c => 𝔖.Coin c
  | free _ _ => Unit
  | mask φ n c => (Fin n → 𝔖.El φ) × 𝔖.Coin c
  | xor _ w c => Xor.Words w × 𝔖.Coin c
  | triple φ c => ((𝔖.El φ × 𝔖.El φ) × (𝔖.El φ × 𝔖.El φ)) × 𝔖.Coin c
  | trace n c₁ c₂ => ((Fin n → 𝔖.B) × 𝔖.B) × (𝔖.Coin c₁ × 𝔖.Coin c₂)

/-- The verifier's rule of a step, a function of the public state `Q`, the messages and the
verifier's coins. For `coins`, `mask` and `xor` it returns a reason to abort or `none`. For
`coins` the reason is optional: `some none` stops on a public test of the coins alone, with
nothing to say, and a rule that stops this way needs no value of `Why`. For a
product it returns the challenge, and the step aborts when the challenge is zero. For trace packing
it has one function for the batch weights and one for the scalar. -/
abbrev Rule (Q Why : Type) : Kind Φ Γ → Type
  | coins c => Q → 𝔖.Coin c → Option (Option Why)
  | free _ _ => Unit
  | mask φ n c => Q → (Fin n → 𝔖.El φ) → 𝔖.Coin c → Option Why
  | xor _ w c => Q → Xor.Words w → 𝔖.Coin c → Option Why
  | triple φ c => Q → 𝔖.El φ × 𝔖.El φ → 𝔖.Coin c → 𝔖.El φ
  | trace n c₁ c₂ =>
      (Q → (Fin n → 𝔖.B) → 𝔖.Coin c₁ → Result Why (Fin n → 𝔖.B)) ×
        (Q → (Fin n → 𝔖.B) → (Fin n → 𝔖.B) → 𝔖.B → 𝔖.Coin c₂ → Result Why 𝔖.B)

/-- What the honest prover must know about its clear values before it masks them. An integer
fits its width, and a word of trace packing has trace zero. The other kinds ask nothing. -/
def Admissible : (k : Kind Φ Γ) → k.Clear 𝔖 → Prop
  | coins _, _ => True
  | free _ _, _ => True
  | mask _ _ _, _ => True
  | xor _ w _, v => Xor.Fits w v
  | triple _ _, _ => True
  | trace _ _ _, z => ∀ i, Trace.tr 𝔖.N (z i) = 0

/-- A kind that asks nothing of its clear values: every kind except `xor` and `trace`. -/
def Plain : Kind Φ Γ → Prop
  | xor _ _ _ => False
  | trace _ _ _ => False
  | _ => True

variable {𝔖} in
/-- For a plain kind all clear values are admissible. -/
theorem admissible_of_plain {k : Kind Φ Γ} (hk : k.Plain) (v : k.Clear 𝔖) : k.Admissible 𝔖 v := by
  cases k <;> trivial

instance : (k : Kind Φ Γ) → (v : k.Clear 𝔖) → Decidable (k.Admissible 𝔖 v)
  | coins _, _ => inferInstanceAs (Decidable True)
  | free _ _, _ => inferInstanceAs (Decidable True)
  | mask _ _ _, _ => inferInstanceAs (Decidable True)
  | xor _ w _, v => inferInstanceAs (Decidable (∀ i, v i < 2 ^ w i))
  | triple _ _, _ => inferInstanceAs (Decidable True)
  | trace _ _ _, z => inferInstanceAs (Decidable (∀ i, Trace.tr 𝔖.N (z i) = 0))

/-! ### The laws of the coins -/

/-- The law of the prover's draws of a step: uniform on their type. -/
noncomputable def padLaw [𝔖.Finite] : (k : Kind Φ Γ) → PMF (k.Pad 𝔖)
  | coins _ => PMF.pure ()
  | free _ w => uniform (Xor.Words w)
  | mask φ n _ => uniform (Fin n → 𝔖.El φ)
  | xor _ w _ => uniform (Xor.Words w)
  | triple φ _ => uniform (Triple.Factors (𝔖.El φ))
  | trace n _ _ => uniform ((Fin n → 𝔖.B) × 𝔖.B)

variable {𝔖}

/-- The law of the verifier's coins of a step, from a law `ν c` for each coin code. -/
noncomputable def coinLaw (ν : (c : Γ) → PMF (𝔖.Coin c)) : (k : Kind Φ Γ) → PMF (k.VCoin 𝔖)
  | coins c => ν c
  | free _ _ => PMF.pure ()
  | mask _ _ c => ν c
  | xor _ _ c => ν c
  | triple _ c => ν c
  | trace _ c₁ c₂ => prodLaw (ν c₁) (ν c₂)

/-- The law of the simulator's coins of a step: uniform values for the messages and the verifier's
coins with their law. -/
noncomputable def simLaw [𝔖.Finite] (ν : (c : Γ) → PMF (𝔖.Coin c)) :
    (k : Kind Φ Γ) → PMF (k.SimCoin 𝔖)
  | coins c => ν c
  | free _ _ => PMF.pure ()
  | mask φ n c => prodLaw (uniform (Fin n → 𝔖.El φ)) (ν c)
  | xor _ w c => prodLaw (uniform (Xor.Words w)) (ν c)
  | triple φ c =>
      prodLaw (prodLaw (uniform (𝔖.El φ × 𝔖.El φ)) (uniform (𝔖.El φ × 𝔖.El φ))) (ν c)
  | trace n c₁ c₂ => prodLaw (uniform ((Fin n → 𝔖.B) × 𝔖.B)) (prodLaw (ν c₁) (ν c₂))

/-! ### One step, real and simulated

Both are stages on the common states. `rec`, `pad` and `stop` wrap the record, the draw and the
abort data of the step into the event types of the schedule. -/

variable {Ev PadEv X Ctx Wit Why : Type}

/-- The real step for the clear values `v`. It masks `v` with the draws `c.1`, runs the
verifier's rule on the coins `c.2`, appends the record to the log, and records the draws in the
private state. Each kind is the stage of its stage file with constant clear values. For a product
and for trace packing the stage runs with the verifier's coins `c.2` fixed, so that the record and
the abort data can hold them. -/
def real : (k : Kind Φ Γ) → (k.Record 𝔖 → Ev) → (k.Pad 𝔖 → PadEv) → (k.Stopped 𝔖 Why → X) →
    k.Rule 𝔖 (Log Ev Ctx) Why → k.Clear 𝔖 →
    CoinStage (Log Ev Ctx) (Priv Wit PadEv) (k.Pad 𝔖 × k.VCoin 𝔖) (Log Ev Ctx × X) (Log Ev Ctx)
      (Priv Wit PadEv)
  | coins _, rec, pad, stop, rule, _ => fun q t c =>
      match rule q c.2 with
      | none => .done (q.push [rec c.2], t.push (pad c.1))
      | some e => .abort (q, stop (e, c.2))
  | free _ _, rec, pad, _, _, _ => fun q t c => .done (q.push [rec ()], t.push (pad c.1))
  | mask _ _ _, rec, pad, stop, rule, v =>
      (Mask.coinStage (fun q m coin => verdict (rule q m coin) coin) (AddMonoidHom.id _)
        (fun _ _ => v) (fun q m coin => q.push [rec (m, coin)])
        (fun t u _ => t.push (pad u))).mapAbort fun e => (e.1, stop (e.2.1, e.2.2))
  | xor _ w _, rec, pad, stop, rule, v =>
      (Xor.coinStage w (fun q m coin => verdict (rule q m coin) coin)
        (fun q m coin => q.push [rec (m, coin)]) (fun _ => v)
        (fun t u _ => t.push (pad u))).mapAbort fun e => (e.1, stop (e.2.1, e.2.2))
  | triple _ _, rec, pad, stop, rule, v => fun q t c =>
      (Triple.coinStage (V := Unit) (fun q m _ => rule q m c.2)
        (fun q m τ de => q.push [rec (m, τ, de, c.2)]) (fun _ => v.1) (fun _ => v.2)
        (fun t u _ => t.push (pad u)) q t (c.1, ())).mapAbort fun e => (e.1, stop (e.2, c.2))
  | trace _ _ _, rec, pad, stop, rule, v => fun q t c =>
      (Trace.coinStage (V₁ := Unit) (V₂ := Unit) 𝔖.N (fun q u _ => rule.1 q u c.2.1)
        (fun q u δ a _ => rule.2 q u δ a c.2.2) (fun q tr => q.push [rec (tr, c.2)])
        (fun _ _ => v) (fun t u _ => t.push (pad u)) q t (c.1, ((), ()))).mapAbort
          fun e => (e.1, stop (e.2, c.2))

/-- The simulated step. It takes the messages from its coins and runs the same rule. It has no
argument for clear values or for a private state. -/
def sim : (k : Kind Φ Γ) → (k.Record 𝔖 → Ev) → (k.Stopped 𝔖 Why → X) →
    k.Rule 𝔖 (Log Ev Ctx) Why → SimStage (Log Ev Ctx) (k.SimCoin 𝔖) (Log Ev Ctx × X) (Log Ev Ctx)
  | coins _, rec, stop, rule => fun q c =>
      match rule q c with
      | none => .done (q.push [rec c])
      | some e => .abort (q, stop (e, c))
  | free _ _, rec, _, _ => fun q _ => .done (q.push [rec ()])
  | mask _ _ _, rec, stop, rule =>
      (Mask.simStage (fun q m coin => verdict (rule q m coin) coin)
        (fun q m coin => q.push [rec (m, coin)])).mapAbort fun e => (e.1, stop (e.2.1, e.2.2))
  | xor _ w _, rec, stop, rule =>
      (Xor.simStage w (fun q m coin => verdict (rule q m coin) coin)
        (fun q m coin => q.push [rec (m, coin)])).mapAbort fun e => (e.1, stop (e.2.1, e.2.2))
  | triple _ _, rec, stop, rule => fun q k =>
      (Triple.simStage (V := Unit) (fun q m _ => rule q m k.2)
        (fun q m τ de => q.push [rec (m, τ, de, k.2)]) q (k.1.1, ((), k.1.2))).mapAbort
          fun e => (e.1, stop (e.2, k.2))
  | trace _ _ _, rec, stop, rule => fun q k =>
      (Trace.simStage (V₁ := Unit) (V₂ := Unit) (fun q u _ => rule.1 q u k.2.1)
        (fun q u δ a _ => rule.2 q u δ a k.2.2) (fun q tr => q.push [rec (tr, k.2)]) q
        (k.1, ((), ()))).mapAbort fun e => (e.1, stop (e.2, k.2))

/-- The record of a completed step. `Sent rule q v c e` says that the real step for the clear
values `v`, on the draws `c.1` and the coins `c.2`, completes from the public state `q` with the
record `e`. Each message is the clear value under its pad, and the verifier did not abort. -/
def Sent {Q : Type} : (k : Kind Φ Γ) → k.Rule 𝔖 Q Why → Q → k.Clear 𝔖 →
    k.Pad 𝔖 × k.VCoin 𝔖 → k.Record 𝔖 → Prop
  | coins _, rule, q, _, c, e => rule q c.2 = none ∧ e = c.2
  | free _ _, _, _, _, _, _ => True
  | mask _ _ _, rule, q, v, c, e => rule q (v + c.1) c.2 = none ∧ e = (v + c.1, c.2)
  | xor _ w _, rule, q, v, c, e =>
      rule q (Xor.maskAll (Xor.encode w v) c.1) c.2 = none ∧
        e = (Xor.maskAll (Xor.encode w v) c.1, c.2)
  | triple _ _, rule, q, v, c, e =>
      rule q (v.1 + c.1.1.1, v.2 + c.1.1.2) c.2 ≠ 0 ∧
        e = ((v.1 + c.1.1.1, v.2 + c.1.1.2), rule q (v.1 + c.1.1.1, v.2 + c.1.1.2) c.2,
          Triple.respond (rule q (v.1 + c.1.1.1, v.2 + c.1.1.2) c.2) c.1, c.2)
  | trace _ _ _, rule, q, v, c, e =>
      ∃ δ η, rule.1 q (Trace.announce v c.1.1) c.2.1 = .done δ ∧
        rule.2 q (Trace.announce v c.1.1) δ (Trace.respond c.1 δ) c.2.2 = .done η ∧
        e = (Trace.honest v c.1 δ η, c.2)

/-- A completed real step appended one record that satisfies `Sent` to the log, and its draws to
the private state. -/
theorem real_done {k : Kind Φ Γ} {rec : k.Record 𝔖 → Ev} {pad : k.Pad 𝔖 → PadEv}
    {stop : k.Stopped 𝔖 Why → X} {rule : k.Rule 𝔖 (Log Ev Ctx) Why} {v : k.Clear 𝔖}
    {q q' : Log Ev Ctx} {t t' : Priv Wit PadEv} {c : k.Pad 𝔖 × k.VCoin 𝔖}
    (h : real k rec pad stop rule v q t c = .done (q', t')) :
    ∃ e, k.Sent rule q v c e ∧ q' = q.push [rec e] ∧ t' = t.push (pad c.1) := by
  cases k with
  | coins _ =>
    simp only [real] at h
    cases hr : rule q c.2 with
    | some e => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.done.inj h)
      exact ⟨c.2, ⟨hr, rfl⟩, rfl, rfl⟩
  | free _ _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.done.inj h)
    exact ⟨(), trivial, rfl, rfl⟩
  | mask _ _ _ =>
    obtain ⟨r, hr, rfl, rfl⟩ := Mask.coinStage_done (Result.mapAbort_eq_done.mp h)
    obtain ⟨hnone, rfl⟩ := verdict_eq_done.mp hr
    exact ⟨_, ⟨hnone, rfl⟩, rfl, rfl⟩
  | xor _ _ _ =>
    obtain ⟨r, hr, rfl, rfl⟩ := Xor.coinStage_done (Result.mapAbort_eq_done.mp h)
    obtain ⟨hnone, rfl⟩ := verdict_eq_done.mp hr
    exact ⟨_, ⟨hnone, rfl⟩, rfl, rfl⟩
  | triple _ _ =>
    obtain ⟨τ, rfl, hne, rfl, rfl⟩ := Triple.coinStage_done (Result.mapAbort_eq_done.mp h)
    exact ⟨_, ⟨hne, rfl⟩, rfl, rfl⟩
  | trace _ _ _ =>
    obtain ⟨δ, η, hw, hs, rfl, rfl⟩ := Trace.coinStage_done (Result.mapAbort_eq_done.mp h)
    exact ⟨_, ⟨δ, η, hw, hs, rfl⟩, rfl, rfl⟩

/-- **One step is simulated, for any admissible clear values.** On uniform draws and independent
coins of the verifier, the public part of the real step for `v` has the law of the simulated step.
The right side does not mention `v`. Each case is the theorem of its stage file. -/
theorem real_hvzk [𝔖.Finite] (ν : (c : Γ) → PMF (𝔖.Coin c)) (k : Kind Φ Γ) (rec : k.Record 𝔖 → Ev)
    (pad : k.Pad 𝔖 → PadEv) (stop : k.Stopped 𝔖 Why → X) (rule : k.Rule 𝔖 (Log Ev Ctx) Why)
    (v : k.Clear 𝔖) (hv : k.Admissible 𝔖 v) :
    StageHVZK (fun _ _ => True)
      ((real (Wit := Wit) k rec pad stop rule v).law (prodLaw (k.padLaw 𝔖) (k.coinLaw ν)))
      ((sim k rec stop rule).law (k.simLaw ν)) (fun _ _ => True) := by
  cases k with
  | coins c =>
    refine ⟨fun q t _ => ?_, fun _ _ _ _ _ _ => trivial⟩
    have hfst : (Result.map Prod.fst ∘ real (Wit := Wit) (.coins c) rec pad stop rule v q t) =
        fun x => sim (.coins c) rec stop rule q x.2 := by
      funext x
      simp only [Function.comp_apply, real, sim]
      cases rule q x.2 <;> rfl
    rw [Stage.view, CoinStage.law, PMF.map_comp, hfst, prodLaw_map, SimStage.law]
    exact PMF.bind_const (PMF.pure ()) ((ν c).map (sim (.coins c) rec stop rule q))
  | free n w =>
    refine ⟨fun q t _ => ?_, fun _ _ _ _ _ _ => trivial⟩
    rw [Stage.view, CoinStage.law, PMF.map_comp, SimStage.law]
    exact (PMF.map_const _ (Result.done (q.push [rec ()]))).trans
      (PMF.map_const _ (Result.done (q.push [rec ()]))).symm
  | mask φ n c =>
    have h := (Mask.coinStage_hvzk_capstone (ν c)
      (fun (q : Log Ev Ctx) m coin => verdict (rule q m coin) coin) (AddMonoidHom.id _)
      (fun m => ⟨m, rfl⟩) (fun _ (_ : Priv Wit PadEv) => v)
      (fun q m coin => q.push [rec (m, coin)]) (fun t u _ => t.push (pad u))
      (Inv := fun _ _ => True) (Inv' := fun _ _ => True) fun _ _ _ _ _ _ _ => trivial).mapAbort
        fun e => (e.1, stop (e.2.1, e.2.2))
    rw [← CoinStage.law_mapAbort, ← SimStage.law_mapAbort] at h
    exact h
  | xor n w c =>
    have h := (Xor.coinStage_hvzk_capstone (ν c)
      (fun (q : Log Ev Ctx) m coin => verdict (rule q m coin) coin)
      (fun q m coin => q.push [rec (m, coin)]) (fun (_ : Priv Wit PadEv) => v)
      (fun t u _ => t.push (pad u))
      (Inv := fun _ _ => True) (Inv' := fun _ _ => True) fun _ _ _ _ _ _ _ => trivial).mapAbort
        fun e => (e.1, stop (e.2.1, e.2.2))
    rw [← CoinStage.law_mapAbort, ← SimStage.law_mapAbort] at h
    exact h
  | triple φ c =>
    refine ⟨fun q t _ => ?_, fun _ _ _ _ _ _ => trivial⟩
    -- For each value `b` of the coins the step is `Triple.coinStage` for a verifier without coins.
    have hb : ∀ b : 𝔖.Coin c,
        (uniform (Triple.Factors (𝔖.El φ))).map (fun w =>
            (real (Wit := Wit) (.triple φ c) rec pad stop rule v q t (w, b)).map Prod.fst) =
          (prodLaw (uniform (𝔖.El φ × 𝔖.El φ)) (uniform (𝔖.El φ × 𝔖.El φ))).map fun k =>
            sim (.triple φ c) rec stop rule q (k, b) := by
      intro b
      have h := ((Triple.coinStage_hvzk_capstone (PMF.pure ())
        (fun (q : Log Ev Ctx) m (_ : Unit) => rule q m b)
        (fun q m τ de => q.push [rec (m, τ, de, b)]) (fun (_ : Priv Wit PadEv) => v.1)
        (fun _ => v.2) (fun t u _ => t.push (pad u))
        (Inv := fun _ _ => True) (Inv' := fun _ _ => True)
        fun _ _ _ _ _ _ _ _ => trivial).mapAbort
          fun e => (e.1, stop (e.2, b))).view_eq q t trivial
      rw [Stage.view, Stage.mapAbort, CoinStage.law, PMF.map_comp, PMF.map_comp, map_prodLaw_pure,
        SimLaw.mapAbort, SimStage.law, PMF.map_comp, Triple.coins, prodLaw_map] at h
      simp only [map_pure_prodLaw] at h
      rw [prodLaw_map]
      exact h
    rw [Stage.view, CoinStage.law, PMF.map_comp, SimStage.law]
    exact map_expose (uniform (Triple.Factors (𝔖.El φ)))
      (prodLaw (uniform (𝔖.El φ × 𝔖.El φ)) (uniform (𝔖.El φ × 𝔖.El φ))) (ν c)
      (fun b w => (real (Wit := Wit) (.triple φ c) rec pad stop rule v q t (w, b)).map Prod.fst)
      (fun b k => sim (.triple φ c) rec stop rule q (k, b)) hb
  | trace n c₁ c₂ =>
    refine ⟨fun q t _ => ?_, fun _ _ _ _ _ _ => trivial⟩
    -- For each value `b` of the two coins the step is `Trace.coinStage` for a verifier without
    -- coins.
    have hb : ∀ b : 𝔖.Coin c₁ × 𝔖.Coin c₂,
        (uniform ((Fin n → 𝔖.B) × 𝔖.B)).map (fun u =>
            (real (Wit := Wit) (.trace n c₁ c₂) rec pad stop rule v q t (u, b)).map Prod.fst) =
          (uniform ((Fin n → 𝔖.B) × 𝔖.B)).map fun k =>
            sim (.trace n c₁ c₂) rec stop rule q (k, b) := by
      intro b
      have h := ((Trace.coinStage_hvzk_capstone (Sorts.Finite.card_B (𝔖 := 𝔖)) (PMF.pure ())
        (PMF.pure ()) (fun (q : Log Ev Ctx) u (_ : Unit) => rule.1 q u b.1)
        (fun q u δ a (_ : Unit) => rule.2 q u δ a b.2) (fun q tr => q.push [rec (tr, b)])
        (fun _ (_ : Priv Wit PadEv) => v) (fun t u _ => t.push (pad u))
        (Inv := fun _ _ => True) (Inv' := fun _ _ => True) (fun _ _ _ => hv)
        fun _ _ _ _ _ _ _ _ _ _ => trivial).mapAbort
          fun e => (e.1, stop (e.2, b))).view_eq q t trivial
      rw [prodLaw_pure_pure, Stage.view, Stage.mapAbort, CoinStage.law, PMF.map_comp, PMF.map_comp,
        map_prodLaw_pure, SimLaw.mapAbort, SimStage.law, PMF.map_comp, map_prodLaw_pure] at h
      exact h
    rw [Stage.view, CoinStage.law, PMF.map_comp, SimStage.law]
    exact map_expose (uniform ((Fin n → 𝔖.B) × 𝔖.B)) (uniform ((Fin n → 𝔖.B) × 𝔖.B))
      (prodLaw (ν c₁) (ν c₂))
      (fun b u => (real (Wit := Wit) (.trace n c₁ c₂) rec pad stop rule v q t (u, b)).map Prod.fst)
      (fun b k => sim (.trace n c₁ c₂) rec stop rule q (k, b)) hb

end Kind

/-! ## The states of a schedule -/

section States

variable (𝔖 : Sorts Φ Γ) {L : Type} (kind : L → Kind Φ Γ)

/-- An event of the public log: the record of a completed step with its label. -/
abbrev Ev : Type := Σ l : L, (kind l).Record 𝔖

/-- An event of the private state: the draws of a completed step with its label. -/
abbrev PadEv : Type := Σ l : L, (kind l).Pad 𝔖

/-- How a run stops early. `stuck l` means that the prover could not produce step `l`: its clear
values were not defined or not admissible. `halt l s` means that the verifier stopped step `l`. -/
inductive Stop (Why : Type) where
  /-- The prover failed at step `l`. -/
  | stuck (l : L)
  /-- The verifier stopped step `l`, and `s` is what is public about the step. -/
  | halt (l : L) (s : (kind l).Stopped 𝔖 Why)

/-- The public data that exist before the first step: the statement, the header of the commitment
and the pins. -/
@[ext]
structure Ctx (Stmt Hd Pins : Type) where
  /-- The statement. -/
  stmt : Stmt
  /-- The header. -/
  header : Hd
  /-- The pins. -/
  pins : Pins

/-- The public state of a schedule: the log of the completed steps, and the context. -/
abbrev Pub (Stmt Hd Pins : Type) : Type := Log (Ev 𝔖 kind) (Ctx Stmt Hd Pins)

/-- The private state of a schedule: the witness and the draws of the completed steps. -/
abbrev Sec (Wit : Type) : Type := Priv Wit (PadEv 𝔖 kind)

/-- The abort data of a schedule: the log before the step that stopped, and how it stopped. -/
abbrev Halt (Stmt Hd Pins Why : Type) : Type := Pub 𝔖 kind Stmt Hd Pins × Stop 𝔖 kind Why

/-- The public state before the first step. -/
def start {Stmt Hd Pins : Type} (x : Stmt) (hd : Hd) (pins : Pins) : Pub 𝔖 kind Stmt Hd Pins :=
  ⟨[], ⟨x, hd, pins⟩⟩

/-- The private state before the first step. -/
def init {Wit : Type} (w : Wit) : Sec 𝔖 kind Wit := ⟨w, []⟩

/-- The verifier's public replay. `header` computes the header of the commitment from public
coins. `rule l` is the verifier's rule of step `l`. `query` and `target` give the final claim
`query pub D = target pub` about the committed data `D`. Every field reads public data only. The
real run and the simulator use the same `Replay`. -/
structure Replay (Stmt HC Hd Pins Why Data : Type) [AddCommGroup Data] [Module 𝔖.B Data] where
  /-- The header, from the statement and public coins. -/
  header : Stmt → HC → Hd
  /-- The verifier's rule of each step. -/
  rule : (l : L) → (kind l).Rule 𝔖 (Pub 𝔖 kind Stmt Hd Pins) Why
  /-- The query of the final claim, from the final public state. -/
  query : Pub 𝔖 kind Stmt Hd Pins → Data →ₗ[𝔖.B] 𝔖.B
  /-- The target of the final claim, from the final public state. -/
  target : Pub 𝔖 kind Stmt Hd Pins → 𝔖.B

/-- The honest prover's clear side. `clear l q t` gives the clear values of step `l` from the
public state `q` and the private state `t`, that is from the statement, the header, the pins, all
earlier messages and challenges, the witness and all earlier draws. `none` means that the prover
fails. `data` gives the committed vector from the statement, the witness and all draws. No field
mentions a `Replay`. -/
structure ProverModel (Stmt Wit Hd Pins Data : Type) where
  /-- The clear values of each step, or `none`. -/
  clear : (l : L) → Pub 𝔖 kind Stmt Hd Pins → Sec 𝔖 kind Wit → Option ((kind l).Clear 𝔖)
  /-- The committed data. -/
  data : Stmt → Wit → List (PadEv 𝔖 kind) → Data

/-- The laws of the public coins: the header coins and the verifier's coins of each code. The
prover's draws are uniform and need no entry. -/
structure Laws (HC : Type) where
  /-- The law of the header coins. -/
  header : PMF HC
  /-- The law of the verifier's coins of each code. -/
  coin : (c : Γ) → PMF (𝔖.Coin c)

/-! ### The tapes of a schedule -/

/-- The prover's tape: the draws of each step, in order. -/
def ProverTape : List L → Type
  | [] => Unit
  | l :: r => (kind l).Pad 𝔖 × ProverTape r

/-- The verifier's tape: the coins of each step, in order. -/
def VerifierTape : List L → Type
  | [] => Unit
  | l :: r => (kind l).VCoin 𝔖 × VerifierTape r

/-- The simulator's tape: its coins of each step, in order. -/
def SimTape : List L → Type
  | [] => Unit
  | l :: r => (kind l).SimCoin 𝔖 × SimTape r

/-- The law of the prover's tape: independent uniform draws. -/
noncomputable def proverLaw [𝔖.Finite] : (sch : List L) → PMF (ProverTape 𝔖 kind sch)
  | [] => PMF.pure ()
  | l :: r => prodLaw ((kind l).padLaw 𝔖) (proverLaw r)

/-- The draws of a tape as events of the private state, one for each step. -/
def padsOf : (sch : List L) → ProverTape 𝔖 kind sch → List (PadEv 𝔖 kind)
  | [], _ => []
  | l :: r, s => ⟨l, s.1⟩ :: padsOf r s.2

variable {𝔖 kind} {HC : Type}

/-- The law of the verifier's tape: independent coins. -/
noncomputable def verifierLaw (ν : Laws 𝔖 HC) : (sch : List L) → PMF (VerifierTape 𝔖 kind sch)
  | [] => PMF.pure ()
  | l :: r => prodLaw ((kind l).coinLaw ν.coin) (verifierLaw ν r)

/-- The law of the simulator's tape: independent coins. -/
noncomputable def simLaw [𝔖.Finite] (ν : Laws 𝔖 HC) :
    (sch : List L) → PMF (SimTape 𝔖 kind sch)
  | [] => PMF.pure ()
  | l :: r => prodLaw ((kind l).simLaw ν.coin) (simLaw ν r)

end States

/-! ## The real run and the simulator -/

section Run

variable {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data]

/-- The simulated step `l`: `Kind.sim` with the rule of the `Replay`. -/
def simStep (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (l : L) :
    SimStage (Pub 𝔖 kind Stmt Hd Pins) ((kind l).SimCoin 𝔖) (Halt 𝔖 kind Stmt Hd Pins Why)
      (Pub 𝔖 kind Stmt Hd Pins) :=
  (kind l).sim (fun e => ⟨l, e⟩) (Stop.halt l) (R.rule l)

/-- The simulator of a schedule. It runs the simulated steps in order on its own tape. Its
arguments are the `Replay` and the list of labels. -/
def simulate (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) : (sch : List L) →
    SimStage (Pub 𝔖 kind Stmt Hd Pins) (SimTape 𝔖 kind sch) (Halt 𝔖 kind Stmt Hd Pins Why)
      (Pub 𝔖 kind Stmt Hd Pins)
  | [] => fun q _ => .done q
  | l :: r => (simStep R l).comp (simulate R r)

variable (M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data)
  (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data)

/-- The real step `l`. The prover computes its clear values. If they are not defined or not
admissible, the run stops with `Stop.stuck l`, an outcome that the simulator never produces.
Otherwise the step is `Kind.real` for these values. -/
def step (l : L) :
    CoinStage (Pub 𝔖 kind Stmt Hd Pins) (Sec 𝔖 kind Wit) ((kind l).Pad 𝔖 × (kind l).VCoin 𝔖)
      (Halt 𝔖 kind Stmt Hd Pins Why) (Pub 𝔖 kind Stmt Hd Pins) (Sec 𝔖 kind Wit) :=
  fun q t c =>
    match M.clear l q t with
    | none => .abort (q, .stuck l)
    | some v =>
      if (kind l).Admissible 𝔖 v then
        (kind l).real (fun e => ⟨l, e⟩) (fun u => ⟨l, u⟩) (Stop.halt l) (R.rule l) v q t c
      else .abort (q, .stuck l)

/-- The real run of a schedule, on the prover's tape and the verifier's tape. Step `i` reads
entry `i` of each tape. -/
def run : (sch : List L) →
    CoinStage (Pub 𝔖 kind Stmt Hd Pins) (Sec 𝔖 kind Wit)
      (ProverTape 𝔖 kind sch × VerifierTape 𝔖 kind sch) (Halt 𝔖 kind Stmt Hd Pins Why)
      (Pub 𝔖 kind Stmt Hd Pins) (Sec 𝔖 kind Wit)
  | [] => fun q t _ => .done (q, t)
  | l :: r => (step M R l).compTapes (run r)

variable {M R}

/-- A completed real step had defined and admissible clear values `v`. It appended one record `e`
with `Kind.Sent` to the log and its draws to the private state. -/
theorem step_done {l : L} {q q' : Pub 𝔖 kind Stmt Hd Pins} {t t' : Sec 𝔖 kind Wit}
    {c : (kind l).Pad 𝔖 × (kind l).VCoin 𝔖} (h : step M R l q t c = .done (q', t')) :
    ∃ v e, M.clear l q t = some v ∧ (kind l).Admissible 𝔖 v ∧
      (kind l).Sent (R.rule l) q v c e ∧ q' = q.push [⟨l, e⟩] ∧ t' = t.push ⟨l, c.1⟩ := by
  unfold step at h
  cases hv : M.clear l q t with
  | none => simp only [hv] at h; cases h
  | some v =>
    simp only [hv] at h
    by_cases ha : (kind l).Admissible 𝔖 v
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨e, he, hq, ht⟩ := Kind.real_done h
      exact ⟨v, e, rfl, ha, he, hq, ht⟩
    · simp only [ha, ↓reduceIte] at h
      cases h

/-- A completed run kept the context and the witness, and appended the draws of its tape to the
private state. -/
theorem run_done : ∀ (sch : List L) {q q' : Pub 𝔖 kind Stmt Hd Pins} {t t' : Sec 𝔖 kind Wit}
    {s : ProverTape 𝔖 kind sch} {v : VerifierTape 𝔖 kind sch},
    run M R sch q t (s, v) = .done (q', t') →
      q'.reg = q.reg ∧ t'.wit = t.wit ∧ t'.pads = t.pads ++ padsOf 𝔖 kind sch s
  | [], q, q', t, t', s, v, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.done.inj h)
    exact ⟨rfl, rfl, (List.append_nil _).symm⟩
  | l :: r, q, q', t, t', s, v, h => by
    have h' : (step M R l).compTapes (run M R r) q t (s, v) = .done (q', t') := h
    obtain ⟨q₁, t₁, h₁, h₂⟩ := CoinStage.compTapes_done h'
    obtain ⟨v₀, e, -, -, -, rfl, rfl⟩ := step_done h₁
    obtain ⟨hq, hw, hp⟩ := run_done r h₂
    refine ⟨hq, hw, ?_⟩
    rw [hp]
    simp [Priv.push, padsOf]

/-- **The real step is simulated when the prover is ready.** If the clear values of step `l` are
defined and admissible, the public part of the real step has the law of the simulated step. -/
theorem step_hvzk [𝔖.Finite] (M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data)
    (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (ν : Laws 𝔖 HC) (l : L) :
    StageHVZK (fun q t => ∃ v, M.clear l q t = some v ∧ (kind l).Admissible 𝔖 v)
      ((step M R l).law (prodLaw ((kind l).padLaw 𝔖) ((kind l).coinLaw ν.coin)))
      ((simStep R l).law ((kind l).simLaw ν.coin)) (fun _ _ => True) where
  view_eq q t := by
    rintro ⟨v, hv, ha⟩
    have hstep : step M R l q t =
        (kind l).real (fun e => (⟨l, e⟩ : Ev 𝔖 kind)) (fun u => (⟨l, u⟩ : PadEv 𝔖 kind))
          (Stop.halt l) (R.rule l) v q t := by
      funext c
      simp only [step, hv, ha, ↓reduceIte]
    have h := (Kind.real_hvzk (Wit := Wit) ν.coin (kind l) (fun e => (⟨l, e⟩ : Ev 𝔖 kind))
      (fun u => (⟨l, u⟩ : PadEv 𝔖 kind)) (Stop.halt l) (R.rule l) v ha).view_eq q t trivial
    simp only [Stage.view, CoinStage.law] at h ⊢
    rw [hstep]
    exact h
  inv _ _ _ _ _ _ := trivial

/-! ## The honest prover's obligations -/

variable (M R) [𝔖.Finite]

/-- The states that the real run can reach. `Reach M R ν Satisfies sch r q t` says that the run
of the schedule `sch`, from a satisfying witness and a possible header and on possible tapes, has
the public state `q` and the private state `t` when the steps `r` remain. -/
inductive Reach (ν : Laws 𝔖 HC) (Satisfies : Stmt → Wit → Prop) (sch : List L) :
    List L → Pub 𝔖 kind Stmt Hd Pins → Sec 𝔖 kind Wit → Prop
  /-- The states before the first step, for a satisfying witness, a possible header and any
  pins. A header is possible when it comes from header coins in the support of `ν.header`. The
  pins of the ideal game are uniform, so all pins are possible. -/
  | start {x : Stmt} {w : Wit} (hw : Satisfies x w) {hc : HC} (hhc : hc ∈ ν.header.support)
      (pins : Pins) :
      Reach ν Satisfies sch sch (start 𝔖 kind x (R.header x hc) pins) (init 𝔖 kind w)
  /-- One completed step on possible draws and possible coins. -/
  | step {l : L} {r : List L} {q q' : Pub 𝔖 kind Stmt Hd Pins} {t t' : Sec 𝔖 kind Wit}
      {c : (kind l).Pad 𝔖 × (kind l).VCoin 𝔖} (h : Reach ν Satisfies sch (l :: r) q t)
      (hc : c ∈ (prodLaw ((kind l).padLaw 𝔖) ((kind l).coinLaw ν.coin)).support)
      (hdone : ZK.Schedule.step M R l q t c = .done (q', t')) : Reach ν Satisfies sch r q' t'

/-- The deterministic obligations of an honest prover, for a model, a replay and a schedule.
Both are statements about the states of `Reach`, so they concern satisfying witnesses and possible
coins only.

* `ready`: before each step the clear values are defined and admissible. This holds the non-failure
  of the prover's own checks, the bounds of the masked integers, and trace zero.
* `claim`: at the end the committed data satisfy the final claim of the public replay. This holds
  the correctness of every clear update against the verifier's update. -/
structure Honest (ν : Laws 𝔖 HC) (Satisfies : Stmt → Wit → Prop) (sch : List L) : Prop where
  /-- The prover is ready for each step. -/
  ready : ∀ {l : L} {r : List L} {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit},
    Reach M R ν Satisfies sch (l :: r) q t →
      ∃ v, M.clear l q t = some v ∧ (kind l).Admissible 𝔖 v
  /-- The final claim holds for the committed data. -/
  claim : ∀ {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit},
    Reach M R ν Satisfies sch [] q t → R.query q (M.data q.reg.stmt t.wit t.pads) = R.target q

variable {M R} {ν : Laws 𝔖 HC} {Satisfies : Stmt → Wit → Prop} {sch : List L}

/-! ## The schedule is simulated -/

/-- **The rest of a schedule is simulated.** From every reachable state with the steps `r`
remaining, the public part of the real run of `r` has the law of the simulator on `r`, and every
completed run ends in a reachable state. The proof composes `step_hvzk` along the list. -/
theorem run_hvzk (H : Honest M R ν Satisfies sch) : ∀ r : List L,
    StageHVZK (Reach M R ν Satisfies sch r)
      ((run M R r).law (prodLaw (proverLaw 𝔖 kind r) (verifierLaw ν r)))
      ((simulate R r).law (simLaw ν r)) (Reach M R ν Satisfies sch [])
  | [] =>
    { view_eq := fun q t _ => by
        rw [Stage.view, CoinStage.law, PMF.map_comp, SimStage.law]
        exact (PMF.map_const _ (Result.done q)).trans (PMF.map_const _ (Result.done q)).symm
      inv := fun q t hq q' t' hmem => by
        rw [CoinStage.law, PMF.mem_support_map_iff] at hmem
        obtain ⟨c, -, hc⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.done.inj hc)
        exact hq }
  | l :: r =>
    StageHVZK.compTapes
      (((step_hvzk M R ν l).mono (fun _ _ hq => H.ready hq) fun _ _ _ => trivial).of_done
        fun _ _ hq _ hc _ _ hdone => Reach.step hq hc hdone)
      (run_hvzk H r)

variable (M R ν sch)

/-- The laws of the coins of a schedule: the header coins, the prover's tape, the verifier's tape
and the simulator's tape. -/
noncomputable def tapes :
    Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch) :=
  ⟨ν.header, proverLaw 𝔖 kind sch, verifierLaw ν sch, simLaw ν sch⟩

omit [𝔖.Finite] in
/-- The prefix game of a schedule. The real prefix is `run` from the empty log, and the simulated
prefix is `simulate`. The committed data are `M.data` of the draws on the prover's tape, which
exists before the header and the pins. -/
def game : PrefixGame 𝔖.B Stmt Wit HC Hd Pins (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch)
    (SimTape 𝔖 kind sch) (Halt 𝔖 kind Stmt Hd Pins Why) (Pub 𝔖 kind Stmt Hd Pins) Data :=
  PrefixGame.ofStage R.header (start 𝔖 kind) (fun _ w => init 𝔖 kind w) R.query R.target
    (run M R sch) (simulate R sch) fun x w s => M.data x w (padsOf 𝔖 kind sch s)

variable {M R ν sch}

/-- **The prefix is simulated at every possible header.** Under `Honest`, for header coins `hc` in
the support of `ν.header` and any pins, the real prefix averaged over both tapes has the law of
the simulated prefix. -/
theorem prefix_eq (H : Honest M R ν Satisfies sch) {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {hc : HC} (hhc : hc ∈ ν.header.support) (pins : Pins) :
    ((tapes ν sch).prover.bind fun s => (tapes ν sch).verifier.map
        ((game M R sch).real x w (R.header x hc) pins s)) =
      (tapes ν sch).sim.map ((game M R sch).sim x (R.header x hc) pins) := by
  have hview := (run_hvzk H sch).view_eq _ _ (Reach.start hw hhc pins)
  rw [Stage.view, CoinStage.law, PMF.map_comp, prodLaw_map] at hview
  exact hview

/-- **The final claim holds at every possible header.** Under `Honest`, on a completed real prefix
from a possible header and on possible tapes, the committed data satisfy the claim of the public
replay. -/
theorem claim_eq (H : Honest M R ν Satisfies sch) {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {hc : HC} (hhc : hc ∈ ν.header.support) (pins : Pins) {s : ProverTape 𝔖 kind sch}
    (hs : s ∈ (tapes ν sch).prover.support) {v : VerifierTape 𝔖 kind sch}
    (hv : v ∈ (tapes ν sch).verifier.support) {pub : Pub 𝔖 kind Stmt Hd Pins}
    (hpub : (game M R sch).real x w (R.header x hc) pins s v = .done pub) :
    (game M R sch).query pub ((game M R sch).data x w s) = (game M R sch).target pub := by
  simp only [game, PrefixGame.ofStage] at hpub ⊢
  cases hr : run M R sch (start 𝔖 kind x (R.header x hc) pins) (init 𝔖 kind w) (s, v) with
  | abort e => simp [hr] at hpub
  | done y =>
    rw [hr, Result.map_done, Result.done.injEq] at hpub
    subst hpub
    have hreach := (run_hvzk H sch).inv _ _ (Reach.start hw hhc pins) y.1 y.2 (by
      rw [CoinStage.law, PMF.mem_support_map_iff]
      exact ⟨(s, v), mem_support_prodLaw.mpr ⟨hs, hv⟩, hr⟩)
    obtain ⟨hq, hwit, hp⟩ := run_done sch hr
    have hclaim := H.claim hreach
    rw [hq, hwit, hp] at hclaim
    exact hclaim

/-- **The prefix of a schedule is simulated.** Under `Honest`, and when every header is possible
(`hall`), the prefix game of the schedule satisfies `PrefixGame.Simulated`. `Simulated` speaks of
every header, and `Honest` of the possible ones, which is why `hall` is needed. The theorems of the
opening layer take `Simulated`. -/
theorem simulated (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd) :
    (game M R sch).Simulated (tapes ν sch) Satisfies where
  prefix_eq x w hw hd pins := by
    obtain ⟨hc, hhc, rfl⟩ := hall x hd
    exact prefix_eq H hw hhc pins
  claim x w hw hd pins s hs v hv pub hpub := by
    obtain ⟨hc, hhc, rfl⟩ := hall x hd
    exact claim_eq H hw hhc pins hs hv hpub

end Run

/-! ## Clear values that are zero -/

section Zero

variable (𝔖 : Sorts Φ Γ)

/-- Clear values that are all zero. -/
def Kind.zero : (k : Kind Φ Γ) → k.Clear 𝔖
  | .coins _ => ()
  | .free _ _ => ()
  | .mask φ n _ => (0 : Fin n → 𝔖.El φ)
  | .xor n _ _ => (0 : Fin n → ℕ)
  | .triple φ _ => ((0, 0) : 𝔖.El φ × 𝔖.El φ)
  | .trace n _ _ => (0 : Fin n → 𝔖.B)

end Zero

end PQZcash.Hinoki.ZK.Schedule
