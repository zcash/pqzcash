module

public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.ZK.Blake2sOpenLayout

@[expose] public section

/-!
# A transcript layout with several chains, as in the Rust

`blake2sFormat₃` asks every round of an attempt in one transcript under one context. The Rust has
five transcripts, each `Blake2sTranscript::with_domain` of its own label (`transcript/mod.rs:31-37`,
`suite::domain`). This file gives the layouts of `Blake2sOpenLayout.lean` whose queries follow a
rule. `WorkChains.lean` builds a layout with several chains from them.

## The five chains of the Rust, in the order of the prover

The first tree is committed before any chain exists (`proof/prover.rs:59`, `pcs/mod.rs:267`).
The labels are those of common `2b8f971e4` (`pcs/mod.rs:35-36`, `pcs/beep/mod.rs:43-44`). The
line numbers of this list are those of the earlier revision at which it was read.

1. witness binding, "Halo2 BEEP witness binding v2" (`pcs/beep/mod.rs:251`, run at
   `proof/prover.rs:62` through `pcs/mod.rs:285`, `pcs/beep/mod.rs:267-268`): absorbs the first
   root (`:244`), the policy frame (`:245`), the number of data words (`:246`) and the masking
   seed (`:247`), then samples the binding points (`:253`). This is the order of upstream
   `main`. In the precomputed order (proposed, on a local branch of the Rust) the state after
   the items that the key fixes is computed at keygen, and a proof absorbs the root and then the
   seed into a copy of it. For a seeded key these items are the frame, a mask layout version,
   the pad count and the number of data words. For placement S′ the layout version is that of
   S′'s own rule, the pad item is the region, `128 R` words, the occupied words follow the
   number of data words, and a proof absorbs the root alone, since an S′ key has no masking seed.
2. circuit, "Halo2 BitZ circuit proof v1" (`transcript/mod.rs:32`, built at
   `proof/mod.rs:196-211`): absorbs the statement (`:198-206`), the first root (`:207`), the
   frame and a tag (`:208-209`) and the binding evaluations (`:210`). On that local branch an S′ key
   absorbs its occupied words, as 8 bytes, right after the frame, here and in the exchange of
   chains 3 and 4; a seeded key absorbs the frame alone. It ends by sampling a context of 32
   bytes (`proof/prover.rs:99-100`).
3. reduction, "Halo2 BitZ reduction v2" (`pcs/mod.rs:33`, `:360`), through `exchange`
   (`pcs/mod.rs:333-345`): absorbs that context (`:335`), the first root (`:336`), the binding
   (`:337`), frames and tags (`:338-344`).
4. ring switch, "Halo2 BitZ ring switch v2" (`pcs/mod.rs:373`), through the same `exchange`:
   the same context, the first root, the binding, frames and tags, then the bytes of the
   reduction proof (`:374`). It ends by sampling a second context of 32 bytes (`:393`,
   `:589-593`).
5. opening, "Halo2 BEEP opening v2" (`pcs/beep/mod.rs:574`): absorbs the first root, the frame,
   the number of data words and the masking seed (`:764`, `:244-247`), the binding evaluations
   (`:765`), the second context (`:766`), the weights (`:767`) and the target (`:768`). The second
   root (`:885`), the first opening (`:918-926`) and all later rounds are in this chain.
   In the precomputed order its first items are those of chain 1 in that order: the items that
   the key fixes, the root, and for a seeded key the seed.

So every chain absorbs the first root, at a place that its context, the key and the public
statement fix: in chains 1 and 5 first in the order of upstream `main` and after the items that
the key fixes in the precomputed order, after one context of 32 bytes in chains 3 and 4, after
the statement in chain 2. A later chain is bound to an earlier one by a sampled context
(2 → 3, 2 → 4, 4 → 5), by the binding evaluations (1 → 2, 3, 4, 5) and by the bytes of the reduction
proof (3 → 4). The opening recomputes the binding points (`pcs/beep/mod.rs:769`): these are the
queries of chain 1 again, so they add no entry to the cache, and the layout has them once. This
holds in both orders, since in the precomputed order the opening clones the same binding state.

Hashing a copy of a precomputed BLAKE2s state is hashing the concatenation, so in the
random-oracle model the two orders of chains 1 and 5 differ only in the order of the absorbed
items. `rustWorkChains` (`WorkChainsShape.lean`) takes the items before the root in these two
chains as its parameter `head`: `[]` for the order of upstream `main`.

## The layout

* `Rules₃`, `Rules₃.layout`, `rulesProver₃`: a layout that is given by the query of each round
  as a function of the messages and blocks before it, and the prover of its format for given
  columns, messages and positions. Every prover of this form satisfies the laws of `FSProver₃`.

## What is not covered

* A round still absorbs one framed message and samples one block. The number of bytes that
  enter the steps is `len`, but how the model reads coins from a block is not fixed here, and
  the `positions` loop of the Rust (`pcs/beep/mod.rs:687-693`) is not a chain of this layout.
* A sample of a layout by rules is one query, whose answer is the block. The squeeze of the
  Rust is three kinds of calls (`Transcript.squeeze`): the layouts with searches of
  `WorkChains.lean` have them, as rounds of a step `WStep.coin 2`.
* No proof-of-work query (`OpenWork.lean` has what is proved for them).
* That the rules of a layout hold the bytes that the Rust absorbs (statement, frames, tags,
  binding evaluations, weights, target) is not proved against an encoding of the Recovery proof.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## Queries that are given by a rule -/

/-- The queries of the rounds with the messages `ms` and the blocks `bs`, after the messages
`mp` and the blocks `bp`: the query of a round is `q` of all messages up to its own and of all
blocks before it. -/
def ruleInputs {T : Type} (q : List (List UInt8) → List Block → T) :
    List (List UInt8) → List Block → List (List UInt8) → List Block → List T
  | mp, bp, a :: ms, b :: bs => q (mp ++ [a]) bp :: ruleInputs q (mp ++ [a]) (bp ++ [b]) ms bs
  | _, _, _, _ => []

/-- The messages of a prover for one more block. -/
theorem msgsFrom_snoc (msg : List Block → List UInt8) (pre tail : List Block) (b : Block) :
    msgsFrom msg pre (tail ++ [b]) = msgsFrom msg pre tail ++ [msg (pre ++ tail)] := by
  induction tail generalizing pre with
  | nil => simp [msgsFrom]
  | cons c tail ih => simp [msgsFrom, ih, List.append_assoc]

/-- A message of a prover is its message after some blocks. -/
theorem mem_msgsFrom {msg : List Block → List UInt8} {a : List UInt8} :
    ∀ {pre tail : List Block}, a ∈ msgsFrom msg pre tail → ∃ bs, a = msg bs
  | _, [], h => by simp [msgsFrom] at h
  | pre, b :: tail, h => by
    rw [msgsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨pre, rfl⟩
    · exact mem_msgsFrom h

/-- The queries by a rule of the messages and blocks of a prover are a chain: the query after
the blocks `bs` is the rule on the messages up to the one after `bs`. -/
theorem ruleInputs_msgsFrom {T : Type} (q : List (List UInt8) → List Block → T)
    (msg : List Block → List UInt8) (pre tail : List Block) :
    ruleInputs q (msgsFrom msg [] pre) pre (msgsFrom msg pre tail) tail =
      chainInputs (fun bs => q (msgsFrom msg [] bs ++ [msg bs]) bs) pre tail := by
  induction tail generalizing pre with
  | nil => simp [msgsFrom, ruleInputs, chainInputs]
  | cons b tail ih =>
    rw [msgsFrom, ruleInputs, chainInputs, ← ih (pre ++ [b]), msgsFrom_snoc, List.nil_append]

/-- A transcript layout that is given by rules: the query of a round as a function of the
roots, the messages up to the one of the round, and the blocks before the round. The rules of
the second stage also read the messages and blocks of the first, and the rules of the third
the first opening and the messages and blocks of the first two stages. -/
structure Rules₃ where
  /-- The query of a round before the second commitment. -/
  q₁ : Digest → List (List UInt8) → List Block → Context × List UInt8
  /-- The query of a round between the second commitment and the first opening. -/
  q₂ : Digest → Digest → List (List UInt8) → List Block → List (List UInt8) → List Block →
    Context × List UInt8
  /-- The query of a round after the first opening. -/
  q₃ : Digest → Digest → Merkle.Opening → List (List UInt8) → List Block → List (List UInt8) →
    List Block → List (List UInt8) → List Block → Context × List UInt8

/-- The layout of rules: the queries of a view are the rules on the prefixes of its messages
and blocks. -/
def Rules₃.layout (R : Rules₃) (h₁ h₂ : ℕ) : Layout₃ h₁ h₂ where
  inputs₁ r₁ v := ruleInputs (R.q₁ r₁) [] [] v.msgs₁ v.coins₁
  inputs₂ r₁ r₂ v := ruleInputs (R.q₂ r₁ r₂ v.msgs₁ v.coins₁) [] [] v.msgs₂ v.coins₂
  inputs₃ r₁ r₂ o v :=
    ruleInputs (R.q₃ r₁ r₂ o v.msgs₁ v.coins₁ v.msgs₂ v.coins₂) [] [] v.msgs₃ v.coins₃

/-- **A prover in the format of a layout by rules.** It is `blake2sProver₃` with the queries of
the rules: the same columns, messages, positions and view. `Ω` is its private state. -/
def rulesProver₃ (R : Rules₃) (h₁ h₂ : ℕ)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    {Ω : Type} (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
    (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (msg₁ : Ω → List Block → List UInt8)
    (msg₂ : Ω → List Block → List Block → List UInt8)
    (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
    (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
    (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂))) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) Ω where
  rows₁ := rows₁
  rows₂ := rows₂
  next₁ ω r₁ (bs : List Block) := R.q₁ r₁ (msgsFrom (msg₁ ω) [] bs ++ [msg₁ ω bs]) bs
  next₂ ω r₁ r₂ (b₁ bs : List Block) :=
    R.q₂ r₁ r₂ (msgsFrom (msg₁ ω) [] b₁) b₁ (msgsFrom (msg₂ ω b₁) [] bs ++ [msg₂ ω b₁ bs]) bs
  next₃ ω t₁ t₂ σ (b₁ b₂ bs : List Block) :=
    R.q₃ (treeRoot t₁) (treeRoot t₂)
      (firstOpening paths₁ t₁ (opened₁ ω b₁ b₂)
        (fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j) σ)
      (msgsFrom (msg₁ ω) [] b₁) b₁ (msgsFrom (msg₂ ω b₁) [] b₂) b₂
      (msgsFrom (msg₃ ω b₁ b₂) [] bs ++ [msg₃ ω b₁ b₂ bs]) bs
  view ω (b₁ b₂ b₃ : List Block) :=
    { msgs₁ := msgsFrom (msg₁ ω) [] b₁
      coins₁ := b₁
      msgs₂ := msgsFrom (msg₂ ω b₁) [] b₂
      coins₂ := b₂
      opened := opened ω b₁ b₂ b₃
      rows := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j
      opened₁ := opened₁ ω b₁ b₂
      rows₁ := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j
      msgs₃ := msgsFrom (msg₃ ω b₁ b₂) [] b₃
      coins₃ := b₃ }
  coins₁_view _ _ _ _ := rfl
  coins₂_view _ _ _ _ := rfl
  coins₃_view _ _ _ _ := rfl
  inputs₁_view ω r₁ (b₁ _ _ : List Block) := ruleInputs_msgsFrom (R.q₁ r₁) (msg₁ ω) [] b₁
  inputs₂_view ω r₁ r₂ (b₁ b₂ _ : List Block) :=
    ruleInputs_msgsFrom (R.q₂ r₁ r₂ (msgsFrom (msg₁ ω) [] b₁) b₁) (msg₂ ω b₁) [] b₂
  inputs₃_view ω t₁ t₂ σ (b₁ b₂ b₃ : List Block) :=
    ruleInputs_msgsFrom
      (R.q₃ (treeRoot t₁) (treeRoot t₂)
        (firstOpening paths₁ t₁ (opened₁ ω b₁ b₂)
          (fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j) σ)
        (msgsFrom (msg₁ ω) [] b₁) b₁ (msgsFrom (msg₂ ω b₁) [] b₂) b₂) (msg₃ ω b₁ b₂) [] b₃
  opened₁_view _ _ _ _ := rfl
  openedRow₁_view _ _ _ _ _ _ := rfl
  openedRow_view _ _ _ _ _ _ := rfl

/-! ## Steps, their payloads and their samples -/

/-- The steps of absorbed messages. -/
def absorbs (xs : List (List UInt8)) : List Transcript.Entry := xs.map .absorbed

/-- Every payload of a list of steps is shorter than `2 ^ 64` bytes. -/
def Short (H : List Transcript.Entry) : Prop := ∀ e ∈ H, e.payload.length < 2 ^ 64

/-- The steps of two lists are short if those of each are. -/
theorem Short.append {H H' : List Transcript.Entry} (h : Short H) (h' : Short H') :
    Short (H ++ H') := fun e he => (List.mem_append.mp he).elim (h e) (h' e)

/-- One more step in front. -/
theorem Short.cons {e : Transcript.Entry} {H : List Transcript.Entry}
    (he : e.payload.length < 2 ^ 64) (h : Short H) : Short (e :: H) := fun e' he' =>
  (List.mem_cons.mp he').elim (fun h' => h' ▸ he) (h e')

/-- Absorbed messages are short steps if the messages are short. -/
theorem short_absorbs {xs : List (List UInt8)} (h : ∀ x ∈ xs, x.length < 2 ^ 64) :
    Short (absorbs xs) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact h x hx

/-- An absorbed digest is a short step. -/
theorem short_digest (r : Digest) :
    (Transcript.Entry.absorbed r.toList).payload.length < 2 ^ 64 := by
  simp [Transcript.Entry.payload]

/-- The digest at the place of an absorbed message of 32 bytes that starts `off` bytes into the
bytes of a transcript: the 32 bytes after the tag and the length. -/
def rootAt (off : ℕ) (bytes : List UInt8) : Digest :=
  Vector.ofFn fun i : Fin 32 => (bytes.drop (off + 9)).getD i 0

/-- **A sample query holds the digest that its transcript absorbed after the steps `A`**, at the
offset of the bytes of `A`. -/
theorem rootAt_sampleQuery (k : Context) (A H : List Transcript.Entry) (r : Digest) (n : ℕ) :
    rootAt (Transcript.encode A).length
      ((⟨k, A ++ .absorbed r.toList :: H⟩ : Transcript).sampleQuery n).2 = r := by
  have e : ((⟨k, A ++ .absorbed r.toList :: H⟩ : Transcript).sampleQuery n).2 =
      Transcript.encode A ++ ((0 :: DelimitedCodec.encodeU64 r.toList.length) ++
        (r.toList ++ (Transcript.encode H ++ Transcript.samplePrefix n))) := by
    simp [Transcript.sampleQuery, Transcript.encode, Transcript.Entry.bytes,
      Transcript.Entry.tag, Transcript.Entry.payload]
  have hd : (Transcript.encode A ++ ((0 :: DelimitedCodec.encodeU64 r.toList.length) ++
      (r.toList ++ (Transcript.encode H ++ Transcript.samplePrefix n)))).drop
        ((Transcript.encode A).length + 9) =
      r.toList ++ (Transcript.encode H ++ Transcript.samplePrefix n) := by
    rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]
    exact List.drop_left' (l₁ := 0 :: DelimitedCodec.encodeU64 r.toList.length) (by simp)
  rw [e, rootAt, hd]
  refine Vector.ext fun i hi => ?_
  rw [Vector.getElem_ofFn, List.getD_append _ _ _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-! ## The five chains of the Rust -/

/-- The context of 32 bytes that a chain samples in its last round and a later chain absorbs:
the 32 bytes of the last block of `bs`. Without a block it is 32 zero bytes. -/
def linkContext (bs : List Block) : List UInt8 :=
  (bs.getLast?.map fun b : Block => b.toList.take 32).getD (List.replicate 32 0)

/-- A sampled context has 32 bytes. -/
theorem length_linkContext (bs : List Block) : (linkContext bs).length = 32 := by
  rw [linkContext]
  cases bs.getLast? <;> simp

end PQZcash.Hinoki.ZK
