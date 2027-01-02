module

public import PQZcash.Hinoki.ZK.WorkChainsShape
public import PQZcash.Hinoki.ZK.Blake2sPlainOpen

@[expose] public section

/-!
# A layout with several chains whose first opening has no salts

`WorkChainsShape.lean` has the rules `WorkChainLayout.rules` of a layout with several chains
and searches: the third stage starts after `openingEntries` of the first opening, which ends
with the salts of its columns. In Hinoki the first tree has no salts, and the transcript absorbs the
fields of the opened columns and then the siblings (`plainOpeningEntries`).

## Results

* `WorkChainLayout.q₃E`: the query of a round of the third stage after any steps `E` of the
  first opening. `L.q₃ r₁ r₂ o` is `L.q₃E r₁ r₂ (openingEntries o)` (`q₃_eq_q₃E`).
* `WorkChainLayout.plainRules`: the rules of the layout with the first opening absorbed without
  salts, `plainOpeningEntries` of `Merkle.Opening.toPlain`.
* `WorkChainLayout.openShape_plain`, `openShape_plain_weave`: the shape `OpenShape` of a prover
  in these rules, as `openShape` and `openShape_weave` for `rules`. The proofs are those of
  `WorkChainsShape.lean`; they read of the steps of the opening only that they are short.

## For any entries of the first opening

A declaration of this file with `Enc` in its name is the declaration of the name without it for any
entries `enc` that the first opening adds to the transcript, a function of the opening without its
salts (`WorkChainLayout.plainRulesEnc`). The declaration without `Enc` is the case
`plainOpeningEntries`, one string for each field element and each sibling; a theorem without `Enc`
is proved from the general one, and its statement is as it was. The Rust absorbs the opened rows as
one string and the siblings as one, which is `rustOpeningEntries`. The general forms claim what the
others claim and no more: nothing says which entries the prover of the Rust absorbs, no lemma
relates two choices of entries, and at `rustOpeningEntries` the other listed differences from the
transcript of the Rust stay. Only the statements of the key switch authorization in the order of the
Rust, and the generic statements under them, have this form.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

namespace WorkChainLayout

variable (L : WorkChainLayout)

/-- The steps of the last chain after its header and before the rounds of the third stage,
when the first opening adds the steps `E`. -/
def tail₃E (r₂ : Digest) (E : List Transcript.Entry) (ms₁ : List (List UInt8))
    (bs₁ : List Block) (ms₂ : List (List UInt8)) (bs₂ : List Block) : List Transcript.Entry :=
  L.steps₁ L.last ms₁ bs₁ ++ .absorbed r₂.toList :: (L.steps₂ ms₂ bs₂ ++ E)

/-- The query of a round of the third stage: in the last chain, after the steps `E` of the
first opening. -/
def q₃E (r₁ r₂ : Digest) (E : List Transcript.Entry) (ms₁ : List (List UInt8))
    (bs₁ : List Block) (ms₂ : List (List UInt8)) (bs₂ : List Block) (ms : List (List UInt8))
    (bs : List Block) : Context × List UInt8 :=
  L.st₃.queryC L.frame₃ L.circL (fun _ => true) L.last
    (absorbs (L.pre₁ L.last ms₁ bs₁) ++
      .absorbed r₁.toList ::
        (absorbs (L.post₁ L.last ms₁ bs₁) ++ L.tail₃E r₂ E ms₁ bs₁ ms₂ bs₂)) ms bs

/-- The query of a round of the third stage of `rules` is `q₃E` at the steps `openingEntries`
of the first opening: `q₃E` generalizes the query of `rules`, and `plainRules` is its other
instance. -/
theorem q₃_eq_q₃E (r₁ r₂ : Digest) (o : Merkle.Opening) :
    L.q₃ r₁ r₂ o = L.q₃E r₁ r₂ (openingEntries o) :=
  rfl

/-- **The rules of a layout with several chains, with the first opening without salts.** The
first two stages are those of `rules`. A round of the third stage is after the fields of the
opened columns of the first tree and the siblings of their paths, `plainOpeningEntries`, and reads
of the opening only its positions, columns and siblings. -/
def plainRules : Rules₃ where
  q₁ := L.q₁
  q₂ := L.q₂
  q₃ r₁ r₂ o := L.q₃E r₁ r₂ (plainOpeningEntries o.toPlain)

/-- **The rules of a layout with several chains, for any entries of the first opening.** The
first two stages are those of `rules`. A round of the third stage is after the entries `enc` of
the first opening without its salts, whatever `enc` is. `plainRules` is the case
`plainOpeningEntries` (`plainRulesEnc_plainOpeningEntries`), `rustOpeningEntries` gives the
framing of the Rust before #1511, and `rustRowsOpeningEntries` that of the Rust at `2e9acf38a`.
The definition claims nothing. -/
def plainRulesEnc (enc : PlainOpening → List Transcript.Entry) : Rules₃ where
  q₁ := L.q₁
  q₂ := L.q₂
  q₃ r₁ r₂ o := L.q₃E r₁ r₂ (enc o.toPlain)

/-- `plainRules` is `plainRulesEnc` at `plainOpeningEntries`, by definition. -/
theorem plainRulesEnc_plainOpeningEntries :
    L.plainRulesEnc plainOpeningEntries = L.plainRules :=
  rfl

variable {L}

/-- The header of the last chain up to the steps `E` of the first opening has short steps, when
the messages of the first two stages and the steps `E` are short. `short_base₃` for any steps of
the opening. -/
theorem short_base₃E (hL : L.Valid) (r₁ r₂ : Digest) {E : List Transcript.Entry}
    (hE : Short E) {ms₁ ms₂ : List (List UInt8)} (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64)
    (hms₂ : ∀ a ∈ ms₂, a.length < 2 ^ 64) (bs₁ bs₂ : List Block) :
    Short (absorbs (L.pre₁ L.last ms₁ bs₁) ++
      .absorbed r₁.toList ::
        (absorbs (L.post₁ L.last ms₁ bs₁) ++ L.tail₃E r₂ E ms₁ bs₁ ms₂ bs₂)) :=
  (short_absorbs (hL.pre_lt _ _ _)).append (Short.cons (short_digest r₁)
    ((short_absorbs (hL.post_lt _ _ _)).append
      ((short_crunH (short_frameAt hL.frame₁_lt _ hms₁ _) hL.st₁.len_lt _ _).append
        (Short.cons (short_digest r₂)
        ((short_crunH (short_frameAt hL.frame₂_lt _ hms₂ _) hL.st₂.len_lt _ _).append hE)))))

/-- A main round of the third stage queries in the context of the last chain. `q₁_ne_q₃E`
uses it to separate a round of the first stage in another chain. -/
theorem q₃E_fst (r₁ r₂ : Digest) (E : List Transcript.Entry) (ms₁ : List (List UInt8))
    (bs₁ : List Block) (ms₂ : List (List UInt8)) (bs₂ : List Block) (ms : List (List UInt8))
    {bs : List Block} (hs : L.seed₃ bs = none) :
    (L.q₃E r₁ r₂ E ms₁ bs₁ ms₂ bs₂ ms bs).1 = L.last :=
  WStage.queryC_fst _ _ _ hs

/-- **Two main rounds of the third stage of a run have different queries**, after any short
steps of the first opening. -/
theorem q₃E_sep (hL : L.Valid) (r₁ r₂ : Digest) {E : List Transcript.Entry} (hE : Short E)
    {ms₁ ms₂ : List (List UInt8)} (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64)
    (hms₂ : ∀ a ∈ ms₂, a.length < 2 ^ 64) (bs₁ bs₂ : List Block)
    {msg : List Block → List UInt8} (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) {b : List Block}
    {i j : ℕ} (hij : i < j) (hj : j < b.length)
    (hi : (wrun L.st₃.steps (b.take i)).stopped = false)
    (hj' : (wrun L.st₃.steps (b.take j)).stopped = false) (hsi : L.seed₃ (b.take i) = none)
    (hsj : L.seed₃ (b.take j) = none) :
    L.q₃E r₁ r₂ E ms₁ bs₁ ms₂ bs₂ (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i) ≠
      L.q₃E r₁ r₂ E ms₁ bs₁ ms₂ bs₂ (msgsFrom msg [] (b.take j) ++ [msg (b.take j)])
        (b.take j) := by
  unfold q₃E
  rw [WStage.queryC_take _ _ msg (by omega) hsi, WStage.queryC_take _ _ msg hj hsj]
  exact WStage.mainQuery_take_ne hL.st₃ gateMono_true
    (short_frameAt hL.frame₃_lt _ (short_msgsFrom hmsg b) _)
    (short_base₃E hL r₁ r₂ hE hms₁ hms₂ bs₁ bs₂) hij hj.le hi
    hsi rfl (WState.dead_of_stopped hj')
    (WStage.search_of_seedC_none hsj) _ _ _ _

/-- **A main round of the first stage and one of the third have different queries**, after any
short steps of the first opening. -/
theorem q₁_ne_q₃E (hL : L.Valid) {msg₁ : List Block → List UInt8}
    (hmsg₁ : ∀ bs, (msg₁ bs).length < 2 ^ 64) (r r₁ r₂ : Digest) {E : List Transcript.Entry}
    (hE : Short E) {b₁ : List Block} {i : ℕ} (hi : i < b₁.length)
    (hsti : (wrun L.st₁.steps (b₁.take i)).stopped = false) (hsi : L.seed₁ (b₁.take i) = none)
    {ms₂ ms : List (List UInt8)} (hms₂ : ∀ a ∈ ms₂, a.length < 2 ^ 64)
    (hms : ∀ a ∈ ms, a.length < 2 ^ 64) (bs₂ : List Block) {bs : List Block}
    (hs : L.seed₃ bs = none) :
    L.q₁ r (msgsFrom msg₁ [] (b₁.take i) ++ [msg₁ (b₁.take i)]) (b₁.take i) ≠
      L.q₃E r₁ r₂ E (msgsFrom msg₁ [] b₁) b₁ ms₂ bs₂ ms bs := by
  by_cases hk : L.chainAt (b₁.take i) = L.last
  · rw [q₁_take hL msg₁ r hi hk hsi, q₃E, WStage.queryC_main _ _ _ hs]
    refine mainQuery_ne
      ((short_base₁ hL _ r _ _).append
        (short_chashed (short_frameAt hL.frame₁_lt _ (short_msgsFrom hmsg₁ b₁) _) hL.st₁.len_lt
          _ _))
      ((short_base₃E hL r₁ r₂ hE (short_msgsFrom hmsg₁ b₁) hms₂ b₁ bs₂).append
        (short_chashed (short_frameAt hL.frame₃_lt _ hms _) hL.st₃.len_lt _ _))
      (WStage.sampleLen_lt hL.st₁ _) (WStage.sampleLen_ne hL.st₁ _)
      (WStage.sampleLen_lt hL.st₃ _) (WStage.sampleLen_ne hL.st₃ _) ?_
    have := chashed_take_le (len := L.st₁.len) (blk := L.st₁.blk)
      (circ := L.circ₁) (L.gate_mono L.last)
      (frameAt L.frame₁ L.st₁.steps (msgsFrom msg₁ [] b₁) b₁) hi hsti
      (WStage.search_of_seedC_none hsi) (WStage.contDue_of_seedC_none hsi)
      (by rw [← hk]; exact gate_chainAt hL _)
    simp only [tail₃E, steps₁, List.length_append, List.length_cons]
    omega
  · intro e
    have h := congrArg Prod.fst e
    rw [q₁_fst _ _ hsi, q₃E_fst _ _ _ _ _ _ _ _ hs] at h
    exact hk h

/-- **A main round of the second stage and one of the third have different queries**, if the
second stage did not end at a cap or in a search, after any short steps of the first
opening. -/
theorem q₂_ne_q₃E (hL : L.Valid) (r₁ r₂ r₁' r₂' : Digest) {E : List Transcript.Entry}
    (hE : Short E) {ms₁ : List (List UInt8)} (hms₁ : ∀ a ∈ ms₁, a.length < 2 ^ 64)
    (bs₁ : List Block) {msg₂ : List Block → List UInt8}
    (hmsg₂ : ∀ bs, (msg₂ bs).length < 2 ^ 64) {b₂ : List Block} {i : ℕ} (hi : i < b₂.length)
    (hsti : (wrun L.st₂.steps (b₂.take i)).stopped = false) (hsi : L.seed₂ (b₂.take i) = none)
    (hd : (wrun L.st₂.steps b₂).dead = false) (hn : (wrun L.st₂.steps b₂).search = none)
    {ms : List (List UInt8)} (hms : ∀ a ∈ ms, a.length < 2 ^ 64) {bs : List Block}
    (hs : L.seed₃ bs = none) :
    L.q₂ r₁ r₂ ms₁ bs₁ (msgsFrom msg₂ [] (b₂.take i) ++ [msg₂ (b₂.take i)]) (b₂.take i) ≠
      L.q₃E r₁' r₂' E ms₁ bs₁ (msgsFrom msg₂ [] b₂) b₂ ms bs := by
  rw [q₂, WStage.queryC_take _ _ msg₂ hi hsi, q₃E, WStage.queryC_main _ _ _ hs]
  refine mainQuery_ne
    ((short_base₂ hL r₁ r₂ hms₁ bs₁).append
      (short_chashed (short_frameAt hL.frame₂_lt _ (short_msgsFrom hmsg₂ b₂) _) hL.st₂.len_lt _ _))
    ((short_base₃E hL r₁' r₂' hE hms₁ (short_msgsFrom hmsg₂ b₂) bs₁ b₂).append
      (short_chashed (short_frameAt hL.frame₃_lt _ hms _) hL.st₃.len_lt _ _))
    (WStage.sampleLen_lt hL.st₂ _) (WStage.sampleLen_ne hL.st₂ _)
    (WStage.sampleLen_lt hL.st₃ _) (WStage.sampleLen_ne hL.st₃ _) ?_
  have := chashed_take_lt_run (len := L.st₂.len) (blk := L.st₂.blk)
    (circ := L.circL) gateMono_true (frameAt L.frame₂ L.st₂.steps (msgsFrom msg₂ [] b₂) b₂) hi
    hsti
    (WStage.search_of_seedC_none hsi) (WStage.contDue_of_seedC_none hsi) rfl hd hn
  simp only [tail₂, tail₃E, steps₂, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ### The shape -/

section Shape

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {h₁ h₂ : ℕ} {Ω : Type}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- The steps of an opening without salts are short: the hypothesis `Short E` of `q₃E_sep`,
`q₁_ne_q₃E` and `q₂_ne_q₃E` in `openShape_plain`. -/
theorem short_plainOpeningEntries (o : PlainOpening) : Short (plainOpeningEntries o) :=
  plainOpeningEntries_valid o

/-- The two strings of the first opening in the framing of the Rust before #1511 are short: the
hypothesis `henc` of the statements for any entries, at `rustOpeningEntries`. -/
theorem short_rustOpeningEntries (o : PlainOpening) : Short (rustOpeningEntries o) :=
  rustOpeningEntries_valid o

/-- The one string of the first opening in the framing of the Rust after upstream #1511 is
short: the hypothesis `henc` of the statements for any entries, at `rustRowsOpeningEntries`. -/
theorem short_rustRowsOpeningEntries (o : PlainOpening) : Short (rustRowsOpeningEntries o) :=
  rustRowsOpeningEntries_valid o

include henc in
/-- **A prover in the rules for any entries of the first opening has the shape `OpenShape`**,
on the hypotheses of `openShape`: `openShape` with `plainRulesEnc enc` for `rules`.

This is the statement of `openShape_plain` for any entries `enc` that the first opening adds to the
transcript: a function of the opening without its salts whose strings are short (`henc`).
`openShape_plain` is the case `plainOpeningEntries`, one string for each field element and each
sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the opened rows as one string
and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is that of the Rust at
`2e9acf38a`. The statement says nothing of which entries the prover of the Rust absorbs. -/
theorem openShape_plainEnc (hL : L.Valid) (S : OpenRules Ω Block)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64)
    (hstop₁ : ∀ ω bs, S.stop₁ ω bs = false →
      (wrun L.st₁.steps bs).stopped = false ∧ bs.length < UInt64.size)
    (hstop₂ : ∀ ω b₁ bs, S.stop₂ ω b₁ bs = false →
      (wrun L.st₂.steps bs).stopped = false ∧ bs.length < UInt64.size)
    (hstop₃ : ∀ ω b₁ b₂ bs, S.stop₃ ω b₁ b₂ bs = false →
      ((wrun L.st₃.steps bs).stopped = false ∧ bs.length < UInt64.size) ∧
        (wrun L.st₂.steps b₂).dead = false ∧ (wrun L.st₂.steps b₂).search = none) :
    OpenShape
      (rulesProver₃ (L.plainRulesEnc enc) h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
          opened)
      S L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) where
  winp_seed _ _ _ _ h := seedQuery_seed h
  winp_index _ _ _ hk hk' h := seedQuery_index hk hk' h
  main₁ _ r₁ _ _ hs := rootOf_queryC hL _ _ _ (hL.chain_ne _) _ _ _ r₁ _ hs
  work₁ ω _ bs _ _ hst hs :=
    WStage.queryC_work hL.st₁ _ _ _ (hstop₁ ω bs hst).1 (hstop₁ ω bs hst).2 hs
  sep₁ ω r₁ b hrun i j hij hj :=
    ⟨fun hsi hsj => q₁_sep hL (hmsg₁ ω) r₁ hij hj (hstop₁ ω _ (hrun i (by omega))).1
        (hstop₁ ω _ (hrun j hj)).1 hsi hsj,
      fun hsi => WStage.seedC_take_ne hij hj.le (hstop₁ ω _ (hrun i (by omega))).1
        (hstop₁ ω _ (hrun j hj)).1 hsi⟩
  main₂ _ r₁ _ _ _ _ hs := rootOf_queryC hL _ _ _ hL.last_ne _ _ _ r₁ _ hs
  work₂ ω _ _ b₁ bs _ _ hst hs :=
    WStage.queryC_work hL.st₂ _ _ _ (hstop₂ ω b₁ bs hst).1 (hstop₂ ω b₁ bs hst).2 hs
  sep₂ ω r₁ r₂ b₁ b hrun i j hij hj :=
    ⟨fun hsi hsj => q₂_sep hL r₁ r₂ (short_msgsFrom (hmsg₁ ω) b₁) b₁ (hmsg₂ ω b₁) hij hj
        (hstop₂ ω b₁ _ (hrun i (by omega))).1 (hstop₂ ω b₁ _ (hrun j hj)).1 hsi hsj,
      fun hsi => WStage.seedC_take_ne hij hj.le (hstop₂ ω b₁ _ (hrun i (by omega))).1
        (hstop₂ ω b₁ _ (hrun j hj)).1 hsi⟩
  main₃ _ t₁ _ _ _ _ _ _ hs := rootOf_queryC hL _ _ _ hL.last_ne _ _ _ (treeRoot t₁) _ hs
  work₃ ω _ _ _ b₁ b₂ bs _ _ hst hs :=
    WStage.queryC_work hL.st₃ _ _ _ (hstop₃ ω b₁ b₂ bs hst).1.1 (hstop₃ ω b₁ b₂ bs hst).1.2 hs
  sep₃ ω t₁ t₂ σ b₁ b₂ b hrun i j hij hj :=
    ⟨fun hsi hsj => q₃E_sep hL _ _ (henc _)
        (short_msgsFrom (hmsg₁ ω) b₁) (short_msgsFrom (hmsg₂ ω b₁) b₂) b₁ b₂ (hmsg₃ ω b₁ b₂)
        hij hj (hstop₃ ω b₁ b₂ _ (hrun i (by omega))).1.1 (hstop₃ ω b₁ b₂ _ (hrun j hj)).1.1
        hsi hsj,
      fun hsi => WStage.seedC_take_ne hij hj.le (hstop₃ ω b₁ b₂ _ (hrun i (by omega))).1.1
        (hstop₃ ω b₁ b₂ _ (hrun j hj)).1.1 hsi⟩
  cross₁₂ ω r₁ r₂ b₁ b₂ hr₁ _ i hi j _ hsi hsj :=
    q₁_ne_q₂ hL (hmsg₁ ω) r₁ r₂ hi (hstop₁ ω _ (hr₁ i hi)).1 hsi
      (short_msgsFrom_snoc (hmsg₂ ω b₁) _) hsj
  cross₁₃ ω r₁ t₁ t₂ σ b₁ b₂ b₃ hr₁ _ i hi j _ hsi hsj :=
    q₁_ne_q₃E hL (hmsg₁ ω) r₁ _ _ (henc _) hi (hstop₁ ω _ (hr₁ i hi)).1
      hsi (short_msgsFrom (hmsg₂ ω b₁) b₂) (short_msgsFrom_snoc (hmsg₃ ω b₁ b₂) _) b₂ hsj
  cross₂₃ ω r₁ r₂ t₁ t₂ σ b₁ b₂ b₃ hr₂ hr₃ i hi j hj hsi hsj :=
    q₂_ne_q₃E hL r₁ r₂ _ _ (henc _) (short_msgsFrom (hmsg₁ ω) b₁) b₁
      (hmsg₂ ω b₁) hi (hstop₂ ω b₁ _ (hr₂ i hi)).1 hsi (hstop₃ ω b₁ b₂ _ (hr₃ j hj)).2.1
      (hstop₃ ω b₁ b₂ _ (hr₃ j hj)).2.2 (short_msgsFrom_snoc (hmsg₃ ω b₁ b₂) _) hsj

/-- **A prover in the rules without salts in the first opening has the shape `OpenShape`**, on
the hypotheses of `openShape`: `openShape` with `plainRules` for `rules`. -/
theorem openShape_plain (hL : L.Valid) (S : OpenRules Ω Block)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64)
    (hstop₁ : ∀ ω bs, S.stop₁ ω bs = false →
      (wrun L.st₁.steps bs).stopped = false ∧ bs.length < UInt64.size)
    (hstop₂ : ∀ ω b₁ bs, S.stop₂ ω b₁ bs = false →
      (wrun L.st₂.steps bs).stopped = false ∧ bs.length < UInt64.size)
    (hstop₃ : ∀ ω b₁ b₂ bs, S.stop₃ ω b₁ b₂ bs = false →
      ((wrun L.st₃.steps bs).stopped = false ∧ bs.length < UInt64.size) ∧
        (wrun L.st₂.steps b₂).dead = false ∧ (wrun L.st₂.steps b₂).search = none) :
    OpenShape
      (rulesProver₃ L.plainRules h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      S L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) := by
  apply openShape_plainEnc plainOpeningEntries short_plainOpeningEntries
  case hL => exact hL
  case hmsg₁ => exact hmsg₁
  case hmsg₂ => exact hmsg₂
  case hmsg₃ => exact hmsg₃
  case hstop₁ => exact hstop₁
  case hstop₂ => exact hstop₂
  case hstop₃ => exact hstop₃

include henc in
/-- **The same for the prover with searches**: `openShape_plainEnc` for the prover
`weaveProverAt₃` and the stop rules `weaveRulesAt`, with any rounds.

This is the statement of `openShape_plain_weaveAt` for any entries `enc` that the first opening adds
to the transcript: a function of the opening without its salts whose strings are short (`henc`).
`openShape_plain_weaveAt` is the case `plainOpeningEntries`, one string for each field element and
each sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the opened rows as one
string and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is that of the Rust
at `2e9acf38a`. The statement says nothing of which entries the prover of the Rust absorbs. -/
theorem openShape_plainEnc_weaveAt (due₁ due₂ due₃ : List Block → Bool) (hL : L.Valid)
    (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size) (hN₂ : S.N₂ + K₂ ≤ UInt64.size)
    (hN₃ : S.N₃ + K₃ ≤ UInt64.size) (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) :
    OpenShape
      (weaveProverAt₃ due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps (L.plainRulesEnc enc)
          paths₁
        paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) L.rootOf
      blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs) (fun _ _ bs => L.seed₂ bs)
      (fun _ _ _ bs => L.seed₃ bs) := by
  refine openShape_plainEnc enc henc paths₁ paths₂ rows₁ (fun ω b₁ => rows₂ ω
      (coinsOf L.st₁.steps b₁))
    (fun ω => workMsgAt due₁ L.st₁.steps (msg₁ ω))
    (fun ω b₁ => workMsgAt due₂ L.st₂.steps (msg₂ ω (coinsOf L.st₁.steps b₁)))
    (fun ω b₁ b₂ =>
      workMsgAt due₃ L.st₃.steps (msg₃ ω (coinsOf L.st₁.steps b₁) (coinsOf L.st₂.steps b₂)))
    (fun ω b₁ b₂ => opened₁ ω (coinsOf L.st₁.steps b₁) (coinsOf L.st₂.steps b₂))
    (fun ω b₁ b₂ b₃ =>
      opened ω (coinsOf L.st₁.steps b₁) (coinsOf L.st₂.steps b₂) (coinsOf L.st₃.steps b₃))
    hL _ (fun ω => length_workMsgAt_lt (hmsg₁ ω)) (fun ω b₁ => length_workMsgAt_lt (hmsg₂ ω _))
    (fun ω b₁ b₂ => length_workMsgAt_lt (hmsg₃ ω _ _)) (fun ω bs h => ?_)
    (fun ω b₁ bs h => ?_) fun ω b₁ b₂ bs h => ?_
  · have := stopWithAt_running h
    exact ⟨this.1, by omega⟩
  · have := stopWithAt_running h
    exact ⟨this.1, by omega⟩
  · simp only [weaveRulesAt, Bool.or_eq_false_iff] at h
    have := stopWithAt_running h.2
    exact ⟨⟨this.1, by omega⟩, h.1.1, by simpa using h.1.2⟩

/-- **The same in the rules without salts in the first opening**: `openShape_plain_weave` for
the prover `weaveProverAt₃` and the stop rules `weaveRulesAt`, with any rounds. -/
theorem openShape_plain_weaveAt (due₁ due₂ due₃ : List Block → Bool) (hL : L.Valid)
    (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size) (hN₂ : S.N₂ + K₂ ≤ UInt64.size)
    (hN₃ : S.N₃ + K₃ ≤ UInt64.size) (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) :
    OpenShape
      (weaveProverAt₃ due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps L.plainRules paths₁
        paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRulesAt due₁ due₂ due₃ L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) L.rootOf
      blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs) (fun _ _ bs => L.seed₂ bs)
      (fun _ _ _ bs => L.seed₃ bs) := by
  apply openShape_plainEnc_weaveAt plainOpeningEntries short_plainOpeningEntries
  case hL => exact hL
  case hN₁ => exact hN₁
  case hN₂ => exact hN₂
  case hN₃ => exact hN₃
  case hmsg₁ => exact hmsg₁
  case hmsg₂ => exact hmsg₂
  case hmsg₃ => exact hmsg₃

/-- **The prover with searches in the rules without salts in the first opening has the shape
`OpenShape`, with no hypothesis on the stop rules**: `openShape_weave` with `plainRules` for
`rules`. -/
theorem openShape_plain_weave (hL : L.Valid) (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size) (hN₂ : S.N₂ + K₂ ≤ UInt64.size)
    (hN₃ : S.N₃ + K₃ ≤ UInt64.size) (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) :
    OpenShape
      (weaveProver₃ L.st₁.steps L.st₂.steps L.st₃.steps L.plainRules paths₁ paths₂ rows₁ rows₂
        msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) L.rootOf blockSeed seedQuery
      SeedKVal (fun _ bs => L.seed₁ bs) (fun _ _ bs => L.seed₂ bs)
      (fun _ _ _ bs => L.seed₃ bs) := by
  have key := openShape_plain_weaveAt paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened
    (gateAt L.st₁.steps) (gateAt L.st₂.steps) (gateAt L.st₃.steps) hL S K₁ K₂ K₃ hN₁ hN₂ hN₃ hmsg₁
    hmsg₂ hmsg₃
  rwa [weaveProverAt₃_gateAt, weaveRulesAt_gateAt] at key

end Shape

end WorkChainLayout

end PQZcash.Hinoki.ZK
