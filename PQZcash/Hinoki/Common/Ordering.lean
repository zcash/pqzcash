module

public import PQZcash.Hinoki.Common.Rounds
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Game

@[expose] public section

/-!
# Binding before a commitment is used

The prover can ask transcript queries before submitting a proof. Intercept
queries that expose a commitment and ask its two binding queries first.
This preserves the distribution of the result. It adds at most two queries
per transcript query, and leaves all Merkle oracles alone.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep PQZcash.Hinoki.Composition
open CompPoly.Bytes CompPoly.DelimitedCodec
open RingSwitch (PackedClaim)

def prefetch (p : Policy) : blake3.Query → Blake3Comp Unit
  | ⟨.transcript, input⟩ =>
    match commitmentOfQuery? input with
    | some c => binding p c.root c.mixerSeed >>= fun _ => Pure.pure ()
    | none => Pure.pure ()
  | _ => Pure.pure ()

variable {α : Type} {p : Policy} {G : Blake3Comp α} {O : blake3.Tables}

theorem prefetch_bound (p : Policy) (x : blake3.Query) :
    (prefetch p x).QueryBound fun j =>
      if x.1 = .transcript ∧ j = .transcript then 2 else 0 := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    simp only [prefetch]
    split
    · refine (QueryBound.bind (queryBound_samplePoints 2 _) fun _ =>
        QueryBound.pure () fun _ => 0).mono fun j => ?_
      simp
    · exact QueryBound.pure _ _
  all_goals exact QueryBound.pure _ _

theorem prefetch_queries (p : Policy) (O : blake3.Tables) (x : blake3.Query)
    {z : blake3.Query} (hz : z ∈ (prefetch p x).queries O) :
    ∃ input : Context × List UInt8, z = ⟨.transcript, input⟩ ∧ input.1 = .witnessBinding := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    simp only [prefetch] at hz
    split at hz
    · rw [queries_bind, queries_pure, List.append_nil] at hz
      exact context_of_mem_queries_samplePoints O 2 _ hz
    · exact absurd hz (by simp)
  all_goals exact absurd hz (by simp [prefetch])

def ordered (p : Policy) (G : Blake3Comp α) : Blake3Comp α :=
  intercept (prefetch p) G

theorem ordered_bound (p : Policy) {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (ordered p G).QueryBound fun j => if j = .transcript then 3 * q .transcript else q j := by
  refine (QueryBound.intercept (p := fun i j => if i = .transcript ∧ j = .transcript then 2 else 0)
    (prefetch_bound p) hq).mono fun j => le_of_eq ?_
  rcases eq_or_ne j .transcript with rfl | hj
  · simp only [and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  · simp [hj]

theorem ordered_outcome (p : Policy) (G : Blake3Comp α) (E : Set α) :
    ((ordered p G).runRandom []).toOuterMeasure {y | y.1 ∈ E} =
      (G.runRandom []).toOuterMeasure {y | y.1 ∈ E} :=
  intercept_prob_eq _ _ _

theorem ordered_queries (p : Policy) (G : Blake3Comp α) (O : blake3.Tables) :
    G.queries O ⊆ (ordered p G).queries O := by
  rw [ordered, queries_intercept]
  exact fun x hx => List.mem_flatMap.mpr ⟨x, hx, List.mem_append_right _ List.mem_cons_self⟩

variable {after before : blake3.Log}
  {entry : Σ x : blake3.Query, blake3.range x.1}

theorem prefetched {input : Context × List UInt8} {c : Commitment} {r : Block}
    (ctx : input.1 ≠ .witnessBinding) (hc : commitmentOfQuery? input = some c)
    (cut : (ordered p G).logFrom O [] = after ++ ⟨⟨.transcript, input⟩, r⟩ :: before) :
    (binding p c.root c.mixerSeed).queries O ⊆ before.keys := by
  have disjoint : ∀ y, (⟨.transcript, input⟩ : blake3.Query) ∉ (prefetch p y).queries O := by
    intro y hy
    obtain ⟨input', eq, hw⟩ := prefetch_queries p O y hy
    have same : input = input' := eq_of_heq (Sigma.mk.inj eq).2
    exact ctx (same ▸ hw)
  have mem : (⟨⟨.transcript, input⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1)
      ∈ (ordered p G).logFrom O [] := by
    rw [cut]
    exact List.mem_append_right _ List.mem_cons_self
  rcases mem_queries_of_mem_logFrom_intercept (prefetch p) G O mem with hx | ⟨y, _, hy⟩
  · intro z hz
    refine pre_mem_keys_of_intercept (prefetch p) G O hx (fun y _ => disjoint y) cut z ?_
    change z ∈ (prefetch p ⟨.transcript, input⟩).queries O
    simp only [prefetch, hc, queries_bind]
    exact List.mem_append_left _ hz
  · exact False.elim (disjoint y hy)

/-- The query at a cut, or a query before it, exposes the commitment.
For a work query it is the earlier digest query that does so. -/
def HoldsAt (claim : PackedClaim) (before : blake3.Log)
    (entry : Σ x : blake3.Query, blake3.range x.1) : Prop :=
  entry.1.1 = .transcript ∧ ∃ (input : Context × List UInt8) (r : Block),
    (⟨⟨.transcript, input⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1) ∈ entry :: before ∧
    input.1 ≠ .witnessBinding ∧
    commitmentOfQuery? input = some ⟨claim.root, claim.mixerSeed, claim.bindingValues⟩

theorem fixed_at_cut {claim : PackedClaim}
    (cut : (ordered p G).logFrom O [] = after ++ entry :: before)
    (held : HoldsAt claim before entry)
    (safe : ¬ TreeEvent rootOf ((ordered p G).logFrom O [])) :
    firstWord before claim.root (Johnson.firstCode p) =
        firstWord ((ordered p G).logFrom O []) claim.root (Johnson.firstCode p) ∧
      pointsOf p before claim.root claim.mixerSeed =
        ((binding p claim.root claim.mixerSeed).runTables O).points := by
  obtain ⟨he, input, r, mem, ctx, hc⟩ := held
  have valid := ((ordered p G).logFrom_spec O (log := []) (by simp)).2.2
  rw [cut] at valid safe ⊢
  refine ⟨firstWord_stable he ⟨_, mem, ?_⟩ valid safe _, ?_⟩
  · change (commitmentOfQuery? input).map (·.root) = _
    rw [hc]
    rfl
  · have qs : (binding p claim.root claim.mixerSeed).queries O ⊆ before.keys := by
      rcases List.mem_cons.mp mem with rfl | mem
      · have earlier := prefetched (after := after) (before := before) ctx hc cut
        exact earlier
      obtain ⟨middle, earlier, split⟩ := List.append_of_mem mem
      rw [split] at cut ⊢
      rw [← List.cons_append, ← List.append_assoc] at cut
      have earlierQueries := prefetched (after := after ++ entry :: middle)
        (before := earlier) ctx hc cut
      intro x hx
      rw [List.keys_append, List.keys_cons]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (earlierQueries hx))
    rw [pointsOf, Beep.Join.runTables_answersFrom _ O Beep.Join.zeroTables
      (log := before) (fun _ hx => valid _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
      (fun _ hx => qs hx)]

theorem commitment_of_opening (params : Parameters) (out : RingSwitch.Output)
    (trail : List Transcript.Entry) :
    commitment? ⟨.opening, (openingHeader params out).map .absorbed ++ trail⟩ =
      some ⟨out.packed.root, out.packed.mixerSeed, out.packed.bindingValues⟩ :=
  commitmentOf_absorbed _ _ _

theorem valid_opening (params : Parameters) (out : RingSwitch.Output) :
    ((Transcript.new .opening).absorbAll (openingHeader params out)).Valid := by
  intro e he
  change e ∈ [] ++ (openingHeader params out).map Transcript.Entry.absorbed at he
  rw [List.nil_append] at he
  obtain ⟨msg, hm, rfl⟩ := List.mem_map.mp he
  change msg.length < 2 ^ 64
  simp only [openingHeader, policyHeader, descriptor_eq, Description.messages,
    List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_flatMap, or_false] at hm
  rcases hm with (((rfl | rfl | rfl | rfl) | rfl | rfl) |
      rfl | ⟨_, _, rfl | h⟩) | rfl
  all_goals try obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  all_goals simp [Bitz.fieldBytes]

theorem held_of_block {params : Parameters} {out : RingSwitch.Output}
    {t : Transcript} (hv : t.Valid) (ctx : t.context = .opening)
    {trail : List Transcript.Entry}
    (hist : t.history = (openingHeader params out).map .absorbed ++ trail)
    {count : ℕ} (hin : InBlock count t entry.1) :
    HoldsAt out.packed before entry := by
  obtain ⟨x, r⟩ := entry
  obtain ⟨blocks, _, eq⟩ := hin
  change x = _ at eq
  subst x
  have hc : (afterSamples t blocks).context = .opening :=
    (context_afterSamples t blocks).trans ctx
  refine ⟨rfl, _, r, List.mem_cons_self, ?_,
    commitmentOfQuery?_sampleQuery (valid_afterSamples hv blocks) (by norm_num) ?_⟩
  · change (afterSamples t blocks).context ≠ _
    rw [hc]
    decide
  have eq : afterSamples t blocks =
      (⟨(afterSamples t blocks).context, (afterSamples t blocks).history⟩ : Transcript) := rfl
  rw [eq, hc, history_afterSamples, hist, List.append_assoc]
  exact commitment_of_opening _ _ _

theorem held_of_work {params : Parameters} {out : RingSwitch.Output}
    {t : Transcript} (hv : t.Valid) (ctx : t.context = .opening)
    {trail : List Transcript.Entry}
    (hist : t.history = (openingHeader params out).map .absorbed ++ trail)
    {bits count : ℕ} {nonce : UInt64}
    (touch : TouchesWork bits count before (t, nonce) entry.1) :
    HoldsAt out.packed before entry := by
  rcases touch with block | ⟨digest, hd, hw⟩
  · refine held_of_block (params := params) (valid_afterWork hv nonce) ctx
      (trail := trail ++ [.absorbed (encodeU64 nonce.toNat)]) ?_ block
    change t.history ++ [_] = _
    rw [hist, List.append_assoc]
  · refine ⟨by rw [hw], _, digest, List.mem_cons_of_mem _ hd, ?_,
      commitmentOfQuery?_digestQuery hv ?_⟩
    · change t.context ≠ _
      rw [ctx]
      decide
    rw [show t = (⟨t.context, t.history⟩ : Transcript) from rfl, ctx, hist]
    exact commitment_of_opening _ _ _

end PQZcash.Hinoki.Common
