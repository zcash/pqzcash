module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Queries

@[expose] public section

/-!
# What the four arithmetic stages need from an opening

The stages use a verifier, an ordering of its oracle queries and a
function that reads a message before a query. The opening proof must
show that this reading agrees with the message extracted from the final
log whenever a query has exposed the proof's commitment.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

structure StageModel where
  verify : Key → List (List Fp) → List UInt8 → Blake3Comp Bool
  pre : Key → blake3.Query → Blake3Comp Unit
  openingQueries : Key → Stages → blake3.Tables → List blake3.Query
  read : Key → blake3.Log → Transcript → List F128
  extract : Key → blake3.Log → List UInt8 → List F128

namespace StageModel

def original (scales : ℕ) : StageModel where
  verify key := key.verifyWithin (SamplingLimits.reading scales)
  pre := bindingPre
  openingQueries key s O :=
    (key.beepOpeningWithin (SamplingLimits.reading scales).opening s.switched.packed
      s.switched.rest).queries O
  read := messageAt scales
  extract := Beep.Join.messageOfBytes scales

variable (M : StageModel) (key : Key) (A : Adversary) (O : blake3.Tables)

def game := soundnessGame A (M.verify key)

def ordered := intercept (M.pre key) (M.game key A)

def log := (M.ordered key A).logFrom O []

def message := M.extract key (M.log key A O) (A.runTables O).2

theorem mem_game {x : blake3.Query}
    (hx : x ∈ (M.verify key (A.runTables O).1 (A.runTables O).2).queries O) :
    x ∈ (M.game key A).queries O := by
  rw [game, queries_soundnessGame]
  exact List.mem_append_right _ hx

theorem mem_ordered {x : blake3.Query} (hx : x ∈ (M.game key A).queries O) :
    x ∈ (M.ordered key A).queries O := by
  rw [ordered, queries_intercept]
  exact List.mem_flatMap.mpr ⟨x, hx, List.mem_append_right _ List.mem_cons_self⟩

def Stable (proof : Proof) : Prop :=
  ∀ {t : Transcript}, t.Valid → HoldsProof proof t →
    ∀ {input : Context × List UInt8},
    ((∃ n, n < 2 ^ 64 ∧ input = t.sampleQuery n) ∨ input = t.digestQuery) →
    ∀ {after before : blake3.Log} {entry : Σ x : blake3.Query, blake3.range x.1},
    M.log key A O = after ++ entry :: before → entry.1.1 = .transcript →
    ∀ {r : Block}, (⟨⟨.transcript, input⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1)
      ∈ entry :: before →
    ∀ {u : Transcript}, HoldsProof proof u →
      M.read key before u = M.message key A O ∨ ∃ B ∈ pairEvents, B (M.log key A O)

end StageModel

/-- Successful steps up to the opening, including their queries. -/
structure Stages.Checked (O : blake3.Tables) (key : Key) (M : StageModel)
    (A : Adversary) (inputs : List (List Fp)) (bytes : List UInt8) (s : Stages) : Prop where
  fits : s.proof.reduction.length < 2 ^ 64
  starts : (Verifier.start key.header inputs s.proof).runTables O = some s.start
  pallas : (key.pallasReduction inputs s.proof s.start).runTables O = .ok s.pallas
  bits : (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).runTables O
    = .ok s.bits
  reduction : (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
    s.bits.transcript).runTables O = some (.ok s.reduction)
  switched : (key.ringSwitch s.reduction s.proof).runTables O = some (.ok s.switched)
  queries_verify : (M.verify key inputs bytes).queries O
    = (Verifier.start key.header inputs s.proof).queries O
      ++ (key.pallasReduction inputs s.proof s.start).queries O
      ++ (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).queries O
      ++ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof s.bits.transcript).queries O
      ++ (key.ringSwitch s.reduction s.proof).queries O ++ M.openingQueries key s O
  stable : M.Stable key A O s.proof

variable {M : StageModel} {key : Key} {A : Adversary} {O : blake3.Tables}

theorem StageModel.Stable.sample {proof : Proof} (h : M.Stable key A O proof)
    {t : Transcript} (ht : t.Valid) {len : ℕ} (hlen : len < 2 ^ 64)
    (hholds : HoldsProof proof t)
    (_hx : (⟨.transcript, t.sampleQuery len⟩ : blake3.Query) ∈ (M.game key A).queries O) :
    (∀ after before : blake3.Log, M.log key A O = after
        ++ ⟨⟨.transcript, t.sampleQuery len⟩, O .transcript (t.sampleQuery len)⟩ :: before →
      M.read key before t = M.message key A O) ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  refine or_iff_not_imp_right.mpr fun safe after before cut => ?_
  exact (h ht hholds (.inl ⟨len, hlen, rfl⟩) cut rfl List.mem_cons_self hholds).resolve_right safe

namespace RingSwitchTie

open CompPoly

/-! ## An unstable extraction, at a cut after a query that holds the root -/

/-- **An unstable extraction is one of the events**, for a cut at any query to the transcript
oracle, when the log before the cut has a query that holds the root. It is
`events_of_unstable_of_root` with the query that holds the root before the cut, and not at
it. -/
theorem events_of_unstable_of_held {root : Digest} {after before : blake3.Log}
    {input : Context × List UInt8} {block : Block}
    {held : Σ x : blake3.Query, blake3.range x.1} (hheld : held ∈ before)
    (hroot : rootOf held.1 = some root)
    (hlog : ∀ e ∈ after
        ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: before, O e.1.1 e.1.2 = e.2)
    (h : Beep.Join.Unstable O before
      (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]) root) :
    ∃ B ∈ pairEvents, B (after
      ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
        :: before) := by
  have hleaf : (fun log : blake3.Log => log.HasCollision .merkleSaltedLeaf) ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnode : (fun log : blake3.Log => log.HasCollision .merkleNode) ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hrootEvent : DigestGuess rootOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hleft : DigestGuess leftOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hright : DigestGuess rightOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))
  have hkeys : before.keys ++ (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]).keys
      ⊆ (after ++ (⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1) :: before).keys := by
    intro x hx
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact ⟨_, hleaf, hasCollision_of_collision hlog hkeys collision⟩
  · exact ⟨_, hnode, hasCollision_of_collision hlog hkeys collision⟩
  · -- The query that hit is a Merkle query after the cut.
    obtain ⟨z, hmem, -, hhit⟩ := hit
    have hafter : z ∈ after.keys := by
      simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | rfl
      · exact hmem
      · exact absurd hhit (by simp [Beep.digestTargets])
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hafter
    obtain ⟨first, second, hsplit⟩ := List.append_of_mem hr
    have hanswer : O z.1 z.2 = r := hlog _ (List.mem_append_left _ hr)
    rw [hanswer] at hhit
    have hwhole : after ++ (⟨⟨.transcript, input⟩, block⟩
          : Σ x : blake3.Query, blake3.range x.1) :: before
        = first ++ (⟨z, r⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: (second ++ (⟨⟨.transcript, input⟩, block⟩
            : Σ x : blake3.Query, blake3.range x.1) :: before) := by
      rw [hsplit, List.append_assoc, List.cons_append]
    -- The digest that it hit is the root, or a half of an earlier query to the node oracle.
    have hdigest : ∀ digest : Digest, digest ∈ Beep.fixedDigests before root →
        digest ∈ guessTargets rootOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before)
          ∨ digest ∈ guessTargets leftOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before)
          ∨ digest ∈ guessTargets rightOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before) := by
      intro digest hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .inl (List.mem_filterMap.mpr
          ⟨held, List.mem_append_right _ (List.mem_cons_of_mem _ hheld), hroot⟩)
      · obtain ⟨⟨bytes, parent⟩, hentry, hhalf⟩ := List.mem_flatMap.mp hmem
        have hbefore := OracleSpec.Log.mem_entriesOf.mp hentry
        have hin : (⟨⟨.merkleNode, bytes⟩, parent⟩ : Σ x : blake3.Query, blake3.range x.1)
            ∈ second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before :=
          List.mem_append_right _ (List.mem_cons_of_mem _ hbefore)
        unfold Beep.halvesList at hhalf
        split at hhalf
        · rename_i children hchildren
          rcases List.mem_cons.mp hhalf with rfl | hhalf
          · exact .inr (.inl (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.1) = _
              rw [hchildren, Option.map_some]⟩))
          · rw [List.mem_singleton] at hhalf
            subst hhalf
            exact .inr (.inr (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.2) = _
              rw [hchildren, Option.map_some]⟩))
        · exact absurd hhalf (by simp)
    obtain ⟨i, query⟩ := z
    cases i
    case merkleSaltedLeaf =>
      rcases hdigest r hhit with h | h | h
      · exact ⟨_, hrootEvent, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hleft, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hright, first, _, r, _, hwhole, h⟩
    case merkleNode =>
      rcases hdigest r hhit with h | h | h
      · exact ⟨_, hrootEvent, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hleft, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hright, first, _, r, _, hwhole, h⟩
    all_goals exact absurd hhit (by simp [Beep.digestTargets])

end RingSwitchTie

theorem Stages.Run.checked {scales : ℕ} {policy : Beep.Policy}
    (hp : key.policy? = some policy) {s : Stages}
    (h : s.Run O key scales (A.runTables O).1 (A.runTables O).2) :
    s.Checked O key (.original scales) A (A.runTables O).1 (A.runTables O).2 := by
  obtain ⟨_, _, _, _, hf⟩ := Key.decodeProof?_eq_some_iff.mp h.decodes
  refine ⟨lt_of_lt_of_le hf.2.1 (by norm_num), h.starts, h.pallas, h.bits, h.reduction,
    h.switched, h.queries_verify, ?_⟩
  intro t ht hc input hi after before entry cut he block hm u hu
  change (pointsFirst scales key A).logFrom O [] = after ++ entry :: before at cut
  change messageAt scales key before u = Beep.Join.messageOfBytes scales key
    ((pointsFirst scales key A).logFrom O []) (A.runTables O).2 ∨
    ∃ B ∈ pairEvents, B ((pointsFirst scales key A).logFrom O [])
  have valid := ((pointsFirst scales key A).logFrom_spec O (log := []) (by simp)).2.2
  rw [cut] at valid
  rcases List.mem_cons.mp hm with eq | mem
  · subst entry
    rw [messageAt_eq hp hu, ← messageAt_eq hp hc]
    rcases messageAt_eq_or_unstable_entry hp h.decodes ht hc hi cut with yes | bad
    · exact .inl yes
    rw [cut]
    exact .inr (events_of_unstable_entry ht hc hi valid bad)
  obtain ⟨middle, earlier, split⟩ := List.append_of_mem mem
  have points : ∀ z ∈ (Beep.bindingPoints policy
      (Beep.Join.seededClaim s.proof.root s.proof.mixerSeed)).queries O, z ∈ before.keys := by
    rw [split] at cut ⊢
    rw [← List.cons_append, ← List.append_assoc] at cut
    intro z hz
    rw [List.keys_append, List.keys_cons]
    exact List.mem_append_right _ (List.mem_cons_of_mem _
      (bindingPoints_before_entry hp ht hc hi cut z hz))
  rcases messageAt_eq_or_unstable_of_points hp h.decodes hu cut points with yes | bad
  · exact .inl yes
  have root : rootOf ⟨.transcript, input⟩ = some s.proof.root := by
    rcases hi with ⟨len, hl, rfl⟩ | rfl
    · exact rootOf_sampleQuery ht hl hc
    · exact rootOf_digestQuery ht hc
  obtain ⟨⟨i, query⟩, answer⟩ := entry
  change i = .transcript at he
  subst i
  rw [cut]
  exact .inr (RingSwitchTie.events_of_unstable_of_held mem root valid bad)

end PQZcash.Hinoki.Composition
