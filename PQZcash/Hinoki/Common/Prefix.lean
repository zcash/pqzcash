module

public import PQZcash.Hinoki.Common.Root

@[expose] public section

/-!
# Comparing challenge sets at the point of sampling

Each transcript cut fixes the claim, the binding points and the earlier
messages. Once the second root has appeared it also fixes the word of the
second level, outside the stated Merkle exceptions.
-/

namespace PQZcash.Hinoki.Common

open CompPoly.DelimitedCodec PQZcash.Fields Beep Beep.Analysis
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening
  (Stations Grown HoldsSecond ownRootOf holdsSecond_of_touchesWork)

def reader (key : Key) (params : Parameters) : ReadBefore :=
  History.parse params.schedule ((key.ringSwitchSetup?.map History.headerLength).getD 0)

def offset (key : Key) (params : Parameters) : ℕ :=
  (key.ringSwitchSetup?.map (secondOffset params.schedule)).getD 0

def Exceptions (key : Key) (params : Parameters) (log : blake3.Log) : Prop :=
  TreeEvent rootOf log ∨ TreeEvent (ownRootOf (offset key params)) log ∨
    WorkGuess log ∨ log.HasProjCollision .transcript Transcript.half

def actual (params : Parameters) (s : Stages) (log : blake3.Log) (r : Round) :
    Seen params.schedule.policy :=
  let m := s.opened.messages
  seenAt params.schedule.policy r
    (committedWord log m.folded.root (Johnson.secondCode params.schedule.policy)) m

/-- Data common to all the cuts of one execution. -/
structure Trace {α : Type} (key : Key) (params : Parameters) (s : Stages)
    (G : Blake3Comp α) (O : blake3.Tables) (st : Stations) (ext : List F128) : Prop where
  accepted : ∃ inputs bytes, Accepted O key inputs bytes params s
  setup : ∃ setup, key.ringSwitchSetup? = some setup
  extended : extend params.schedule.policy s.switched.packed = .ok ext
  ran : History.Ran O ((ordered params.schedule.policy G).queries O) params.schedule
    s.switched.packed s.opened.binding.points (startOf params s) s.opened.messages st
  safe : ¬ Exceptions key params ((ordered params.schedule.policy G).logFrom O [])

namespace Trace

variable {α : Type} {key : Key} {params : Parameters} {s : Stages}
    {G : Blake3Comp α} {O : blake3.Tables} {st : Stations} {ext : List F128}
    {a : Exchange} {r : Round} {before after : blake3.Log}
    {entry : Σ x : blake3.Query, blake3.range x.1}
    (h : Trace key params s G O st ext)

local notation "runG" => ordered params.schedule.policy G
local notation "logG" => logFrom (ordered params.schedule.policy G) O []
local notation "hdr" => List.map Transcript.Entry.absorbed (openingHeader params s.switched)

include h

theorem read : Opened O params.schedule s.switched.packed ext s.opened.binding.points
    s.opened.messages := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨_, he, _, checked, _⟩ := of_opening accept.opened
  cases Except.ok.inj (he.symm.trans h.extended)
  exact checked

theorem count : s.opened.binding.points.length = 2 := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨_, _, binding, _⟩ := of_opening accept.opened
  rw [binding, Beep.Join.length_points_samplePoints]

theorem rootAt : (Transcript.encode st.folded.transcript.history).length + 9 =
    offset key params := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨_, hs⟩ := h.setup
  rw [offset, hs]
  exact accept.second_offset hs h.ran

theorem reads (station : History.Station O params.schedule (startOf params s)
    s.opened.messages st r a) (tail : List Transcript.Entry) :
    reader key params r (a.transcript.history ++ tail) = s.opened.messages.before r := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨_, hs⟩ := h.setup
  rw [reader, hs]
  refine History.reads_parse h.ran ?_ h.count station tail
  change List.length hdr = History.headerLength _
  rw [List.length_map]
  exact History.length_of_header accept hs

omit h in
theorem grown (hg : Grown (startOf params s) a) :
    a.transcript.Valid ∧ a.transcript.context = .opening ∧
      ∃ trail, a.transcript.history = hdr ++ trail := by
  refine ⟨hg.valid (valid_opening params s.switched), hg.context, ?_⟩
  obtain ⟨trail, eq, -⟩ := hg
  exact ⟨trail, by rw [eq]; rfl⟩

theorem fixed {t : Transcript} {trail : List Transcript.Entry}
    (hist : t.history = hdr ++ trail)
    (messages : reader key params r t.history = s.opened.messages.before r)
    (cut : logG = after ++ entry :: before)
    (held : HoldsAt s.switched.packed before entry)
    (second : r.afterRoot = true →
      HoldsSecond (offset key params) s.opened.messages.folded.root before entry) :
    challengesAt key params before t = setsFor params.schedule.policy
      (firstWord logG s.switched.packed.root (Johnson.firstCode params.schedule.policy))
      s.switched.packed ext s.opened.binding.points params.schedule.security ∧
    previous params.schedule (reader key params) r before t = actual params s logG r := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨hf, hb⟩ := fixed_at_cut cut held (fun bad => h.safe (.inl bad))
  obtain ⟨_, _, bind, _⟩ := of_opening accept.opened
  refine ⟨challengesAt_of_cut accept hist h.extended hf (by rw [bind]; exact hb), ?_⟩
  refine previous_eq messages fun hr => ?_
  have valid := (logFrom_spec runG O (log := []) (by simp)).2.2
  have safe : ¬ TreeEvent (ownRootOf (offset key params)) logG :=
    fun bad => h.safe (.inr (.inl bad))
  rw [cut] at valid safe ⊢
  exact secondWord_stable held.1 (second hr) valid safe _

theorem work_fixed {nonce : UInt64} {bits n : ℕ}
    (station : History.Station O params.schedule (startOf params s) s.opened.messages st r a)
    (hg : Grown (startOf params s) a) (hs : r.afterRoot = true → Grown st.rooted a)
    (cut : logG = after ++ entry :: before)
    (touch : TouchesWork bits n before (a.transcript, nonce) entry.1) :
    let t := afterWork a.transcript nonce
    challengesAt key params before t = setsFor params.schedule.policy
      (firstWord logG s.switched.packed.root (Johnson.firstCode params.schedule.policy))
      s.switched.packed ext s.opened.binding.points params.schedule.security ∧
    previous params.schedule (reader key params) r before t = actual params s logG r := by
  obtain ⟨hv, ctx, trail, hist⟩ := grown hg
  refine h.fixed (trail := trail ++ [.absorbed (encodeU64 nonce.toNat)]) ?_
    (h.reads station _) cut (held_of_work hv ctx hist touch) fun hr => ?_
  · change a.transcript.history ++ [_] = _
    rw [hist, List.append_assoc]
  · obtain ⟨more, eq⟩ := (hs hr).history h.ran.history_rooted
    exact holdsSecond_of_touchesWork ctx (by rw [eq]; rfl) h.rootAt touch

end Trace

end PQZcash.Hinoki.Common
