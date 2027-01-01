module

public import PQZcash.Hinoki.Common.Dispatch

@[expose] public section

/-!
# From an opening failure to an event on the log

Apply the prefix comparison at every query that can determine the
challenge. Positions use the retry test, and points sampled directly
after a batch use the suffix of the joint block.
-/

namespace PQZcash.Hinoki.Common

open CompPoly.DelimitedCodec PQZcash.Fields Beep Beep.Analysis
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening
  (Stations BehindWork holdsSecond_of_inBlock batchBefore behindWork_batchBefore
   length_blockOf afterBlock_eq_sampledWith blockOf_add blockQueries_add sampledWith)

theorem coordinates_pos (p : Schedule) {r : Round} (hw : BehindWork r) :
    0 < p.coordinates r := by
  cases r with
  | batch => exact Nat.succ_pos _
  | join => simp [Schedule.coordinates]
  | fold tier i part =>
    cases part with
    | points => exact absurd hw id
    | challenge | batch => exact Nat.succ_pos _
  | _ => exact absurd hw id

theorem workWay_eq {key : Key} {params : Parameters} {r : Round} (hw : BehindWork r) :
    routedWay key params (reader key params) r =
      Opening.Way.ofWorkSets
        (selected key params.schedule r (acceptsFields key params (reader key params) r))
        (params.schedule.work r) (params.schedule.coordinates r)
        (params.schedule.term r).set := by
  cases r with
  | batch | join => rfl
  | fold tier i part =>
    cases part with
    | points => exact absurd hw id
    | challenge | batch => rfl
  | _ => exact absurd hw id

noncomputable def actualSets (params : Parameters) (s : Stages) (log : blake3.Log)
    (ext : List F128) : Sets params.schedule.policy :=
  setsFor params.schedule.policy
    (firstWord log s.switched.packed.root (Johnson.firstCode params.schedule.policy))
    s.switched.packed ext s.opened.binding.points params.schedule.security

variable {α : Type} {key : Key} {params : Parameters} {s : Stages}
    {G : Blake3Comp α} {O : blake3.Tables} {st : Stations} {ext : List F128}
    {r : Round} {z : List F128}

namespace Trace

local notation "runG" => ordered params.schedule.policy G
local notation "logG" => logFrom runG O []
local notation "readG" => reader key params
local notation "setsG" => actualSets params s logG ext

variable (h : Trace key params s G O st ext)

include h

theorem noGuess : ¬ WorkGuess logG :=
  fun bad => h.safe (.inr (.inr (.inl bad)))

theorem noCollision : ¬ (logG).HasProjCollision .transcript Transcript.half :=
  fun bad => h.safe (.inr (.inr (.inr bad)))

theorem select_work {a : Exchange} (station : History.Station O params.schedule
    (startOf params s) s.opened.messages st r a) (hg : Opening.Grown (startOf params s) a)
    (ahead : History.ahead r = 1) (nonce : UInt64) :
    select key params.schedule r (afterWork a.transcript nonce) := by
  obtain ⟨_, ctx, trail, hist⟩ := grown hg
  have slot : params.schedule.slot r = .worked (params.schedule.nonceCount r) := by
    cases r with
    | binding => cases station
    | pin => cases ahead
    | _ => rfl
  refine ⟨ctx, ?_⟩
  rw [index_afterWork _ ctx, slot]
  refine congrArg Slot.worked (h.nonceCount station _
    (trail := trail ++ [.absorbed (encodeU64 nonce.toNat)]) ?_ ?_)
  · change a.transcript.history ++ [_] = _
    rw [hist, List.append_assoc]
  · rw [History.nonces_work, ahead]

theorem work_hit (hr : r ∈ rounds params.schedule.policy) (hw : BehindWork r)
    (hz : s.opened.messages.challenge r = some z)
    (mem : z ∈ (setsG).elements r (actual params s logG r)) :
    (routedWay key params readG r).Bad logG := by
  obtain ⟨a, nonce, station, hg, worked, second⟩ :=
    History.worked_of_ran h.count h.read h.ran hr hw hz
  obtain ⟨hv, ctx, _⟩ := grown hg
  rw [workWay_eq hw]
  refine ⟨?_, h.noCollision⟩
  refine (workHit_logFrom runG O hv (by rw [ctx]; decide)
    (coordinates_pos params.schedule hw) worked.digest worked.work worked.pass worked.queries
    (accept := selected key params.schedule r (acceptsFields key params readG r)) ?_).resolve_right h.noGuess
  intro after entry before cut touch
  have ahead : History.ahead r = 1 := by
    cases r with
    | fold tier i part => cases part <;> first | rfl | cases hw
    | _ => first | rfl | cases hw
  rw [selected, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.select_work station hg ahead nonce, ?_⟩
  obtain ⟨sets, seen⟩ := h.work_fixed station hg second cut touch
  simp only [acceptsFields, decide_eq_true_eq, sets, seen, worked.block_eq]
  exact mem

theorem positions_hit {tier : Tier}
    (mem : ∀ row ∈ s.opened.messages.rows tier,
      row.position ∈ (setsG).positions tier (actual params s logG (.queries tier))) :
    (routedWay key params readG (.queries tier)).Bad logG := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨first, second⟩ := positions_of_parameters accept.parameters
  obtain ⟨a, nonce, found, station, hg, hs, pos, rows⟩ :=
    History.queried_of_ran first second h.read h.ran tier
  obtain ⟨hv, ctx, _⟩ := grown hg
  refine ⟨?_, h.noCollision⟩
  have sel := h.select_work station hg rfl nonce
  refine (workTestHit_logFrom (C := rowTest key params readG tier)
    (bits := params.schedule.policy.queryWork) (count := bounds.samples)
    runG O hv (by rw [ctx]; decide) pos.digest pos.work pos.pass ?_ ?_).resolve_right h.noGuess
  · intro before x hx
    simp only [rowTest, sel, ↓reduceIte] at hx
    exact pos.queries _ x hx
  intro after entry before cut touch
  simp only [rowTest, sel, ↓reduceIte]
  obtain ⟨sets, seen⟩ := h.work_fixed station hg (fun _ => hs) cut touch
  refine (pos.result _).trans ?_
  simp only [acceptsPositions, decide_eq_true_eq, sets, seen]
  intro i hi
  obtain ⟨row, hr, rfl⟩ := rows i hi
  exact mem row hr

theorem pin_hit (mem : s.opened.messages.folded.pinPoints ∈
    (setsG).elements .pin (actual params s logG .pin)) :
    (routedWay key params readG .pin).Bad logG := by
  obtain ⟨_, _, accept⟩ := h.accepted
  obtain ⟨station, hg, start, sampled⟩ := History.sampled_pin h.ran
  obtain ⟨hv, ctx, trail, hist⟩ := grown hg
  have messages := h.reads station []
  rw [List.append_nil] at messages
  refine blockHit_logFrom
    (accept := selected key params.schedule .pin (acceptsFields key params readG .pin))
    runG O hv start (pin_pos accept.parameters) sampled.queries ?_
  intro after entry before cut hin
  rw [selected, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨ctx, ?_⟩, ?_⟩
  · simp [indexOfBlock, ctx, h.ran.history_rooted, History.isNonce, Schedule.slot]
  obtain ⟨sets, seen⟩ := h.fixed hist messages cut (held_of_block hv ctx hist hin)
    (fun _ => holdsSecond_of_inBlock ctx h.ran.history_rooted h.rootAt before hin)
  simp only [acceptsFields, decide_eq_true_eq, sets, seen]
  rw [← sampled.block_eq] at mem
  exact mem

theorem points_hit {tier : Tier} {i : ℕ}
    (hr : Round.fold tier i .points ∈ rounds params.schedule.policy)
    (hz : s.opened.messages.challenge (.fold tier i .points) = some z)
    (mem : z ∈ (setsG).elements (.fold tier i .points)
      (actual params s logG (.fold tier i .points))) :
    (routedWay key params readG (.fold tier i .points)).Bad logG := by
  let head := params.schedule.coordinates (batchBefore tier i)
  let count := params.schedule.coordinates (.fold tier i .points)
  obtain ⟨t, a, nonce, batch, hg, second, hg', station, hb, state, sampled⟩ :=
    History.tail_of_ran h.count h.read h.ran hr hz
  obtain ⟨hv, ctx, trail, hist⟩ := grown hg
  obtain ⟨_, _, trail', hist'⟩ := grown hg'
  have messages := h.reads station []
  rw [List.append_nil] at messages
  have len : batch.length = head := by rw [← hb.block_eq, length_blockOf]
  have ha : a.transcript = sampledWith (afterWork t.transcript nonce) batch := by
    rw [state, afterBlock_eq_sampledWith, hb.block_eq]
  have block : blockOf O (afterWork t.transcript nonce) (head + count) = batch ++ z := by
    unfold head count
    rw [blockOf_add, hb.block_eq, ← state, sampled.block_eq]
  have hw := valid_afterWork hv nonce
  have hwHist : (afterWork t.transcript nonce).history =
      (openingHeader params s.switched).map .absorbed ++
        (trail ++ [.absorbed (encodeU64 nonce.toNat)]) := by
    change t.transcript.history ++ [_] = _
    rw [hist, List.append_assoc]
  change BlockHit (selected key params.schedule (.fold tier i .points)
    (suffix key params readG (.fold tier i .points) head)) (head + count) logG
  refine blockHit_logFrom runG O hw (startsBlock_afterWork _ _)
    (Nat.add_pos_left (coordinates_pos params.schedule (behindWork_batchBefore tier i)) _)
    (fun x hx => ?_) fun after entry before cut hin => ?_
  · rw [blockQueries_add] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hb.queries x hx
    · rw [← state] at hx
      exact sampled.queries x hx
  · rw [selected, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨ctx, ?_⟩, ?_⟩
    · rw [index_afterWork _ ctx]
      refine congrArg Slot.worked (h.nonceCount station _ hwHist ?_)
      rw [ha, History.nonces_sampled, History.ahead, Nat.add_zero]
    rw [suffix, block, List.take_left' len, List.drop_left' len, ← ha]
    have fixed := h.fixed hist' messages cut (held_of_block hw ctx hwHist hin)
    have hold : (Round.fold tier i .points).afterRoot = true →
        Opening.HoldsSecond (offset key params) s.opened.messages.folded.root before entry := by
      intro later
      cases tier with
      | first => exact absurd later (by simp [Round.afterRoot])
      | second =>
        obtain ⟨more, eq⟩ := (second rfl).history h.ran.history_rooted
        exact holdsSecond_of_inBlock (s := afterWork t.transcript nonce) ctx
          (pre := st.folded.transcript.history)
          (post := more ++ [.absorbed (encodeU64 nonce.toNat)]) (by
            change t.transcript.history ++ [_] = _
            rw [eq]
            simp) h.rootAt before hin
    obtain ⟨sets, seen⟩ := fixed hold
    simp only [acceptsFields, decide_eq_true_eq, sets, seen]
    exact mem

end Trace

theorem Accepted.exchange_hit {inputs bytes setup}
    (h : Accepted O key inputs bytes params s) (hs : key.ringSwitchSetup? = some setup)
    (asked : (opening params s.switched).queries O ⊆ G.queries O)
    (hit : ExchangeHit params s ((ordered params.schedule.policy G).logFrom O [])) :
    let log := (ordered params.schedule.policy G).logFrom O []
    RoutedHit key params (reader key params) log ∨ Exceptions key params log := by
  intro log
  refine or_iff_not_imp_right.mpr fun safe => ?_
  obtain ⟨_, _, _, step⟩ := stepped_of_opening h.opened
    (List.Subset.trans asked (ordered_queries params.schedule.policy G O))
  obtain ⟨st, ran⟩ := History.ran_of_exchange step
  obtain ⟨ext, he, _, hits⟩ := hit
  have trace : Trace key params s G O st ext :=
    ⟨⟨_, _, h⟩, ⟨_, hs⟩, he, ran, safe⟩
  rcases hits with ⟨r, hr, z, hz, mem⟩ | ⟨tier, rows⟩
  · refine ⟨r, hr, ?_⟩
    have which : BehindWork r ∨ r = .pin ∨ ∃ tier i, r = .fold tier i .points := by
      cases r with
      | binding | queries => cases hz
      | batch | join => exact .inl trivial
      | pin => exact .inr (.inl rfl)
      | fold tier i part =>
        cases part with
        | points => exact .inr (.inr ⟨_, _, rfl⟩)
        | challenge | batch => exact .inl trivial
    rcases which with hw | rfl | ⟨tier, i, rfl⟩
    · exact trace.work_hit hr hw hz mem
    · cases Option.some.inj hz
      exact trace.pin_hit mem
    · exact trace.points_hit hr hz mem
  · exact ⟨.queries tier, by cases tier <;> simp [rounds], trace.positions_hit rows⟩

end PQZcash.Hinoki.Common
