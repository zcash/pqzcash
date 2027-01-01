module

public import PQZcash.Hinoki.Common.Ordering
public import PQZcash.Hinoki.Common.Stations
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.SecondRoot

@[expose] public section

/-!
# The second commitment in the S1 transcript

The lengths of all three vectors in the compact header depend only on
the key. The frame and the query schedule determine how far into an
opening query the verifier finds the root of the salted tree.
-/

namespace PQZcash.Hinoki.Common

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields Beep
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open PQZcash.Hinoki.Composition.Opening
  (ownRootOf word_eq_or_unstable size size_work size_points size_folds foldBytes Stations)

def headerBytes (setup : RingSwitch.Setup) : ℕ :=
  289 + 25 * ((setup.grid.logBits - 7) + 128 +
    (setup.masks.affineWords + 2 * setup.grid.logBits + 130))

def secondOffset (p : Schedule) (setup : RingSwitch.Setup) : ℕ :=
  headerBytes setup + 17 + 75 + ((History.firstSamples p).map foldBytes).sum + 9

variable {key : Key} {params : Parameters} {setup : RingSwitch.Setup}
    {O : blake3.Tables} {inputs bytes} {s : Stages}

theorem Accepted.header_size (h : Accepted O key inputs bytes params s)
    (hs : key.ringSwitchSetup? = some setup) :
    (Transcript.encode ((openingHeader params s.switched).map .absorbed)).length =
      headerBytes setup := by
  obtain ⟨hp, hc, hm⟩ := h.description_lengths hs
  have fieldsSize (xs : List F128) :
      ((xs.map Bitz.fieldBytes).map (·.length + 9)).sum = 25 * xs.length := by
    rw [List.map_map, List.map_congr_left (g := fun _ => 25) fun x _ => by simp [Bitz.fieldBytes],
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  rw [Transcript.length_encode_absorbed, openingHeader, policyHeader, descriptor_eq,
    Description.messages]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, fieldsSize,
    hp, hc, hm]
  simp [headerBytes, Bitz.fieldBytes]
  omega

def startOf (params : Parameters) (s : Stages) : Exchange :=
  { start s.switched.rest with transcript :=
    (Transcript.new .opening).absorbAll (openingHeader params s.switched) }

theorem Accepted.second_offset (h : Accepted O key inputs bytes params s)
    (hs : key.ringSwitchSetup? = some setup) {known st}
    (ran : History.Ran O known params.schedule s.switched.packed s.opened.binding.points
      (startOf params s) s.opened.messages st) :
    (Transcript.encode st.folded.transcript.history).length + 9 =
      secondOffset params.schedule setup := by
  obtain ⟨_, _, hb, _⟩ := of_opening h.opened
  have hn : s.opened.binding.points.length = 2 := by
    rw [hb, Beep.Join.length_points_samplePoints]
  have first : size (startOf params s) = headerBytes setup := h.header_size hs
  have batch := size_points ran.batch.result
  rw [hn] at batch
  change size st.folded + 9 = _
  rw [size_folds ran.firstFolds.result, batch, size_work ran.firstWork.result, first]
  rfl

theorem secondWord_stable {before after : blake3.Log}
    {entry : Σ x : blake3.Query, blake3.range x.1} {root : Digest} {offset : ℕ}
    (he : entry.1.1 = .transcript)
    (hroot : Opening.HoldsSecond offset root before entry)
    (hlog : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2)
    (safe : ¬ TreeEvent (ownRootOf offset) (after ++ entry :: before)) (code : Code) :
    committedWord before root code = committedWord (after ++ entry :: before) root code := by
  have sub : before.keys ++ (after ++ [entry]).keys ⊆ (after ++ entry :: before).keys := by
    intro x hx
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  rcases word_eq_or_unstable hlog root code with yes | ⟨c | c | hit⟩
  · exact yes
  · exact False.elim (safe (.inl (.inr (.inl (hasCollision_of_collision hlog sub c)))))
  · exact False.elim (safe (.inl (.inr (.inr (hasCollision_of_collision hlog sub c)))))
  · exact False.elim (safe (treeEvent_of_hit he hroot hlog
      ⟨hit.query, hit.mem, hit.fresh, .inr hit.hit⟩))

end PQZcash.Hinoki.Common
