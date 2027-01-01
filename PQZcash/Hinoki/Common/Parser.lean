module

public import PQZcash.Hinoki.Common.History

@[expose] public section

/-!
# Reading the S1 opening transcript at a challenge

Each reader consumes the part of the history added by its step, leaving
any subsequent entries untouched. This also covers an absorbed work nonce
at a challenge, and the batch immediately before a fold's points.
-/

namespace PQZcash.Hinoki.Common.History

open CompPoly PQZcash.Fields Beep
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition.Opening
  (Stations Reader readStart readFields readFolds readPoints readHashes readFoldPart blankMessages
   readWork parses_work parses_fields parses_hashes parses_folds parses_points readFolds_of_foldsAt
   fold_of_foldsAt readFoldPart_of_station)

section
variable (p : Schedule)

def firstSamples : List ℕ := foldSamples p.first p.policy.packedLog p.policy.first.lanesLog

/-- The numbers of points of the folds of the second level. -/
def secondSamples : List ℕ := foldSamples p.second p.policy.secondLog p.policy.second.lanesLog

/-- The reader of what the exchange reads up to the root of the second level. -/
def readToRooted : Reader Folded :=
  readStart.bind fun batch => (readFolds (firstSamples p)).bind fun first =>
    (readHashes 1).bind fun roots => Reader.pure
      { Folded.blank with batch := batch, first := first
                          root := roots.headD (Vector.replicate 32 0) }

/-- The reader of what the exchange reads up to the evaluations at the points that bind the
second level. -/
def readToClaimed : Reader Folded :=
  (readToRooted p).bind fun f =>
    (readPoints (p.second.bindingSamples p.policy.secondLog)).bind fun pinPoints =>
      (readFields pinPoints.length).bind fun pinClaims =>
        Reader.pure { f with pinPoints := pinPoints, pinClaims := pinClaims }

/-- The reader of what the exchange reads up to the queries of the first level. -/
def readToQueried : Reader Folded :=
  (readToClaimed p).bind fun f =>
    (readFirst p.policy p.first).bind fun opening =>
        Reader.pure { f with opening := opening }

/-- The reader of what the exchange reads up to the batch between the levels. -/
def readToJoined : Reader Folded :=
  (readToQueried p).bind fun f => readWork.bind fun _ =>
    (readPoints (1 + f.pinClaims.length + f.opening.rows.length)).bind fun join =>
      Reader.pure { f with join := join }

/-- The reader of what the exchange reads up to the final message. -/
def readToFinal : Reader Folded :=
  (readToJoined p).bind fun f => (readFolds (secondSamples p)).bind fun second =>
    (readFields p.finalWords).bind fun sent =>
      Reader.pure { f with second := second
                           final := sent ++ List.replicate (2 ^ p.policy.finalLog - p.finalWords) 0 }

/-- **The reader of what the exchange read before a round**, from the history after the
opening's header. -/
def readMessages : Round → Reader Messages
  | .binding | .batch => Reader.pure blankMessages
  | .fold .first index part =>
    readStart.bind fun batch => (readFolds ((firstSamples p).take index)).bind fun first =>
      (readFoldPart ((firstSamples p).getD index 0) part).bind fun f =>
        Reader.pure
          { folded := { Folded.blank with batch := batch, first := first ++ [f] }
            opening := noRows }
  | .pin => (readToRooted p).map fun f => { folded := f, opening := noRows }
  | .queries .first => (readToClaimed p).map fun f => { folded := f, opening := noRows }
  | .join => (readToQueried p).map fun f => { folded := f, opening := noRows }
  | .fold .second index part =>
    (readToJoined p).bind fun f => (readFolds ((secondSamples p).take index)).bind fun second =>
      (readFoldPart ((secondSamples p).getD index 0) part).bind fun last =>
        Reader.pure { folded := { f with second := second ++ [last] }, opening := noRows }
  | .queries .second => (readToFinal p).map fun f => { folded := f, opening := noRows }

end

variable {O : blake3.Tables} {known : List blake3.Query} {p : Schedule}
    {claim : RingSwitch.PackedClaim} {bindingPoints : List F128} {e : Exchange}
    {m : Messages} {st : Stations}

theorem ran_reads (hran : Ran O known p claim bindingPoints e m st)
    (hpoints : bindingPoints.length = 2) :
    (∃ a, st.batched.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readStart (a ++ rest) = some (m.folded.batch, rest))
    ∧ (∃ a, st.rooted.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToRooted p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root }, rest))
    ∧ (∃ a, st.claimed.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToClaimed p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims }, rest))
    ∧ (∃ a, st.queried.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToQueried p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
          opening := m.folded.opening }, rest))
    ∧ (∃ a, st.joined.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToJoined p (a ++ rest) = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
          opening := m.folded.opening, join := m.folded.join }, rest))
    ∧ (∃ a, st.final.transcript.history = e.transcript.history ++ a
      ∧ ∀ rest, readToFinal p (a ++ rest) = some (m.folded, rest)) := by
  obtain ⟨a₁, e₁, r₁⟩ := parses_work _ O _ _ _ hran.firstWork.result
  obtain ⟨a₂, e₂, r₂⟩ := parses_points _ O _ _ _ hran.batch.result
  simp only [hpoints, Nat.reduceAdd] at r₂
  obtain ⟨a₃, e₃, r₃⟩ := parses_folds _ _ _ true O _ _ _ hran.firstFolds.result
  obtain ⟨roots, hroot, hrootEq⟩ := hran.root
  obtain ⟨a₄, e₄, r₄⟩ := parses_hashes 1 O _ _ _ hroot.result
  obtain ⟨a₅, e₅, r₅⟩ := parses_points _ O _ _ _ hran.pin.result
  obtain ⟨a₆, e₆, r₆⟩ := parses_fields _ O _ _ _ hran.pinClaims.result
  obtain ⟨a₇, e₇, r₇⟩ := parses_first _ _ _ O _ _ _ hran.firstQueries.result
  obtain ⟨a₈, e₈, r₈⟩ := parses_work _ O _ _ _ hran.joinWork.result
  obtain ⟨a₉, e₉, r₉⟩ := parses_points _ O _ _ _ hran.join.result
  obtain ⟨a₁₀, e₁₀, r₁₀⟩ := parses_folds _ _ _ false O _ _ _ hran.secondFolds.result
  obtain ⟨sent, hsent, hfinal⟩ := hran.final
  obtain ⟨a₁₁, e₁₁, r₁₁⟩ := parses_fields _ O _ _ _ hsent.result
  have hS : ∀ rest, readStart (a₁ ++ (a₂ ++ rest)) = some (m.folded.batch, rest) := fun rest => by
    simp only [readStart, Reader.bind, r₁, r₂]
  have hR : ∀ rest, readToRooted p (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ rest)))) = some ({ Folded.blank with
      batch := m.folded.batch, first := m.folded.first, root := m.folded.root }, rest) :=
    fun rest => by
      simp only [readToRooted, Reader.bind, hS, r₃, r₄, Reader.pure, hrootEq, firstSamples]
  have hC : ∀ rest, readToClaimed p (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ rest))))))
      = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims }, rest) :=
    fun rest => by
    simp only [readToClaimed, Reader.bind, hR, r₅, r₆, Reader.pure]
  have hQ : ∀ rest, readToQueried p
      (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ rest))))))) = some ({ Folded.blank with
        batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
        pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
        opening := m.folded.opening }, rest) := fun rest => by
    simp only [readToQueried, Reader.bind, hC, r₇, Reader.pure]
  have hJ : ∀ rest, readToJoined p
      (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ (a₉ ++ rest)))))))))
      = some ({ Folded.blank with
          batch := m.folded.batch, first := m.folded.first, root := m.folded.root,
          pinPoints := m.folded.pinPoints, pinClaims := m.folded.pinClaims,
          opening := m.folded.opening, join := m.folded.join }, rest) :=
    fun rest => by
    simp only [readToJoined, Reader.bind, hQ, r₈, r₉, Reader.pure]
  have hF : ∀ rest, readToFinal p
      (a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ (a₉ ++ (a₁₀ ++ (a₁₁ ++ rest)))))))))))
      = some (m.folded, rest) := fun rest => by
    simp only [readToFinal, Reader.bind, hJ, r₁₀, r₁₁, Reader.pure, secondSamples, ← hfinal]
  refine ⟨⟨a₁ ++ a₂, ?_, fun rest => ?_⟩, ⟨a₁ ++ (a₂ ++ (a₃ ++ a₄)), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ a₆)))), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ a₇))))), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ a₉))))))), ?_, fun rest => ?_⟩,
    ⟨a₁ ++ (a₂ ++ (a₃ ++ (a₄ ++ (a₅ ++ (a₆ ++ (a₇ ++ (a₈ ++ (a₉ ++ (a₁₀ ++ a₁₁))))))))), ?_,
      fun rest => ?_⟩⟩
  · simp only [e₁, e₂, List.append_assoc]
  · simpa only [List.append_assoc] using hS rest
  · simp only [e₁, e₂, e₃, e₄, List.append_assoc]
  · simpa only [List.append_assoc] using hR rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, List.append_assoc]
  · simpa only [List.append_assoc] using hC rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, List.append_assoc]
  · simpa only [List.append_assoc] using hQ rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, List.append_assoc]
  · simpa only [List.append_assoc] using hJ rest
  · simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, List.append_assoc]
  · simpa only [List.append_assoc] using hF rest

/-- Six leading entries, the witness count, three vector lengths and the
target, in addition to the vector entries. -/
def headerLength (setup : RingSwitch.Setup) : ℕ :=
  11 + (setup.grid.logBits - 7) + 128 +
    (setup.masks.affineWords + 2 * setup.grid.logBits + 130)

theorem length_of_header {key inputs bytes params s setup}
    (h : Accepted O key inputs bytes params s) (hs : key.ringSwitchSetup? = some setup) :
    (openingHeader params s.switched).length = headerLength setup := by
  obtain ⟨hp, hc, hm⟩ := h.description_lengths hs
  simp [openingHeader, policyHeader, descriptor_eq, Description.messages, hp, hc, hm, headerLength]
  omega

def parse (p : Schedule) (len : ℕ) : ReadBefore := fun round history =>
  match readMessages p round (history.drop len) with
  | some (msg, _) => msg
  | none => blankMessages

theorem parse_eq_of (tail : List Transcript.Entry) {r : Round} {len : ℕ} (he : e.transcript.history.length = len)
    {added history : List Transcript.Entry} (hhistory : history = e.transcript.history ++ added)
    {msg : Messages} (hread : ∀ rest, readMessages p r (added ++ rest) = some (msg, rest)) :
    parse p len r (history ++ tail) = msg := by
  unfold parse
  rw [hhistory, List.append_assoc, ← he, List.drop_left, hread]

theorem reads_parse (hran : Ran O known p claim bindingPoints e m st)
    {len : ℕ} (he : e.transcript.history.length = len)
    (hpoints : bindingPoints.length = 2) {round : Round} {s : Exchange}
    (hstation : Station O p e m st round s) :
    ∀ tail, parse p len round (s.transcript.history ++ tail) = m.before round := by
  intro tail
  obtain ⟨⟨aB, eB, rB⟩, ⟨aR, eR, rR⟩, ⟨aC, eC, rC⟩, ⟨aQ, eQ, rQ⟩, ⟨aJ, eJ, rJ⟩, ⟨aF, eF, rF⟩⟩ :=
    ran_reads hran hpoints
  rcases round with _ | _ | ⟨_ | _, index, part⟩ | _ | ⟨_ | _⟩ | _
  · exact absurd hstation id
  · exact parse_eq_of tail (added := []) he (by rw [hstation, List.append_nil])
      fun rest => rfl
  · obtain ⟨t, hat, hpart⟩ := hstation
    obtain ⟨aT, eT, rT⟩ := readFolds_of_foldsAt hat
    obtain ⟨f, flag, t', hf, hfold⟩ := fold_of_foldsAt hran.firstFolds.result hat
    obtain ⟨aP, eP, rP⟩ := readFoldPart_of_station hfold hpart
    refine parse_eq_of tail (added := aB ++ (aT ++ aP)) he
      (by rw [eP, eT, eB]; simp only [List.append_assoc]) fun rest => ?_
    simp only [readMessages, Reader.bind, List.append_assoc, rB, firstSamples, rT, rP,
      Reader.pure, Messages.before, Beep.foldsBefore, hf, Option.map_some, Option.toList_some]
  · obtain ⟨t, hat, hpart⟩ := hstation
    obtain ⟨aT, eT, rT⟩ := readFolds_of_foldsAt hat
    obtain ⟨f, flag, t', hf, hfold⟩ := fold_of_foldsAt hran.secondFolds.result hat
    obtain ⟨aP, eP, rP⟩ := readFoldPart_of_station hfold hpart
    refine parse_eq_of tail (added := aJ ++ (aT ++ aP)) he
      (by rw [eP, eT, eJ]; simp only [List.append_assoc]) fun rest => ?_
    simp only [readMessages, Reader.bind, List.append_assoc, rJ, secondSamples, rT, rP,
      Reader.pure, Messages.before, Beep.foldsBefore, hf, Option.map_some, Option.toList_some]
    rfl
  · refine parse_eq_of tail (added := aR) he (by rw [hstation, eR]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rR, Reader.pure]
    rfl
  · refine parse_eq_of tail (added := aC) he (by rw [hstation, eC]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rC, Reader.pure]
    rfl
  · refine parse_eq_of tail (added := aF) he (by rw [hstation, eF]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rF, Reader.pure]
    rfl
  · refine parse_eq_of tail (added := aQ) he (by rw [hstation, eQ]) fun rest => ?_
    simp only [readMessages, Reader.map, Reader.bind, rQ, Reader.pure]
    rfl

end PQZcash.Hinoki.Common.History
