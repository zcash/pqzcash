module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Trace

@[expose] public section

/-!
# What an accepted exchange of the fifth stage went through

`Bitz.exchange` reads the masked folds and the quotients, samples the three primes, and then
runs the product tree. This file follows an accepted exchange through its transcript.

* `absorbedOf` gives the messages that steps of a transcript absorbed. `Grew e last more` says
  that the exchange went from `e` to `last` and added the steps `more` to its history.
* `grew_integers`, `grew_prime` and `grew_primes`: integers that are read are absorbed, as the
  bytes that were read, and a prime adds the samples of its candidates and then the prime, in 8
  bytes.
* `ran_exchange`: an accepted exchange added, before the product tree, steps whose absorbed
  messages spell the folds, the quotient of the bridge, the primes and the five quotients, in
  that order. Then it went through the items of the product tree: the block of the root point,
  the layers, and the last block, each block sampled behind its proof of work (`ItemsRan`).
  The root point, the layers and the last block of the messages are the ones that the bytes
  spell.

Proved: the statements above, for any oracles. Not proved here: what the sets of the challenges
are.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {O : blake3.Tables} {Q : List blake3.Query}

/-! ## The steps before the product tree -/

/-- The messages that steps of a transcript absorbed, in order. -/
def absorbedOf (entries : List Transcript.Entry) : List (List UInt8) :=
  entries.filterMap fun
    | .absorbed message => some message
    | .sampled _ => none

/-- The messages of steps one after the other. -/
theorem absorbedOf_append (a b : List Transcript.Entry) :
    absorbedOf (a ++ b) = absorbedOf a ++ absorbedOf b := List.filterMap_append

/-- Steps that absorb messages absorbed those messages. -/
theorem absorbedOf_map (messages : List (List UInt8)) :
    absorbedOf (messages.map .absorbed) = messages := by
  induction messages with
  | nil => rfl
  | cons message messages ih => exact congrArg (List.cons message) ih

/-- **The exchange added steps to its history**, from the state `e` to the state `last`. -/
structure Grew (e last : Bitz.Exchange) (more : List Transcript.Entry) : Prop where
  /-- The transcript at the end has the steps after the history at the start. -/
  transcript : last.transcript = ⟨e.transcript.context, e.transcript.history ++ more⟩
  /-- The exchange keeps the width of its nonces. -/
  compact : last.compactWork = e.compactWork

/-- An exchange that stays where it is added nothing. -/
theorem Grew.refl (e : Bitz.Exchange) : Grew e e [] :=
  ⟨transcript_eq rfl (List.append_nil _).symm, rfl⟩

/-- Two parts of the exchange, one after the other. -/
theorem Grew.trans {e mid last : Bitz.Exchange} {a b : List Transcript.Entry}
    (hab : Grew e mid a) (hbc : Grew mid last b) : Grew e last (a ++ b) where
  transcript := by
    rw [hbc.transcript, hab.transcript]
    exact transcript_eq rfl (List.append_assoc _ _ _)
  compact := hbc.compact.trans hab.compact

/-- **Integers that are read are absorbed**, each as the bytes that were read for it. -/
theorem grew_integers {width bound : ℕ} : ∀ {count : ℕ} {e last : Bitz.Exchange}
    {found : List ℕ}, Runs (Bitz.integers width bound count) O Q e found last →
    ∃ bytes : List (List UInt8), (∀ b ∈ bytes, b.length = width) ∧ found = bytes.map ofListLE
      ∧ Grew e last (bytes.map .absorbed)
  | 0, e, last, found, h => by
    rw [Bitz.integers] at h
    obtain ⟨rfl, rfl⟩ := h.of_pure
    exact ⟨[], by simp, rfl, Grew.refl e⟩
  | count + 1, e, last, found, h => by
    rw [Bitz.integers] at h
    obtain ⟨first, s1, hfirst, h⟩ := h.of_bind
    by_cases hbound : bound ≤ first
    · rw [ite_eq_left hbound] at h
      exact absurd h Runs.not_refuse
    · rw [ite_eq_right hbound] at h
      obtain ⟨rest, s2, hrest, h⟩ := h.of_bind
      obtain ⟨rfl, rfl⟩ := h.of_pure
      obtain ⟨b, hlength, rfl, htranscript, hcompact⟩ := of_integer hfirst
      obtain ⟨bytes, hall, rfl, hgrew⟩ := grew_integers hrest
      refine ⟨b :: bytes, ?_, rfl, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlength
        · exact hall x hx
      · exact Grew.trans (a := [.absorbed b]) ⟨htranscript, hcompact⟩ hgrew

/-- **A prime adds the samples of its candidates, and then the prime**, in 8 bytes. Every step
that it adds has 8 bytes. -/
theorem grew_prime {earlier : List ℕ} : ∀ {attempts : ℕ} {e last : Bitz.Exchange} {p : ℕ},
    Runs (Bitz.prime earlier attempts) O Q e p last →
    ∃ more : List Transcript.Entry, Grew e last more ∧ absorbedOf more = [encodeU64 p]
      ∧ ∀ entry ∈ more, entry.payload.length = 8
  | 0, e, last, p, h => by
    rw [Bitz.prime] at h
    exact absurd h Runs.not_refuse
  | attempts + 1, e, last, p, h => by
    rw [Bitz.prime] at h
    obtain ⟨current, state, hget, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := hget.of_get
    obtain ⟨⟨bytes, sampled⟩, state, hsample, h⟩ := h.of_bind
    have hsampled : (e.transcript.sample 8).runTables O = (bytes, sampled) ∧ e = state := by
      have h1 := hsample.1
      have h2 : Step.result ((e.transcript.sample 8 : Blake3Comp _) : Bitz.Step _) O e
          = .ok ((e.transcript.sample 8).runTables O, e) := rfl
      rw [h2, Except.ok.injEq, Prod.mk.injEq] at h1
      exact h1
    obtain ⟨hpair, rfl⟩ := hsampled
    have hstate : sampled
        = ⟨e.transcript.context, e.transcript.history ++ [.sampled bytes.toList]⟩ := by
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      dsimp only at h1 h2
      rw [← h2, ← h1]
      rfl
    dsimp only at h
    by_cases hcandidate : (!earlier.contains (Bitz.candidateOf bytes.toList)
        && Bitz.isPrime (Bitz.candidateOf bytes.toList)) = true
    · rw [ite_eq_left hcandidate] at h
      obtain ⟨u, s1, hset, h⟩ := h.of_bind
      obtain rfl := hset.of_set
      obtain ⟨rfl, rfl⟩ := h.of_pure
      refine ⟨[.sampled bytes.toList, .absorbed (encodeU64 (Bitz.candidateOf bytes.toList))],
        ⟨?_, rfl⟩, rfl, ?_⟩
      · rw [hstate]
        exact transcript_eq rfl (by simp [Transcript.absorb])
      · intro entry hentry
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
        rcases hentry with rfl | rfl
        · exact Vector.length_toList
        · exact length_encodeU64 _
    · rw [ite_eq_right hcandidate] at h
      obtain ⟨u, s1, hset, h⟩ := h.of_bind
      obtain rfl := hset.of_set
      obtain ⟨more, hgrew, habsorbed, hall⟩ := grew_prime h
      refine ⟨.sampled bytes.toList :: more, ?_, habsorbed, ?_⟩
      · exact Grew.trans (a := [.sampled bytes.toList])
          (mid := { e with transcript := sampled }) ⟨hstate, rfl⟩ hgrew
      · intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hentry
        · exact Vector.length_toList
        · exact hall entry hentry

/-- **Primes add their candidates and themselves**, one after the other. -/
theorem grew_primes {attempts : ℕ} : ∀ {count : ℕ} {found out : List ℕ}
    {e last : Bitz.Exchange}, Runs (Bitz.primes attempts count found) O Q e out last →
    ∃ (new : List ℕ) (more : List Transcript.Entry), out = found ++ new ∧ Grew e last more
      ∧ absorbedOf more = new.map encodeU64 ∧ ∀ entry ∈ more, entry.payload.length = 8
  | 0, found, out, e, last, h => by
    rw [Bitz.primes] at h
    obtain ⟨rfl, rfl⟩ := h.of_pure
    exact ⟨[], [], (List.append_nil _).symm, Grew.refl e, rfl, by simp⟩
  | count + 1, found, out, e, last, h => by
    rw [Bitz.primes] at h
    obtain ⟨next, s1, hnext, h⟩ := h.of_bind
    obtain ⟨more, hgrew, habsorbed, hall⟩ := grew_prime hnext
    obtain ⟨new, rest, rfl, hgrew', habsorbed', hall'⟩ := grew_primes h
    refine ⟨next :: new, more ++ rest, by simp, hgrew.trans hgrew', ?_, ?_⟩
    · rw [absorbedOf_append, habsorbed, habsorbed']
      rfl
    · intro entry hentry
      rcases List.mem_append.mp hentry with hentry | hentry
      · exact hall entry hentry
      · exact hall' entry hentry

/-! ## The exchange -/

/-- A prime of 64 bits is the integer that its 8 bytes spell. -/
theorem ofListLE_encodeU64 {p : ℕ} (h : p < 2 ^ 64) : ofListLE (encodeU64 p) = p :=
  ofListLE_toListLE_of_lt (by norm_num; exact h)

/-- **What an accepted exchange went through.** Before the product tree it added steps whose
absorbed messages spell the folds, the quotient of the bridge, the primes and the five
quotients, in that order, each step with at most as many bytes as a fold or a prime has. Then
it went through the items of the product tree, from the transcript after those steps: the
block of the root point, the layers, and the last block, each block sampled behind its proof of
work. The root point, the layers and the last block of the messages are those that the bytes
spell. -/
theorem ran_exchange {attempts : ℕ} {layout : BitzLayout} {fits : List ℕ → Bool}
    {e last : Bitz.Exchange} {m : Bitz.Messages}
    (h : Runs (Bitz.exchange attempts layout fits) O Q e m last) :
    ∃ (more : List Transcript.Entry) (pointNonce : List UInt8) (point : List (List UInt8))
      (raws : List RawLayer) (batchNonce : List UInt8) (batch : List (List UInt8)),
      (absorbedOf more).map ofListLE = m.folds ++ m.bridgeQuotient :: (m.primes ++ m.quotients)
      ∧ (∀ entry ∈ more, entry.payload.length ≤ max 8 (divCeil layout.foldBits 8))
      ∧ m.point = point.map Bitz.fieldOfBytes ∧ point.length = layout.grid.logColumns + 2
      ∧ m.layers = raws.map RawLayer.layer
      ∧ raws.map (·.rounds.length) = Bitz.layerRounds layout.grid
      ∧ m.batch = batch.map Bitz.fieldOfBytes ∧ batch.length = 4 * (layout.grid.logRows + 1)
      ∧ ItemsRan O Q ⟨e.transcript.context, e.transcript.history ++ more⟩
        (.challenge pointNonce point
          :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch])) := by
  unfold Bitz.exchange at h
  obtain ⟨folds, s1, hfolds, h⟩ := h.of_bind
  obtain ⟨bridge, s2, hbridge, h⟩ := h.of_bind
  obtain ⟨primes, s3, hprimes, h⟩ := h.of_bind
  obtain ⟨quotients, s4, hquotients, h⟩ := h.of_bind
  by_cases hfits : (!fits folds) = true
  · rw [ite_eq_left hfits] at h
    exact absurd h Runs.not_refuse
  rw [ite_eq_right hfits] at h
  obtain ⟨point, s5, hpoint, h⟩ := h.of_bind
  obtain ⟨layers, s6, hlayers, h⟩ := h.of_bind
  obtain ⟨batch, s7, hbatch, h⟩ := h.of_bind
  obtain ⟨current, s8, hget, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := hget.of_get
  by_cases hempty : s7.bytes.isEmpty = true
  swap
  · rw [ite_eq_right hempty] at h
    exact absurd h Runs.not_refuse
  rw [ite_eq_left hempty] at h
  obtain ⟨rfl, rfl⟩ := h.of_pure
  -- The steps before the product tree.
  obtain ⟨fb, hfb, rfl, g1⟩ := grew_integers hfolds
  obtain ⟨bb, hbb, rfl, g2⟩ := grew_integers hbridge
  obtain ⟨new, pm, hnew, g3, hpm, hpmAll⟩ := grew_primes hprimes
  obtain ⟨qb, hqb, rfl, g4⟩ := grew_integers hquotients
  rw [List.nil_append] at hnew
  subst hnew
  obtain ⟨new', hout, -, -, hprimesLt⟩ := Bitz.of_primes hprimes.1
  rw [List.nil_append] at hout
  subst hout
  have hbridgeLength : bb.length = 1 := by
    have := (Bitz.of_integers hbridge.1).1
    rwa [List.length_map] at this
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbridgeLength
  have hgrew := ((g1.trans g2).trans g3).trans g4
  -- The product tree.
  obtain ⟨pointNonce, pointBytes, hpointLength, rfl, r1⟩ :=
    ran_challenge (Nat.succ_ne_zero _) hpoint
  obtain ⟨raws, rfl, hcounts, r2⟩ := ran_layers hlayers
  obtain ⟨batchNonce, batchBytes, hbatchLength, rfl, r3⟩ :=
    ran_challenge (by omega : 4 * (layout.grid.logRows + 1) ≠ 0) hbatch
  refine ⟨fb.map .absorbed ++ [b].map .absorbed ++ pm ++ qb.map .absorbed, pointNonce,
    pointBytes, raws, batchNonce, batchBytes, ?_, ?_, rfl, hpointLength, rfl, hcounts, rfl,
    hbatchLength, ?_⟩
  · have hprimesMap : (primes.map encodeU64).map ofListLE = primes := by
      rw [List.map_map]
      exact (List.map_congr_left fun p hp => ofListLE_encodeU64 (hprimesLt p hp).2.2).trans
        (List.map_id _)
    rw [absorbedOf_append, absorbedOf_append, absorbedOf_append, absorbedOf_map, absorbedOf_map,
      absorbedOf_map, hpm, List.map_append, List.map_append, List.map_append, hprimesMap]
    simp
  · intro entry hentry
    simp only [List.mem_append, List.mem_map] at hentry
    rcases hentry with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hentry) | ⟨x, hx, rfl⟩
    · exact (hfb x hx).le.trans (le_max_right _ _)
    · exact ((hbb x hx).le.trans (by norm_num)).trans (le_max_left _ _)
    · exact (hpmAll entry hentry).le.trans (le_max_left _ _)
    · exact ((hqb x hx).le.trans (by norm_num)).trans (le_max_left _ _)
  · have hitems := (r1.trans (r2.trans r3)).items
    rw [hgrew.transcript] at hitems
    exact hitems

end PQZcash.Hinoki.Composition.BitzTie
