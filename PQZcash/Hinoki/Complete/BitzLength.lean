module

public import PQZcash.Hinoki.Complete.BitzStage

@[expose] public section

/-!
# How many bytes the honest prover of the BitZ reduction writes

The key fixes the length of the proof's reduction stream (`Key.proofShape?`):
`BinaryMasks.proofLengths … |>.reduction`, which is the layout's integers
(`BitzLayout.integerBytes`), a nonce for the root point, and the masks of the product tree's
transcript with their nonces (`MaskLayout.proofLength` of `BitzLayout.gkr`). This file counts what
the honest prover of the exchange (`BitzExchange.honestExchange`) writes when it accepts, with
`Complete.Writes` for the invariant that the nonces keep their width, and shows that it is that
number (`length_honestExchange`).

An integer is its width in bytes, a field element 16 bytes, a nonce 2 or 8 bytes; a block of
challenges has a nonce unless it is empty; the primes and the samples write nothing.
-/

namespace PQZcash.Hinoki.Complete.BitzExchange

open CompPoly CompPoly.Bytes PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz PQZcash.Hinoki.Bitz.ProductTree
open PQZcash.Hinoki.Step (refuse)

/-- The states whose nonces are 2 bytes if `compactWork`, and 8 if not. -/
def KeepsWork (compactWork : Bool) (e : Exchange) : Prop := e.compactWork = compactWork

/-- Sampling field elements leaves the stream and the width of the nonces as they were. -/
theorem fields_keeps (O : blake3.Tables) :
    ∀ (k : ℕ) {e e' : Exchange} {r : List F128}, (Bitz.fields k).result O e = .ok (r, e') →
      e'.bytes = e.bytes ∧ e'.compactWork = e.compactWork
  | 0, _, _, _, h => by
    rw [Bitz.fields, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨rfl, rfl⟩
  | k + 1, e, e', r, h => by
    obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ p, (e.transcript.sample 16).runTables O = p := ⟨_, rfl⟩
    rw [result_fields_succ O k e hs] at h
    obtain ⟨rest, s, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact fields_keeps O k (e := { e with transcript := sampled }) hrest

/-- The search for a prime leaves the stream and the width of the nonces as they were. -/
theorem prime_keeps (O : blake3.Tables) (earlier : List ℕ) :
    ∀ (n : ℕ) {e e' : Exchange} {p : ℕ}, (Bitz.prime earlier n).result O e = .ok (p, e') →
      e'.bytes = e.bytes ∧ e'.compactWork = e.compactWork
  | 0, _, _, _, h => by
    rw [Bitz.prime, Step.result_refuse] at h
    exact absurd h (by simp)
  | n + 1, e, e', p, h => by
    obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ q, (e.transcript.sample 8).runTables O = q := ⟨_, rfl⟩
    rw [result_prime_succ O earlier n e hs] at h
    split at h
    · rw [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact ⟨rfl, rfl⟩
    · exact prime_keeps O earlier n (e := { e with transcript := sampled }) h

/-- **The primes write nothing.** -/
theorem writes_primes (O : blake3.Tables) (attempts : ℕ) (cw : Bool) :
    ∀ (count : ℕ) (found : List ℕ), Writes O (Bitz.primes attempts count found) (KeepsWork cw) 0
  | 0, found => Writes.pure _ _
  | count + 1, found => by
    rw [Bitz.primes]
    refine (Writes.bind (n := 0) (fun e he a e' hp => ?_)
      fun next => writes_primes O attempts cw count _).of_eq rfl
    obtain ⟨hbytes, hcw⟩ := prime_keeps O found attempts hp
    exact ⟨by rw [KeepsWork, hcw]; exact he, by simp [hbytes]⟩

/-- **Sending a message writes its bytes.** -/
theorem writes_bytes (O : blake3.Tables) (cw : Bool) (message : List UInt8) :
    Writes O (honestBytes message) (KeepsWork cw) message.length := by
  intro e he
  exact Ensures.of_ok (result_honestBytes O message e) ⟨he, by simp⟩

/-- **An integer is its width in bytes.** -/
theorem writes_integer (O : blake3.Tables) (cw : Bool) (width v : ℕ) :
    Writes O (honestInteger width v) (KeepsWork cw) width := by
  intro e he
  exact Ensures.of_ok (result_honestInteger O width v e) ⟨he, by simp⟩

/-- **Integers are their widths in bytes.** -/
theorem writes_integers (O : blake3.Tables) (cw : Bool) (width bound : ℕ) :
    ∀ (count : ℕ) (vs : List ℕ),
      Writes O (honestIntegers width bound count vs) (KeepsWork cw) (count * width)
  | 0, _ => (Writes.pure _ _).of_eq (by simp)
  | count + 1, vs => by
    rw [honestIntegers]
    refine (Writes.bind (writes_integer O cw width _) fun first =>
      Writes.ite (Writes.refuse _ _) (Writes.bind (writes_integers O cw width bound count _)
        fun _ => Writes.pure _ _)).of_eq ?_
    ring

/-- **A field element is 16 bytes.** -/
theorem writes_field (O : blake3.Tables) (cw : Bool) (v : F128) :
    Writes O (honestField v) (KeepsWork cw) 16 := by
  intro e he
  exact Ensures.of_ok (result_honestField O v e) ⟨he, by simp [fieldBytes]⟩

/-- **A block of challenges writes a nonce**, unless it is empty. -/
theorem writes_challenge (O : blake3.Tables) (cw : Bool) (coordinates : ℕ) :
    Writes O (honestChallenge O coordinates) (KeepsWork cw)
      (if coordinates = 0 then 0 else Bitz.nonceWidth cw) := by
  unfold honestChallenge
  split
  · rename_i h0
    exact (Writes.pure _ _).of_eq (by simp)
  · refine Writes.get_bind fun s hs => ?_
    split
    · rename_i h
      obtain ⟨hlength, -⟩ := Classical.choose_spec h
      split
      · rename_i checked hchecked
        refine Ensures.bind (Ensures.of_ok (Pallas.result_set _ s) (post := fun _ e1 =>
          e1.bytes = s.bytes ++ Classical.choose h ∧ e1.compactWork = s.compactWork)
          ⟨rfl, rfl⟩) fun _ e1 ⟨hb1, hc1⟩ a e2 hp => ?_
        obtain ⟨hb2, hc2⟩ := fields_keeps O coordinates hp
        refine ⟨by rw [KeepsWork, hc2, hc1]; exact hs, ?_⟩
        simp only [stream_bytes]
        rw [hb2, hb1, List.length_append, hlength, nonceWidth, Bitz.nonceWidth, ← hs]
      · intro a e' hp
        rw [Pallas.result_throw] at hp
        exact absurd hp (by simp)
    · intro a e' hp
      rw [Pallas.result_throw] at hp
      exact absurd hp (by simp)

/-- **One challenge writes a nonce.** -/
theorem writes_scalar (O : blake3.Tables) (cw : Bool) :
    Writes O (honestScalar O) (KeepsWork cw) (Bitz.nonceWidth cw) :=
  (Writes.bind (writes_challenge O cw 1) fun _ => Writes.pure _ _).of_eq (by simp)

/-- **A round writes two field elements and a nonce.** -/
theorem writes_round (O : blake3.Tables) (cw : Bool) (masks : ℕ → F128) (q : _root_.Polynomial F128)
    (y : F128) (word : ℕ) :
    Writes O (honestRoundStep O masks q y word) (KeepsWork cw) (32 + Bitz.nonceWidth cw) :=
  (Writes.bind (writes_field O cw _) fun _ => Writes.bind (writes_field O cw _) fun _ =>
    Writes.bind (writes_scalar O cw) fun _ => Writes.pure _ _).of_eq (by ring)

/-- **The rounds write two field elements and a nonce each.** -/
theorem writes_rounds (O : blake3.Tables) (cw : Bool) (masks : ℕ → F128) :
    ∀ (count : ℕ) (left right : ℕ → F128) (ys : List F128) (word : ℕ),
      Writes O (honestRoundsStep O masks count left right ys word) (KeepsWork cw)
        (count * (32 + Bitz.nonceWidth cw))
  | 0, _, _, _, _ => (Writes.pure _ _).of_eq (by simp)
  | count + 1, left, right, ys, word => by
    rw [honestRoundsStep]
    exact (Writes.bind (writes_round O cw masks _ _ word) fun _ =>
      Writes.bind (writes_rounds O cw masks count _ _ _ _) fun _ => Writes.pure _ _).of_eq
      (by ring)

/-- **A layer writes its rounds, the two children, the two differences, and two nonces.** -/
theorem writes_layer (O : blake3.Tables) (cw : Bool) (masks below : ℕ → F128) (count : ℕ)
    (ys : List F128) (word start : ℕ) :
    Writes O (honestLayerStep O masks below count ys word start) (KeepsWork cw)
      (count * (32 + Bitz.nonceWidth cw) + 64 + 2 * Bitz.nonceWidth cw) := by
  unfold honestLayerStep
  exact (Writes.bind (writes_rounds O cw masks count _ _ ys word) fun _ =>
    Writes.bind (writes_field O cw _) fun _ => Writes.bind (writes_field O cw _) fun _ =>
      Writes.bind (m := 32 + Bitz.nonceWidth cw) (writes_scalar O cw) fun tau =>
        Writes.ite (Writes.refuse _ _)
          ((Writes.bind (writes_field O cw _) fun _ => Writes.bind (writes_field O cw _) fun _ =>
            Writes.bind (writes_scalar O cw) fun _ => Writes.pure _ _).of_eq (by ring))).of_eq
    (by ring)

/-- **The layers write what each layer writes.** -/
theorem writes_layers (O : blake3.Tables) (cw : Bool) (masks leaves : ℕ → F128) :
    ∀ (counts : List ℕ) (ys : List F128) (word start : ℕ),
      Writes O (honestLayersStep O masks leaves counts ys word start) (KeepsWork cw)
        (counts.sum * (32 + Bitz.nonceWidth cw) + counts.length * (64 + 2 * Bitz.nonceWidth cw))
  | [], _, _, _ => (Writes.pure _ _).of_eq (by simp)
  | count :: counts, ys, word, start => by
    rw [honestLayersStep]
    exact (Writes.bind (writes_layer O cw masks _ count ys word start) fun _ =>
      Writes.bind (writes_layers O cw masks leaves counts _ _ _) fun _ =>
        Writes.pure _ _).of_eq (by simp only [List.sum_cons, List.length_cons]; ring)

/-- **The honest exchange writes what the key gives the reduction stream**: the layout's integers,
a nonce for the root point, and the masks of the product tree's transcript with their nonces. -/
theorem writes_exchange (O : blake3.Tables) (cw : Bool) (attempts : ℕ) (layout : BitzLayout)
    (fits : List ℕ → Bool) (x : Inputs) (bit : ℕ → Bool) (masks : ℕ → F128) :
    Writes O (honestExchange O attempts layout fits x bit masks) (KeepsWork cw)
      (layout.integerBytes + Bitz.nonceWidth cw + layout.gkr.proofLength (Bitz.nonceWidth cw)) := by
  unfold honestExchange
  have hw := (Writes.bind (writes_integers O cw (divCeil layout.foldBits 8) (2 ^ layout.foldBits)
    layout.folds (honestFolds layout x bit)) fun folds =>
    Writes.bind (writes_integers O cw 3 (2 ^ 24) 1 [honestBridgeQuotient layout x bit]) fun bridge =>
      Writes.bind (writes_primes O attempts cw 3 []) fun primes =>
        Writes.bind (writes_integers O cw 3 (2 ^ 24) 5 (honestQuotients layout x bit primes))
          fun quotients =>
          Writes.ite (c := (!fits folds) = true) (Writes.refuse _ _)
            (Writes.bind (writes_challenge O cw (layout.grid.logColumns + 2)) fun point =>
              Writes.bind (writes_layers O cw (clip (maskWords layout.grid) masks)
                  (leafTable (Powers.new (· * ·)) layout x
                    ⟨folds, bridge.headD 0, primes, quotients, point, [], []⟩ bit)
                  (layerRounds layout.grid) point.reverse 0 (2 * (layerRounds layout.grid).sum))
                fun layers =>
                Writes.bind (writes_challenge O cw (4 * (layout.grid.logRows + 1))) fun batch =>
                  Writes.pure (KeepsWork cw)
                    (Messages.mk folds (bridge.headD 0) primes quotients point layers batch)))
  refine hw.of_eq ?_
  obtain ⟨hwords, hlayers⟩ := layerRounds_gkr layout
  have hhalf : layout.gkr.roundWords / 2 = (layerRounds layout.grid).sum := by omega
  rw [MaskLayout.proofLength, hhalf, ← hwords, ← hlayers]
  simp only [show layout.grid.logColumns + 2 ≠ 0 by omega,
    show 4 * (layout.grid.logRows + 1) ≠ 0 by omega, ↓reduceIte, BitzLayout.integerBytes]
  ring


/-- The honest prover starts from an empty stream, with the key's width of the nonces. -/
theorem honestStart_bytes (O : blake3.Tables) (key : Key) (layout : BitzLayout) (proof : Proof)
    (circuit : Transcript) :
    (honestStart O key layout proof circuit).bytes = []
      ∧ (honestStart O key layout proof circuit).compactWork = key.relation.compactWork := by
  unfold honestStart
  exact ⟨rfl, rfl⟩

/-- **The honest exchange from its start writes the key's reduction stream**, when it accepts:
`BinaryMasks.proofLengths … |>.reduction` bytes, for the key's layout. -/
theorem length_honestExchange (O : blake3.Tables) (key : Key) (layout : BitzLayout)
    (proof : Proof) (circuit : Transcript) (attempts : ℕ) (fits : List ℕ → Bool) (x : Inputs)
    (bit : ℕ → Bool) (masks : ℕ → F128) {m : Messages} {last : Exchange}
    (h : (honestExchange O attempts layout fits x bit masks).result O
      (honestStart O key layout proof circuit) = .ok (m, last)) :
    last.bytes.length = ((BinaryMasks.ofLayout layout key.relation.binaryArity).proofLengths layout
      key.relation.binaryGates key.relation.compactWork).reduction := by
  obtain ⟨hbytes, hcw⟩ := honestStart_bytes O key layout proof circuit
  have hlen := (writes_exchange O key.relation.compactWork attempts layout fits x bit masks).length
    hcw h
  simp only [stream_bytes, hbytes, List.length_nil, Nat.zero_add] at hlen
  rw [hlen, BinaryMasks.proofLengths]
  rfl

end PQZcash.Hinoki.Complete.BitzExchange
