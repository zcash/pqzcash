module

public import PQZcash.Hinoki.Common.Frames
public import PQZcash.Hinoki.Encoding.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Exchange

@[expose] public section

/-!
# The BitZ digest in the S1 ring-switch header

A successful BitZ exchange has a fixed-width run of masked folds.
Restore the zero seed and recover the folds from their single message.
Use the exchange reader to recover the reduction stream. This separates
deterministic framing from the cost of a collision of two 32-byte digests.
-/

namespace PQZcash.Hinoki.Common.Wire

open CompPoly CompPoly.Bytes Encoding Composition.BitzTie
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Transcript (Entry)

def restoreSeed (xs : History) : History :=
  xs.take 2 ++ .absorbed (Vector.replicate 32 0).toList :: xs.drop 2

def bitzHeader (r : Relation) (layout : BitzLayout) (frame : Vector UInt8 6)
    (ctx : Digest) (proof : Proof) : History :=
  (Bitz.header ctx proof layout.grid frame r.compactWork).map Entry.absorbed

variable {r : Relation} {layout : BitzLayout} {frame : Vector UInt8 6}
  {ctx ctx' : Digest} {proof proof' : Proof} {xs ys : History}

theorem length_prefix : (bitzHeader r layout frame ctx proof).length = header r := by
  cases e : r.compactWork <;> simp [bitzHeader, Bitz.header, header, e]

theorem restore_prefix (hs : proof.mixerSeed = Vector.replicate 32 0) (tail : History) :
    restoreSeed (withoutSeed (bitzHeader r layout frame ctx proof ++ tail)) =
      bitzHeader r layout frame ctx proof ++ tail := by
  simp only [restoreSeed, withoutSeed, bitzHeader, Bitz.header, List.map_append, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, hs]

def Folded (r : Relation) (layout : BitzLayout) (frame : Vector UInt8 6)
    (ctx : Digest) (proof : Proof) (xs : History) : Prop :=
  ∃ (fb : List (List UInt8)) (tail : History), fb.length = layout.folds ∧
    (∀ b ∈ fb, b.length = divCeil layout.foldBits 8) ∧
    xs = bitzHeader r layout frame ctx proof ++ (fb.map Entry.absorbed ++ tail)

theorem groupAt_eq {pre blocks : History} {i n : ℕ} (hp : pre.length = i)
    (hb : blocks.length = n) (tail : History) :
    groupAt (pre ++ (blocks ++ tail)) i n = pre ++ grouped blocks :: tail := by
  rw [groupAt, List.take_left' hp, List.drop_left' hp, List.take_left' hb,
    ← List.drop_drop, List.drop_left' hp, List.drop_left' hb]

theorem reduction_inj (hx : Folded r layout frame ctx proof xs)
    (hy : Folded r layout frame ctx' proof' ys)
    (hs : proof.mixerSeed = Vector.replicate 32 0)
    (hs' : proof'.mixerSeed = Vector.replicate 32 0)
    (eq : reduction r layout.folds xs = reduction r layout.folds ys) :
    bitzHeader r layout frame ctx proof = bitzHeader r layout frame ctx' proof' ∧ xs = ys := by
  obtain ⟨fb, tail, count, hw, rfl⟩ := hx
  obtain ⟨fb', tail', count', hw', rfl⟩ := hy
  unfold reduction at eq
  rw [groupAt_eq length_prefix ((List.length_map ..).trans count),
      groupAt_eq length_prefix ((List.length_map ..).trans count')] at eq
  have h := congrArg restoreSeed eq
  rw [restore_prefix hs, restore_prefix hs'] at h
  obtain ⟨front, rest⟩ := List.append_inj h (length_prefix.trans length_prefix.symm)
  obtain ⟨blocks, rfl⟩ := List.cons.inj rest
  rw [front, grouped_inj hw hw' (count.trans count'.symm) blocks]
  exact ⟨rfl, rfl⟩

variable {O : blake3.Tables} {attempts : ℕ} {fits : List ℕ → Bool}
  {e last : Bitz.Exchange} {m : Bitz.Messages}

private theorem folds_of_bind {k : List ℕ → Bitz.Step Bitz.Messages}
    (h : (Bitz.integers (divCeil layout.foldBits 8) (2 ^ layout.foldBits) layout.folds
      >>= k).result O e = .ok (m, last))
    (he : e.transcript.history = bitzHeader r layout frame ctx proof)
    (hk : ∀ v, BitzReads (k v)) : Folded r layout frame ctx proof last.transcript.history := by
  obtain ⟨v, mid, hf, hrest⟩ := Step.of_result_bind h
  obtain ⟨fb, hw, rfl, grew⟩ := grew_integers (Q := Step.asked _ O e) ⟨hf, fun _ hx => hx⟩
  obtain ⟨tail, ht⟩ := ((hk _).grows O _ _ _ hrest).2
  have count := (Bitz.of_integers hf).1
  rw [List.length_map] at count
  refine ⟨fb, tail, count, hw, ?_⟩
  change mid.transcript.history ++ tail = last.transcript.history at ht
  rw [← ht, grew.transcript, ← he, List.append_assoc]

theorem folded_exchange (h : (Bitz.exchange attempts layout fits).result O e = .ok (m, last))
    (he : e.transcript.history = bitzHeader r layout frame ctx proof) :
    Folded r layout frame ctx proof last.transcript.history := by
  unfold Bitz.exchange at h
  refine folds_of_bind h he fun _ => Reads.bind (reads_bitzIntegers _ _ _) fun _ =>
    Reads.bind (reads_bitzPrimes _ _ _) fun _ => Reads.bind (reads_bitzIntegers _ _ _) fun _ => ?_
  split
  · exact Reads.refuse
  · exact Reads.bind (reads_bitzChallenge _) fun _ => Reads.bind (reads_bitzLayers _) fun _ =>
      Reads.bind (reads_bitzChallenge _) fun _ => Reads.ended _ _ fun _ _ _ _ h => by
        rw [Step.result_refuse] at h
        cases h

/-- The fit test only rejects. This lets us compare successful runs
even when the Pallas and bit-sumcheck claims used in the tests differ. -/
private theorem erase_fits (h : (Bitz.exchange attempts layout fits).result O e = .ok (m, last)) :
    (Bitz.exchange attempts layout (fun _ => true)).result O e = .ok (m, last) := by
  unfold Bitz.exchange at h ⊢
  obtain ⟨_, _, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₄, h⟩ := Step.of_result_bind h
  rw [Step.result_bind, h₁]
  dsimp only
  rw [Step.result_bind, h₂]
  dsimp only
  rw [Step.result_bind, h₃]
  dsimp only
  rw [Step.result_bind, h₄]
  split at h
  · rw [Step.result_refuse] at h
    cases h
  · exact h

def initial (r : Relation) (layout : BitzLayout) (frame : Vector UInt8 6)
    (ctx : Digest) (proof : Proof) : Bitz.Exchange :=
  ⟨⟨.fp64Reduction, bitzHeader r layout frame ctx proof⟩, proof.reduction, r.compactWork⟩

structure Finished (O : blake3.Tables) (attempts : ℕ) (r : Relation) (layout : BitzLayout)
    (frame : Vector UInt8 6) (ctx : Digest) (proof : Proof) (xs : History) : Prop where
  seed : proof.mixerSeed = Vector.replicate 32 0
  run : ∃ m last, (Bitz.exchange attempts layout (fun _ => true)).result O
    (initial r layout frame ctx proof) = .ok (m, last) ∧ last.transcript.history = xs

theorem finished_of_runExchange {t : Transcript} {done : Bitz.Output}
    (hs : proof.mixerSeed = Vector.replicate 32 0)
    (h : (Bitz.runExchange attempts layout fits frame r.compactWork proof t).runTables O =
      .ok done) : Finished O attempts r layout frame done.context proof done.transcript.history := by
  rw [Bitz.runTables_runExchange] at h
  generalize (t.sample 32).runTables O = first at h
  obtain ⟨context, sampled⟩ := first
  dsimp only at h
  split at h
  · rename_i m last run
    cases h
    exact ⟨hs, m, last, erase_fits run, rfl⟩
  · cases h

theorem stream_eq_of_frame (h : Finished O attempts r layout frame ctx proof xs)
    (h' : Finished O attempts r layout frame ctx' proof' ys)
    (eq : reduction r layout.folds xs = reduction r layout.folds ys) :
    proof.reduction = proof'.reduction := by
  obtain ⟨_, _, hr, rfl⟩ := h.run
  obtain ⟨_, _, hr', rfl⟩ := h'.run
  obtain ⟨front, hist⟩ := reduction_inj (folded_exchange hr rfl) (folded_exchange hr' rfl)
    h.seed h'.seed eq
  have start : bitzFrame.Agree (initial r layout frame ctx proof)
      (initial r layout frame ctx' proof') := ⟨by simp only [initial, front], rfl⟩
  exact (reads_bitzExchange attempts layout _).bytes_eq start hr hr' hist
    (bytes_of_bitzExchange hr) (bytes_of_bitzExchange hr')

def ringHistory (r : Relation) (layout : BitzLayout) (frame : Vector UInt8 6)
    (ctx : Digest) (proof : Proof) (tail : History) : History :=
  (RingSwitch.start ctx proof layout.grid frame r.compactWork).transcript.history ++ tail

theorem ring_eq (d : Digest) (tail : History) :
    ring r d (ringHistory r layout frame ctx proof tail) =
      withoutSeed (bitzHeader r layout frame ctx proof) ++
        .absorbed d.toList :: traces (ringHistory r layout frame ctx proof tail).length tail := by
  have eq : ringHistory r layout frame ctx proof tail =
      bitzHeader r layout frame ctx proof ++ .absorbed proof.reduction :: tail := by
    simp [ringHistory, RingSwitch.start, Transcript.absorbAll, Transcript.new,
      Transcript.absorb, bitzHeader]
  rw [ring, eq]
  rw [List.take_left' length_prefix, ← List.drop_drop, List.drop_left' length_prefix]
  rfl

theorem ring_digest_eq {d d' : Digest} {tail tail' : History}
    (eq : ring r d (ringHistory r layout frame ctx proof tail) =
      ring r d' (ringHistory r layout frame ctx' proof' tail')) : d = d' := by
  rw [ring_eq, ring_eq] at eq
  obtain ⟨-, rest⟩ := List.append_inj eq (by simp [withoutSeed, length_prefix])
  exact Vector.toList_inj.mp (Entry.absorbed.inj (List.cons.inj rest).1)

/-- The concrete digest is computed on precisely the domain-separated
input of the completed exchange. The fallback on a failed recomputation
is outside this statement. -/
theorem of_reductionDigest {key : Key} {inputs bytes params d}
    (hl : key.bitz? = some layout)
    (hd : reductionDigest key inputs bytes params layout.folds = some d) :
    ∃ proof ctx xs, decodeProof? params.shape bytes = some proof ∧
      Finished (oracle key layout.folds none 0 (Thunk.mk fun _ => Vector.replicate 32 0))
        Bitz.primeAttempts key.relation layout key.frame ctx proof xs ∧
      d = Hash.Blake2s.digest (personal 'S')
        (input .fp64Reduction (reduction key.relation layout.folds xs) none) := by
  unfold reductionDigest at hd
  obtain ⟨proof, hp, hd⟩ := Option.bind_eq_some_iff.mp hd
  iterate 3 obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hl', hd⟩ := Option.bind_eq_some_iff.mp hd
  cases hl'.symm.trans hl
  obtain ⟨out, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
  have ok {α β} {x : Except α β} {y} (h : x.toOption = some y) : x = .ok y := by
    cases x <;> simp [Except.toOption] at h ⊢
    exact h
  refine ⟨proof, out.context, out.transcript.history, hp,
    finished_of_runExchange (of_decodeProof hp).2.1 (ok hr), ?_⟩
  exact (Option.some.inj hd).symm.trans (by simp only [input, body, Option.elim, List.append_nil, domain])

/-- A single raw transcript oracle. The first coordinate is constant,
so separation comes entirely from the bytes submitted to the oracle. -/
def raw (bytes : List UInt8) : Context × List UInt8 := (.circuitProof, bytes)

def digestInput (r : Relation) (layout : BitzLayout) (xs : History) :=
  raw (input .fp64Reduction (reduction r layout.folds xs) none)

theorem digestInput_ne (h : Finished O attempts r layout frame ctx proof xs)
    (h' : Finished O attempts r layout frame ctx' proof' ys)
    (hx : Sized (reduction r layout.folds xs)) (hy : Sized (reduction r layout.folds ys))
    (ne : proof.reduction ≠ proof'.reduction) :
    digestInput r layout xs ≠ digestInput r layout ys := by
  intro heq
  have hn : Request none := by simp [Request]
  exact ne (stream_eq_of_frame h h' (input_inj hx hy hn hn (congrArg Prod.snd heq)).2.1)

/-- Two different streams, checked under common tables, with equal
ring-switch hash inputs. Both handoff lookups must appear in the log. -/
def HandoffFailure (log : blake3.Log) : Prop :=
  ∃ O attempts r layout frame ctx ctx' proof proof' xs ys, ∃ (b b' : Block), ∃ tail tail' a a',
    Finished O attempts r layout frame ctx proof xs ∧
    Finished O attempts r layout frame ctx' proof' ys ∧ proof.reduction ≠ proof'.reduction ∧
    Sized (reduction r layout.folds xs) ∧ Sized (reduction r layout.folds ys) ∧
    ⟨⟨.transcript, digestInput r layout xs⟩, b⟩ ∈ log ∧
    ⟨⟨.transcript, digestInput r layout ys⟩, b'⟩ ∈ log ∧
    Request a ∧ Request a' ∧
    let left := ring r (Transcript.half b) (ringHistory r layout frame ctx proof tail)
    let right := ring r (Transcript.half b') (ringHistory r layout frame ctx' proof' tail')
    Sized left ∧ Sized right ∧ input .ringSwitch left a = input .ringSwitch right a'

theorem HandoffFailure.collision {log : blake3.Log} (h : HandoffFailure log) :
    log.HasProjCollision .transcript Transcript.half := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, run', ne, hx, hy,
    l, l', ha, ha', hleft, hright, eq⟩ := h
  exact ⟨_, _, _, _, digestInput_ne run run' hx hy ne,
    ring_digest_eq (input_inj hleft hright ha ha' eq).2.1, l, l'⟩

open scoped ENNReal

/-- Adaptive birthday bound, with the handoff calls included in q. -/
theorem handoff_prob_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | HandoffFailure y.2} ≤
      (q .transcript).choose 2 / 2 ^ 256 := by
  have hcard : (Fintype.card (blake3.range .transcript) : ℝ≥0∞) = 2 ^ 256 * 2 ^ 256 := by
    change ((Fintype.card Block : ℕ) : ℝ≥0∞) = 2 ^ 256 * 2 ^ 256
    rw [card_vector_uint8]; norm_num
  refine le_trans ((A.runRandom []).toOuterMeasure.mono
    (s₂ := {y | y.2.HasProjCollision .transcript Transcript.half})
    (fun _ h => HandoffFailure.collision h)) ?_
  refine (projCollision_prob_le hq .transcript Transcript.half
    (m := 2 ^ 256) (fun c => (Transcript.ncard_half_fibre c).le)).trans_eq ?_
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]

end PQZcash.Hinoki.Common.Wire
