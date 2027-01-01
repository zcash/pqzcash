module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Shared
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Start
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Switch

@[expose] public section

/-!
# Reading the committed message during the ring switch

Each block or preceding work digest exposes a transcript holding the
proof's commitment. Use the opening's stability result at that query.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join

variable {M : StageModel}

variable {key : Key} {A : Adversary} {O : blake3.Tables}

/-! ## The states of the stage hold the proof's commitment -/

/-- **A transcript that extends the start of the sixth stage holds the proof's commitment.** -/
theorem holdsProof_of_start {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compactWork : Bool} {t : Transcript}
    (hcontext : t.context = .ringSwitch)
    (hprefix : (start context proof grid frame compactWork).transcript.history <+: t.history) :
    HoldsProof proof t := by
  obtain ⟨more, hmore⟩ := hprefix
  obtain ⟨tcontext, thistory⟩ := t
  dsimp only at hcontext hmore
  subst hcontext
  have hhistory : thistory
      = (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed
        ++ ([Transcript.Entry.absorbed proof.reduction] ++ more) := by
    rw [← hmore]
    change (([] : List Transcript.Entry)
      ++ (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed)
      ++ [Transcript.Entry.absorbed proof.reduction] ++ more = _
    rw [List.nil_append, List.append_assoc]
  rw [hhistory]
  exact holdsProof_bitz (Or.inr rfl) context proof grid frame compactWork _

/-! ## The reading at a first touch -/

/-- **The reading before the first query of a block**, from a valid state that holds the
proof's commitment: it is the committed message of the run, or one of the eight events of two
queries happened. The first query of the block is a sample from the state after some of the
samples before it. -/
theorem message_or_pair_of_inBlock {proof : Proof}
    (stable : M.Stable key A O proof)
    {s : Transcript} (hs : s.Valid)
    (hholds : ∀ blocks : List Block, HoldsProof proof (afterSamples s blocks)) {count : ℕ}
    {after : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1} {before : blake3.Log}
    (hlog : M.log key A O = after ++ x :: before) (hx : InBlock count s x.1) :
    M.read key before s = M.message key A O ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  obtain ⟨blocks, -, hquery⟩ := hx
  obtain ⟨z, r⟩ := x
  dsimp only at hquery
  subst hquery
  have hvalid := valid_afterSamples hs blocks
  have hself : HoldsProof proof s := hholds []
  exact stable hvalid (hholds blocks) (.inl ⟨16, by norm_num, rfl⟩)
    hlog rfl List.mem_cons_self hself

/-- **The reading before a block behind a proof of work is first touched**, for a valid
transcript whose later states hold the proof's commitment: it is the committed message of the
run, or one of the eight events of two queries happened. -/
theorem message_or_pair_of_touchesWork {proof : Proof}
    (stable : M.Stable key A O proof) {t : Transcript}
    (ht : t.Valid) (hholds : HoldsProof proof t)
    (hlater : ∀ (nonce : UInt64) (blocks : List Block),
      HoldsProof proof (afterSamples (afterWork t nonce) blocks))
    {bits count : ℕ} {nonce : UInt64} {after : blake3.Log}
    {x : Σ x : blake3.Query, blake3.range x.1} {before : blake3.Log}
    (hlog : M.log key A O = after ++ x :: before)
    (htouch : TouchesWork bits count before (t, nonce) x.1) :
    M.read key before (afterWork t nonce) = M.message key A O
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  rcases htouch with hblock | ⟨digest, hdigest, hwork⟩
  · exact message_or_pair_of_inBlock stable (valid_afterWork ht nonce) (hlater nonce)
      hlog hblock
  · -- The work for a digest that the log has: the binding points are before the digest.
    obtain ⟨z, r⟩ := x
    dsimp only at hwork
    subst hwork
    exact stable ht hholds (.inr rfl) hlog rfl (List.mem_cons_of_mem _ hdigest) (hlater nonce [])

/-- **The reading of the message is right where a block of the stage is first touched**, or one of
the eight events of two queries happened. Take a proof that the key's decoder returned for the bytes
of the run, and a transcript `from` of the ring switch that extends the start of the sixth stage for
that proof. Then the reading `M.read key` gives the committed message of the run for the
log before the first touch of a block of any valid transcript that extends `from`. -/
theorem reads_message {proof : Proof}
    (stable : M.Stable key A O proof)
    (context : Vector UInt8 32) (grid : Grid) (frame : Vector UInt8 6) (compactWork : Bool)
    {from' : Transcript} (hcontext : from'.context = .ringSwitch)
    (hprefix : (start context proof grid frame compactWork).transcript.history
      <+: from'.history) :
    Reads (M.ordered key A) O
        (fun before t => (Pure.pure (M.read key before t) : Blake3Comp (List F128))) from'
        (M.message key A O)
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  by_cases hevent : ∃ B ∈ pairEvents, B (M.log key A O)
  · exact Or.inr hevent
  refine Or.inl ⟨fun t nonce count ht htcontext htprefix after x before hlog htouch => ?_,
    fun s count hs hscontext hsprefix after x before hlog hx => ?_⟩
  · -- A later state of `t` extends `from'`, so it holds the commitment.
    have hholds : ∀ more : List Transcript.Entry,
        HoldsProof proof ⟨t.context, t.history ++ more⟩ := fun more =>
      holdsProof_of_start (htcontext.trans hcontext)
        ((hprefix.trans htprefix).trans (List.prefix_append _ _))
    have hlater : ∀ (nonce : UInt64) (blocks : List Block),
        HoldsProof proof (afterSamples (afterWork t nonce) blocks) := by
      intro nonce blocks
      have h := hholds ([Transcript.Entry.absorbed (encodeU64 nonce.toNat)]
        ++ blocks.map fun block =>
          Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList)
      have hstate : afterSamples (afterWork t nonce) blocks
          = ⟨t.context, t.history ++ ([Transcript.Entry.absorbed (encodeU64 nonce.toNat)]
            ++ blocks.map fun block =>
              Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList)⟩ :=
        BitzTie.transcript_eq (context_afterSamples _ _)
          (by rw [history_afterSamples]; exact List.append_assoc _ _ _)
      rw [hstate]
      exact h
    have hself : HoldsProof proof t := by
      have h := hholds []
      rwa [List.append_nil] at h
    exact Answers.pure _ _ ((message_or_pair_of_touchesWork stable ht hself hlater hlog
      htouch).resolve_right hevent)
  · have hholds : ∀ blocks : List Block, HoldsProof proof (afterSamples s blocks) := by
      intro blocks
      refine holdsProof_of_start (context := context) (grid := grid) (frame := frame)
        (compactWork := compactWork)
        ((context_afterSamples s blocks).trans (hscontext.trans hcontext)) ?_
      rw [history_afterSamples]
      exact (hprefix.trans hsprefix).trans (List.prefix_append _ _)
    exact Answers.pure _ _
      ((message_or_pair_of_inBlock stable hs hholds hlog hx).resolve_right hevent)

end PQZcash.Hinoki.Composition.RingSwitchTie
