module

public import PQZcash.Hinoki.Bitz
public import PQZcash.Oracle.Preimage

@[expose] public section

/-!
# From an oracle's answer to a challenge

The lemma of a reduction bounds a set of challenges. The verifier reads a challenge from the
answer to a query of the transcript oracle, which is a block of 64 bytes, so the chance of a
challenge in the set is the chance of an answer that gives one. This file bounds that chance
for each way that Hinoki's verifier reads a challenge.

`Transcript.sample n` reads the first `n` bytes of the answer (`firstBytes`, `sample_fst`).
Every string of `n` bytes is the start of `256 ^ (64 - n)` answers
(`ncard_firstBytes_fibre_le`).

| The challenge | Read by | A set of `n` has chance at most |
| --- | --- | --- |
| an element of the field with `2 ^ 128` elements | `fieldOfBlock` | `n / 2 ^ 128` |
| an element of the extension of the fp64 field | `fq2OfBlock?` | `n / 2 ^ 128` |
| an element of the Pallas base field | `pallasOfBlock` | `n * (2 ^ 512 / p + 1) / 2 ^ 512` |
| a context or a seed of 32 bytes | `Transcript.half` | `n / 2 ^ 256` |

The bounds are `uniform_fieldOfBlock_le`, `uniform_fq2OfBlock_le`, `uniform_pallasOfBlock_le`
and `uniform_half_le`. In the third, `p` is the order of the field, and the division is of
natural numbers: 64 bytes are reduced modulo `p`, and a residue has at most that many of them.

## The verifier's own sampling

* `result_fields`: a block of challenges of the BitZ reduction (`Bitz.fields`) is `blockOf`: each
  element is `fieldOfBlock` of the answer to the query of its sample, at the state that the
  samples before it left.
* `result_sample`: a sample of 16 bytes, taken as a step, gives its bytes and leaves the state
  with the sample at its end. A challenge of the bit sumcheck (`BitSumcheck.challenge`) samples
  until the bytes are an element (`fq2OfBlock?`). The samples before the last were not elements,
  and the transcript holds them, so the last sample is a query of its own. Each sample is in a
  set of `n` elements with chance at most `n / 2 ^ 128`: sampling again costs nothing but the
  queries.
* `result_challenge`: a Pallas challenge (`Pallas.challenge`) is `pallasOfBlock` of the answer to
  the query of its sample.
* `sample_half`: a context or a seed is the first half of the answer.

## What is proved

The four bounds, and the statements about the verifier's sampling. The primes of the BitZ
reduction and the positions of BEEP's queries are not treated: a prime is the first of several
candidates that passes a test, and the positions of a level are several answers together.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## What a sample reads -/

/-- The first `n` bytes of an answer: what `Transcript.sample` reads. -/
def firstBytes (n : ℕ) (hn : n ≤ 64) (block : Block) : Vector UInt8 n :=
  Vector.ofFn fun i : Fin n => block[i.val]

/-- A sample of `n` bytes is the first `n` bytes of the answer to its query. -/
theorem sample_fst (O : blake3.Tables) (t : Transcript) (n : ℕ) (hn : n ≤ 64) :
    ((t.sample n hn).runTables O).1 = firstBytes n hn (O .transcript (t.sampleQuery n)) := rfl

/-- There are `256 ^ 64` answers. -/
theorem card_block : Fintype.card Block = 256 ^ 64 := card_vector_uint8 64

/-- At most `256 ^ (64 - n)` answers start with the same `n` bytes: the other bytes determine the
answer. -/
theorem ncard_firstBytes_fibre_le (n : ℕ) (hn : n ≤ 64) (c : Vector UInt8 n) :
    {b : Block | firstBytes n hn b = c}.ncard ≤ 256 ^ (64 - n) := by
  let g : Block → Vector UInt8 (64 - n) := fun b =>
    Vector.ofFn fun i : Fin (64 - n) => b[n + i.val]
  have hinj : Set.InjOn g {b : Block | firstBytes n hn b = c} := by
    intro b hb b' hb' hg
    refine Vector.ext fun i hi => ?_
    by_cases h : i < n
    · have h1 := congrArg (fun v : Vector UInt8 n => v[i]) (hb.trans hb'.symm)
      simpa [firstBytes] using h1
    · have h2 := congrArg (fun v : Vector UInt8 (64 - n) => v[i - n]'(by omega)) hg
      simp only [g, Vector.getElem_ofFn] at h2
      have hb : b[i] = b[n + (i - n)]'(by omega) := by congr 1; omega
      have hb' : b'[i] = b'[n + (i - n)]'(by omega) := by congr 1; omega
      rw [hb, hb', h2]
  calc _ ≤ (Set.univ : Set (Vector UInt8 (64 - n))).ncard :=
        Set.ncard_le_ncard_of_injOn g (fun _ _ => Set.mem_univ _) hinj
    _ = 256 ^ (64 - n) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_vector_uint8]

/-- Bytes of a fixed length are determined by the integer that they spell. -/
theorem toList_eq_of_ofListLE_eq {n : ℕ} {v w : Vector UInt8 n}
    (h : ofListLE v.toList = ofListLE w.toList) : v = w := by
  have hv := toListLE_ofListLE v.toList
  have hw := toListLE_ofListLE w.toList
  rw [Vector.length_toList] at hv hw
  exact Vector.toList_inj.mp (hv.symm.trans ((congrArg (toListLE n) h).trans hw))

/-! ## The field with `2 ^ 128` elements -/

/-- The element of the field with `2 ^ 128` elements that an answer gives: the one that its
first 16 bytes spell. -/
def fieldOfBlock (block : Block) : F128 :=
  Bitz.fieldOfBytes (firstBytes 16 (by decide) block).toList

/-- 16 bytes spell one element, and different bytes spell different elements. -/
theorem fieldOfBytes_injective :
    Function.Injective fun v : Vector UInt8 16 => Bitz.fieldOfBytes v.toList := by
  intro v w h
  have hbits : BitVec.ofNat 128 (ofListLE v.toList) = BitVec.ofNat 128 (ofListLE w.toList) :=
    congrArg BF128Ghash.ConcreteBF128Ghash.toBitVec h
  have hlt (u : Vector UInt8 16) : ofListLE u.toList < 2 ^ 128 := by
    have := ofListLE_lt u.toList
    rw [Vector.length_toList] at this
    exact this.trans_eq (by norm_num)
  have hnat := congrArg BitVec.toNat hbits
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt v),
    Nat.mod_eq_of_lt (hlt w)] at hnat
  exact toList_eq_of_ofListLE_eq hnat

/-- At most `256 ^ 48` answers give the same element. -/
theorem ncard_fieldOfBlock_fibre_le (c : F128) :
    {b : Block | fieldOfBlock b = c}.ncard ≤ 256 ^ 48 :=
  ncard_fibre_comp_le (firstBytes 16 (by decide))
    (fun v : Vector UInt8 16 => Bitz.fieldOfBytes v.toList)
    (ncard_firstBytes_fibre_le 16 (by decide))
    fun _ _ h h' => fieldOfBytes_injective (h.trans h'.symm)

/-- **A challenge of the field with `2 ^ 128` elements.** A uniform answer gives an element in a
set of at most `n` elements with probability at most `n / 2 ^ 128`. -/
theorem uniform_fieldOfBlock_le {T : Set F128} {n : ℕ} (hT : T.ncard ≤ n) :
    (uniform Block).toOuterMeasure {b | fieldOfBlock b ∈ T} ≤ (n : ℝ≥0∞) / (2 ^ 128 : ℕ) :=
  uniform_preimage_le_div fieldOfBlock (fun c _ => ncard_fieldOfBlock_fibre_le c) hT
    (by rw [card_block]; norm_num) (by norm_num)

/-- The elements that `count` samples of 16 bytes give, from the transcript `t`: each is
`fieldOfBlock` of the answer to the query of its sample, at the state that the samples before it
left. -/
def blockOf (O : blake3.Tables) (t : Transcript) : ℕ → List F128
  | 0 => []
  | count + 1 =>
    fieldOfBlock (O .transcript (t.sampleQuery 16))
      :: blockOf O ((t.sample 16).runTables O).2 count

/-- The transcript after `count` samples of 16 bytes. -/
def afterBlock (O : blake3.Tables) (t : Transcript) : ℕ → Transcript
  | 0 => t
  | count + 1 => afterBlock O ((t.sample 16).runTables O).2 count

/-- **A block of challenges is read from the answers to the queries of its samples.** The
verifier's `Bitz.fields` gives `blockOf`, and leaves the transcript after the samples. -/
theorem result_fields (O : blake3.Tables) (count : ℕ) (e : Bitz.Exchange) :
    (Bitz.fields count).result O e
      = .ok (blockOf O e.transcript count,
        { e with transcript := afterBlock O e.transcript count }) := by
  induction count generalizing e with
  | zero => rfl
  | succ count ih =>
    have hstep : (Bitz.fields (count + 1)).result O e
        = ((Bitz.fields count >>= fun rest =>
            (Pure.pure (fieldOfBlock (O .transcript (e.transcript.sampleQuery 16)) :: rest) :
              Bitz.Step (List F128))).result O
            { e with transcript := ((e.transcript.sample 16).runTables O).2 }) := rfl
    rw [hstep, Step.result_bind, ih]
    rfl

/-! ## The extension of the fp64 field -/

/-- The element of the extension of the fp64 field that an answer gives, if its first 16 bytes
are one: two coordinates of 8 bytes, each below the order of the fp64 field. -/
def fq2OfBlock? (block : Block) : Option Fq2 :=
  (decode? (firstBytes 16 (by decide) block).toList : Option (Fq2 × List UInt8)).map Prod.fst

/-- 16 bytes that are an element are its encoding, so no other 16 bytes are that element. -/
theorem eq_of_decode?_fq2 {v w : Vector UInt8 16} {c : Fq2}
    (hv : (decode? v.toList : Option (Fq2 × List UInt8)).map Prod.fst = some c)
    (hw : (decode? w.toList : Option (Fq2 × List UInt8)).map Prod.fst = some c) : v = w := by
  have hbytes (u : Vector UInt8 16)
      (hu : (decode? u.toList : Option (Fq2 × List UInt8)).map Prod.fst = some c) :
      u.toList = encode c := by
    obtain ⟨⟨x, rest⟩, hdecode, hx⟩ := Option.map_eq_some_iff.mp hu
    have hx' : x = c := hx
    subst hx'
    have happend := eq_append_of_decode?_fq2 hdecode
    have hlength := congrArg List.length happend
    rw [Vector.length_toList, List.length_append, length_encode_fq2] at hlength
    have hrest : rest = [] := List.length_eq_zero_iff.mp (by omega)
    rw [happend, hrest, List.append_nil]
  exact Vector.toList_inj.mp ((hbytes v hv).trans (hbytes w hw).symm)

/-- At most `256 ^ 48` answers give the same element of the extension. -/
theorem ncard_fq2OfBlock_fibre_le (c : Fq2) :
    {b : Block | fq2OfBlock? b = some c}.ncard ≤ 256 ^ 48 :=
  ncard_fibre_comp_le (firstBytes 16 (by decide))
    (fun v : Vector UInt8 16 => (decode? v.toList : Option (Fq2 × List UInt8)).map Prod.fst)
    (ncard_firstBytes_fibre_le 16 (by decide)) fun _ _ h h' => eq_of_decode?_fq2 h h'

/-- **A challenge of the extension of the fp64 field.** A uniform answer gives an element in a
set of at most `n` elements with probability at most `n / 2 ^ 128`. An answer whose bytes are
not an element gives none, and the verifier samples again, by another query. -/
theorem uniform_fq2OfBlock_le {T : Set Fq2} {n : ℕ} (hT : T.ncard ≤ n) :
    (uniform Block).toOuterMeasure {b | ∃ c ∈ T, fq2OfBlock? b = some c}
      ≤ (n : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
  have hset : {b : Block | ∃ c ∈ T, fq2OfBlock? b = some c} = fq2OfBlock? ⁻¹' (some '' T) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
  rw [hset]
  refine uniform_preimage_le_div fq2OfBlock? (m := 256 ^ 48) ?_
    (by rw [Set.ncard_image_of_injective _ (Option.some_injective _)]; exact hT)
    (by rw [card_block]; norm_num) (by norm_num)
  rintro _ ⟨c, -, rfl⟩
  exact ncard_fq2OfBlock_fibre_le c

/-- A sample taken as a step: its bytes, and the state with the sample at its end. -/
theorem result_sample (O : blake3.Tables) (t : Transcript) :
    Step.result ((get >>= fun t => t.sample 16) : Step Transcript (Vector UInt8 16 × Transcript))
      O t = .ok ((t.sample 16).runTables O, t) := rfl

/-! ## The Pallas base field -/

/-- The Pallas challenge that an answer gives: its 64 bytes as an integer, modulo the order of
the field. -/
def pallasOfBlock (block : Block) : PallasBaseField :=
  Pallas.challengeOf (firstBytes 64 (le_refl 64) block)

/-- A sample of 64 bytes is the whole answer. -/
theorem firstBytes_all (block : Block) : firstBytes 64 (le_refl 64) block = block := by
  refine Vector.ext fun i hi => ?_
  simp [firstBytes]

/-- At most `2 ^ 512 / p + 1` answers give the same Pallas challenge, where `p` is the order of
the field: the answers are the integers below `2 ^ 512`, and a residue modulo `p` has at most
that many of them. -/
theorem ncard_pallasOfBlock_fibre_le (c : PallasBaseField) :
    {b : Block | pallasOfBlock b = c}.ncard ≤ 256 ^ 64 / PALLAS_BASE_CARD + 1 := by
  -- The quotient by `p` of the integer that the answer spells determines the answer, among those
  -- of one residue.
  let g : Block → Fin (256 ^ 64 / PALLAS_BASE_CARD + 1) := fun b =>
    ⟨ofListLE b.toList / PALLAS_BASE_CARD, by
      have hlt := ofListLE_lt b.toList
      rw [Vector.length_toList] at hlt
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)⟩
  have hinj : Set.InjOn g {b : Block | pallasOfBlock b = c} := by
    intro b hb b' hb' hg
    have hmod : ofListLE b.toList % PALLAS_BASE_CARD = ofListLE b'.toList % PALLAS_BASE_CARD := by
      have hcast : ((ofListLE b.toList : ℕ) : PallasBaseField) = (ofListLE b'.toList : ℕ) := by
        have h := hb.trans hb'.symm
        simpa [pallasOfBlock, Pallas.challengeOf, firstBytes_all] using h
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hdiv : ofListLE b.toList / PALLAS_BASE_CARD = ofListLE b'.toList / PALLAS_BASE_CARD :=
      congrArg Fin.val hg
    have hnat : ofListLE b.toList = ofListLE b'.toList := by
      rw [← Nat.div_add_mod (ofListLE b.toList) PALLAS_BASE_CARD,
        ← Nat.div_add_mod (ofListLE b'.toList) PALLAS_BASE_CARD, hdiv, hmod]
    exact toList_eq_of_ofListLE_eq hnat
  calc _ ≤ (Set.univ : Set (Fin (256 ^ 64 / PALLAS_BASE_CARD + 1))).ncard :=
        Set.ncard_le_ncard_of_injOn g (fun _ _ => Set.mem_univ _) hinj
    _ = 256 ^ 64 / PALLAS_BASE_CARD + 1 := by rw [Set.ncard_univ, Nat.card_fin]

/-- **A Pallas challenge.** A uniform answer gives a challenge in a set of at most `n` elements
with probability at most `n * (2 ^ 512 / p + 1) / 2 ^ 512`, where `p` is the order of the field
and the inner division is of natural numbers. That is `n / p` times a factor below
`1 + 2 ^ -257`. -/
theorem uniform_pallasOfBlock_le {T : Set PallasBaseField} {n : ℕ} (hT : T.ncard ≤ n) :
    (uniform Block).toOuterMeasure {b | pallasOfBlock b ∈ T}
      ≤ ((n * (256 ^ 64 / PALLAS_BASE_CARD + 1) : ℕ) : ℝ≥0∞) / (256 ^ 64 : ℕ) := by
  have h := uniform_preimage_le pallasOfBlock (fun c _ => ncard_pallasOfBlock_fibre_le c) hT
  rwa [card_block] at h

/-- **A Pallas challenge is read from the answer to the query of its sample.** The verifier's
`Pallas.challenge` gives `pallasOfBlock` of that answer, and leaves the transcript with the
sample at its end. -/
theorem result_challenge (O : blake3.Tables) (e : Pallas.Exchange) :
    Pallas.challenge.result O e
      = .ok (pallasOfBlock (O .transcript (e.transcript.sampleQuery 64)),
        { e with transcript := ((e.transcript.sample 64).runTables O).2 }) := rfl

/-! ## Contexts and seeds -/

/-- A context or a seed that the verifier samples is the first half of the answer to the
sample's query. -/
theorem sample_half (O : blake3.Tables) (t : Transcript) :
    ((t.sample 32).runTables O).1 = Transcript.half (O .transcript (t.sampleQuery 32)) := rfl

/-- **A context or a seed of 32 bytes.** A uniform answer starts with 32 bytes in a set of at
most `n` strings with probability at most `n / 2 ^ 256`. -/
theorem uniform_half_le {T : Set (Vector UInt8 32)} {n : ℕ} (hT : T.ncard ≤ n) :
    (uniform Block).toOuterMeasure {b | Transcript.half b ∈ T} ≤ (n : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  uniform_preimage_le_div Transcript.half (fun c _ => (Transcript.ncard_half_fibre c).le) hT
    (by rw [card_block]; norm_num) (by norm_num)

end PQZcash.Hinoki.Composition
