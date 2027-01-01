module

public import PQZcash.Hinoki.Transcript

@[expose] public section

/-!
# The transcript's queries, read back

`Transcript.encode` writes the steps of a transcript as the bytes that its queries hash. This
file has the inverse, as functions that are computed, so that a state can be read from a query
of a log and need not be given by existence.

* `Entry.read?` reads one step from the front of a list of bytes, and `decode?` a whole list of
  steps. `decode?_eq_some_iff`: `decode? bytes = some history` exactly when the steps have
  payloads shorter than `2 ^ 64` bytes and `encode history = bytes`.
* `digestState? input` is the valid transcript whose digest the query `input` asks for
  (`digestState?_eq_some_iff`), and `sampleState? len input` the valid state that it samples
  `len` bytes from (`sampleState?_eq_some_iff`). `sampledState? input` gives the state with the
  number of bytes, for a query of a sample of fewer than `2 ^ 64` bytes
  (`sampledState?_eq_some_iff`), and `stepsAfter? context history input` the steps that the
  state has after a given history (`stepsAfter?_eq_some_iff`).
* `workParts? input` reads the query of a proof of work: the first 32 bytes of the digest, the
  number of bits and the nonce (`workParts?_eq_some_iff`). `circuitWorkParts? input` reads the
  query of a proof of work of the circuit transcript: the seed and the nonce
  (`circuitWorkParts?_eq_some_iff`).

There is one state at most in each case (`Transcript.digestQuery_inj`,
`Transcript.sampleQuery_inj`), and here that is the statement that the reader is a function.
-/

namespace PQZcash.Hinoki.Transcript

open CompPoly.Bytes CompPoly.DelimitedCodec

/-! ## One step -/

/-- **Read one step from the front of a list of bytes**: the tag, the length in 8 bytes and the
payload, with the bytes that follow it. There is none if the tag is not one of the two, or the
bytes are fewer than the length says. -/
def Entry.read? : List UInt8 → Option (Entry × List UInt8)
  | [] => none
  | tag :: rest =>
    if rest.length < 8 + ofListLE (rest.take 8) then none
    else if tag = 0 then
      some (.absorbed ((rest.drop 8).take (ofListLE (rest.take 8))),
        (rest.drop 8).drop (ofListLE (rest.take 8)))
    else if tag = 1 then
      some (.sampled ((rest.drop 8).take (ofListLE (rest.take 8))),
        (rest.drop 8).drop (ofListLE (rest.take 8)))
    else none

/-- The bytes of a step whose payload is shorter than `2 ^ 64` bytes, with anything after them,
are read as that step and what is after. -/
theorem Entry.read?_bytes_append {e : Entry} (he : e.payload.length < 2 ^ 64) (s : List UInt8) :
    Entry.read? (e.bytes ++ s) = some (e, s) := by
  have hlen : (encodeU64 e.payload.length).length = 8 := length_encodeU64 _
  have hnat : ofListLE (encodeU64 e.payload.length) = e.payload.length :=
    ofListLE_toListLE_of_lt (lt_of_lt_of_eq he (by norm_num))
  have hshape : e.bytes ++ s = e.tag :: (encodeU64 e.payload.length ++ (e.payload ++ s)) := by
    simp [Entry.bytes, List.append_assoc]
  rw [hshape, Entry.read?, List.take_left' hlen, List.drop_left' hlen, hnat,
    List.take_left' rfl, List.drop_left' rfl]
  have hnot : ¬(encodeU64 e.payload.length ++ (e.payload ++ s)).length
      < 8 + e.payload.length := by
    simp only [List.length_append, hlen]
    omega
  simp only [hnot, ↓reduceIte]
  cases e <;> simp [Entry.tag, Entry.payload]

/-- What is read as a step is the bytes of that step with what is after, and its payload is
shorter than `2 ^ 64` bytes. -/
theorem Entry.of_read? {bytes : List UInt8} {e : Entry} {s : List UInt8}
    (h : Entry.read? bytes = some (e, s)) : bytes = e.bytes ++ s ∧ e.payload.length < 2 ^ 64 := by
  cases bytes with
  | nil => exact absurd h (by simp [Entry.read?])
  | cons tag rest =>
    rw [Entry.read?] at h
    obtain ⟨n, hn⟩ : ∃ n, n = ofListLE (rest.take 8) := ⟨_, rfl⟩
    rw [← hn] at h
    split at h
    · exact absurd h (by simp)
    · next hlength =>
      have h8 : (rest.take 8).length = 8 := by
        rw [List.length_take]
        omega
      have hbytes : encodeU64 n = rest.take 8 := by
        have := toListLE_ofListLE (rest.take 8)
        rwa [h8, ← hn] at this
      have hlt : n < 2 ^ 64 := by
        have := ofListLE_lt (rest.take 8)
        rw [h8, ← hn] at this
        exact lt_of_lt_of_eq this (by norm_num)
      have hpayload : ((rest.drop 8).take n).length = n := by
        rw [List.length_take, List.length_drop]
        omega
      have hrest : rest = encodeU64 n ++ ((rest.drop 8).take n ++ (rest.drop 8).drop n) := by
        rw [hbytes, List.take_append_drop, List.take_append_drop]
      split at h
      · next htag =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨?_, by simpa [Entry.payload, hpayload] using hlt⟩
        simp only [Entry.bytes, Entry.tag, Entry.payload, hpayload, List.cons_append,
          List.append_assoc]
        rw [htag, ← hrest]
      · split at h
        · next htag =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨?_, by simpa [Entry.payload, hpayload] using hlt⟩
          simp only [Entry.bytes, Entry.tag, Entry.payload, hpayload, List.cons_append,
            List.append_assoc]
          rw [htag, ← hrest]
        · exact absurd h (by simp)

/-! ## A list of steps -/

/-- Read steps from a list of bytes until none is left, at most `fuel` of them. -/
def decodeFuel : ℕ → List UInt8 → Option (List Entry)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bytes =>
    match Entry.read? (b :: bytes) with
    | some (e, rest) => (decodeFuel fuel rest).map (e :: ·)
    | none => none

/-- **The steps that a list of bytes encodes**: the inverse of `encode`. A step takes at least
nine bytes, so there are no more steps than bytes. -/
def decode? (bytes : List UInt8) : Option (List Entry) := decodeFuel bytes.length bytes

/-- One step of the reader: bytes that begin with a step are read as that step and then the
rest. -/
theorem decodeFuel_succ_of_read? {bytes : List UInt8} {e : Entry} {rest : List UInt8}
    (h : Entry.read? bytes = some (e, rest)) (fuel : ℕ) :
    decodeFuel (fuel + 1) bytes = (decodeFuel fuel rest).map (e :: ·) := by
  cases bytes with
  | nil => exact absurd h (by simp [Entry.read?])
  | cons b bytes => rw [decodeFuel, h]

/-- The reader gives back the steps that were encoded, with fuel for each. -/
theorem decodeFuel_encode : ∀ (history : List Entry) (fuel : ℕ),
    (∀ e ∈ history, e.payload.length < 2 ^ 64) → history.length ≤ fuel →
      decodeFuel fuel (encode history) = some history
  | [], fuel, _, _ => by cases fuel <;> rfl
  | e :: history, 0, _, hfuel => absurd hfuel (by simp)
  | e :: history, fuel + 1, hvalid, hfuel => by
    have hread : Entry.read? (encode (e :: history)) = some (e, encode history) := by
      rw [encode, List.flatMap_cons]
      exact Entry.read?_bytes_append (hvalid e List.mem_cons_self) _
    rw [decodeFuel_succ_of_read? hread,
      decodeFuel_encode history fuel (fun e' he' => hvalid e' (List.mem_cons_of_mem _ he'))
        (Nat.le_of_succ_le_succ hfuel)]
    rfl

/-- What the reader gives encodes to the bytes, and its payloads are shorter than `2 ^ 64`
bytes. -/
theorem of_decodeFuel : ∀ (fuel : ℕ) (bytes : List UInt8) (history : List Entry),
    decodeFuel fuel bytes = some history →
      (∀ e ∈ history, e.payload.length < 2 ^ 64) ∧ encode history = bytes
  | _, [], history, h => by
    have hnil : history = [] := by
      rw [decodeFuel] at h
      exact (Option.some.inj h).symm
    rw [hnil]
    exact ⟨fun e he => absurd he (by simp), rfl⟩
  | 0, _ :: _, _, h => absurd h (by simp [decodeFuel])
  | fuel + 1, b :: bytes, history, h => by
    rw [decodeFuel] at h
    split at h
    · next e rest hread =>
      obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hvalid, hencode⟩ := of_decodeFuel fuel rest tail htail
      obtain ⟨hbytes, he⟩ := Entry.of_read? hread
      refine ⟨fun e' he' => ?_, ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact he
        · exact hvalid e' he'
      · rw [hbytes, encode, List.flatMap_cons, ← hencode]
        rfl
    · exact absurd h (by simp)

/-- A list of steps has no more steps than its encoding has bytes. -/
theorem length_le_length_encode (history : List Entry) :
    history.length ≤ (encode history).length := by
  induction history with
  | nil => exact Nat.le_refl 0
  | cons e history ih =>
    rw [encode, List.flatMap_cons, List.length_append, Entry.length_bytes, List.length_cons]
    change _ ≤ _ + (encode history).length
    omega

/-- **The reader is the inverse of `encode`**, on steps whose payloads are shorter than
`2 ^ 64` bytes: it gives a list of steps exactly when the steps are such and encode to the
bytes. -/
theorem decode?_eq_some_iff {bytes : List UInt8} {history : List Entry} :
    decode? bytes = some history
      ↔ (∀ e ∈ history, e.payload.length < 2 ^ 64) ∧ encode history = bytes := by
  constructor
  · exact of_decodeFuel _ _ _
  · rintro ⟨hvalid, rfl⟩
    exact decodeFuel_encode history _ hvalid (length_le_length_encode history)

/-! ## The state of a query -/

/-- **The valid transcript whose digest a query asks for**, read from the query. -/
def digestState? : Context × List UInt8 → Option Transcript
  | (context, bytes) => (decode? bytes).map fun history => ⟨context, history⟩

/-- The reader of a digest's query gives a transcript exactly when it is valid and the query
asks for its digest. -/
theorem digestState?_eq_some_iff {input : Context × List UInt8} {t : Transcript} :
    digestState? input = some t ↔ t.Valid ∧ t.digestQuery = input := by
  obtain ⟨context, bytes⟩ := input
  obtain ⟨context', history⟩ := t
  rw [digestState?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨history', hdecode, heq⟩
    obtain ⟨rfl, rfl⟩ := Transcript.mk.inj heq
    obtain ⟨hvalid, hencode⟩ := decode?_eq_some_iff.mp hdecode
    exact ⟨hvalid, congrArg (Prod.mk context) hencode⟩
  · rintro ⟨hvalid, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨history, decode?_eq_some_iff.mpr ⟨hvalid, rfl⟩, rfl⟩

/-- **The valid state that a query samples `len` bytes from**, read from the query: its last
nine bytes are the tag and the length of the sample, and the bytes before them the steps. -/
def sampleState? (len : ℕ) : Context × List UInt8 → Option Transcript
  | (context, bytes) =>
    if bytes.drop (bytes.length - 9) = samplePrefix len then
      (decode? (bytes.take (bytes.length - 9))).map fun history => ⟨context, history⟩
    else none

/-- The reader of a sample's query gives a state exactly when it is valid and the query samples
`len` bytes from it. -/
theorem sampleState?_eq_some_iff {len : ℕ} {input : Context × List UInt8} {s : Transcript} :
    sampleState? len input = some s ↔ s.Valid ∧ s.sampleQuery len = input := by
  obtain ⟨context, bytes⟩ := input
  obtain ⟨context', history⟩ := s
  rw [sampleState?]
  constructor
  · intro h
    split at h
    · next hlast =>
      obtain ⟨history', hdecode, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Transcript.mk.inj heq
      obtain ⟨hvalid, hencode⟩ := decode?_eq_some_iff.mp hdecode
      refine ⟨hvalid, ?_⟩
      change (context, encode history' ++ samplePrefix len) = (context, bytes)
      rw [hencode, ← hlast, List.take_append_drop]
    · exact absurd h (by simp)
  · rintro ⟨hvalid, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hlength : (encode history ++ samplePrefix len).length - 9 = (encode history).length := by
      rw [List.length_append, length_samplePrefix]
      omega
    rw [hlength, List.drop_left, List.take_left, ite_eq_left rfl,
      decode?_eq_some_iff.mpr ⟨hvalid, rfl⟩]
    rfl

/-- **The valid state that a query samples from, with the number of bytes**, read from the
query: the number is in its last eight bytes. -/
def sampledState? : Context × List UInt8 → Option (Transcript × ℕ)
  | (context, bytes) =>
    (sampleState? (ofListLE (bytes.drop (bytes.length - 8))) (context, bytes)).map fun s =>
      (s, ofListLE (bytes.drop (bytes.length - 8)))

/-- The reader gives a state and a number exactly when the state is valid, the number is less
than `2 ^ 64`, and the query samples that many bytes from the state. -/
theorem sampledState?_eq_some_iff {input : Context × List UInt8} {s : Transcript} {len : ℕ} :
    sampledState? input = some (s, len)
      ↔ s.Valid ∧ len < 2 ^ 64 ∧ s.sampleQuery len = input := by
  obtain ⟨context, bytes⟩ := input
  rw [sampledState?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨s', hs', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hvalid, hquery⟩ := sampleState?_eq_some_iff.mp hs'
    refine ⟨hvalid, ?_, hquery⟩
    refine lt_of_lt_of_le (ofListLE_lt _) ?_
    rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [List.length_drop]
    omega
  · rintro ⟨hvalid, hlen, hquery⟩
    have hbytes : bytes = encode s.history ++ samplePrefix len := (congrArg Prod.snd hquery).symm
    have hlast : ofListLE (bytes.drop (bytes.length - 8)) = len := by
      have hlength : bytes.length - 8 = (encode s.history ++ [(1 : UInt8)]).length := by
        rw [hbytes, List.length_append, length_samplePrefix, List.length_append,
          List.length_singleton]
        omega
      have hsplit : bytes = (encode s.history ++ [(1 : UInt8)]) ++ encodeU64 len := by
        rw [hbytes, samplePrefix, List.append_assoc, List.singleton_append]
      rw [hlength]
      conv_lhs => rw [hsplit]
      rw [List.drop_left]
      exact ofListLE_toListLE_of_lt (lt_of_lt_of_eq hlen (by norm_num))
    rw [hlast]
    exact ⟨s, sampleState?_eq_some_iff.mpr ⟨hvalid, hquery⟩, rfl⟩

/-- The steps of two histories, one after the other, encode to the bytes of the one and then of
the other. -/
theorem encode_append (a b : List Entry) : encode (a ++ b) = encode a ++ encode b :=
  List.flatMap_append

/-- **The steps that the state of a query has after a given history**, with the number of bytes
that the query samples: the query is read as a sample from a state with the given context whose
history begins with the given one. -/
def stepsAfter? (context : Context) (history : List Entry) :
    Context × List UInt8 → Option (List Entry × ℕ)
  | (c, bytes) =>
    if c = context ∧ bytes.take (encode history).length = encode history then
      (sampledState? (c, bytes.drop (encode history).length)).map fun p => (p.fst.history, p.snd)
    else none

/-- The reader gives steps and a number exactly when the steps have payloads shorter than
`2 ^ 64` bytes, the number is less than `2 ^ 64`, and the query samples that many bytes from the
state with the given context and the given history followed by the steps. The given history
need not be valid. -/
theorem stepsAfter?_eq_some_iff {context : Context} {history : List Entry}
    {input : Context × List UInt8} {more : List Entry} {len : ℕ} :
    stepsAfter? context history input = some (more, len)
      ↔ (∀ e ∈ more, e.payload.length < 2 ^ 64) ∧ len < 2 ^ 64
        ∧ input = (⟨context, history ++ more⟩ : Transcript).sampleQuery len := by
  constructor
  · obtain ⟨c, bytes⟩ := input
    intro h
    rw [stepsAfter?] at h
    split at h
    · next hshape =>
      obtain ⟨rfl, htake⟩ := hshape
      obtain ⟨⟨s, len'⟩, hs, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hvalid, hlen, hquery⟩ := sampledState?_eq_some_iff.mp hs
      have hrest : encode s.history ++ samplePrefix len'
          = bytes.drop (encode history).length := congrArg Prod.snd hquery
      have hsplit : encode history ++ bytes.drop (encode history).length = bytes := by
        have := List.take_append_drop (encode history).length bytes
        rwa [htake] at this
      refine ⟨hvalid, hlen, ?_⟩
      change (c, bytes) = (c, encode (history ++ s.history) ++ samplePrefix len')
      rw [encode_append, List.append_assoc, hrest, hsplit]
    · exact absurd h (by simp)
  · rintro ⟨hvalid, hlen, rfl⟩
    have hbytes : (⟨context, history ++ more⟩ : Transcript).sampleQuery len
        = (context, encode history ++ (encode more ++ samplePrefix len)) := by
      change (context, encode (history ++ more) ++ samplePrefix len) = _
      rw [encode_append, List.append_assoc]
    have hstate : sampledState? ((⟨context, more⟩ : Transcript).sampleQuery len)
        = some (⟨context, more⟩, len) := sampledState?_eq_some_iff.mpr ⟨hvalid, hlen, rfl⟩
    rw [hbytes, stepsAfter?, List.take_left, List.drop_left, ite_eq_left ⟨rfl, rfl⟩]
    exact congrArg (Option.map fun p : Transcript × ℕ => (p.fst.history, p.snd)) hstate

/-! ## The query of a proof of work -/

/-- **The three parts of the query of a proof of work**: the first 32 bytes of the digest, the
number of bits and the nonce. -/
structure WorkParts where
  /-- The first 32 bytes of the digest that the work is for. -/
  half : Vector UInt8 32
  /-- The number of bits of the work. -/
  bits : ℕ
  /-- The nonce of the work. -/
  nonce : UInt64

/-- **The parts of the query of a proof of work**, read from the query: the first 32 bytes of
the digest, the number of bits and the nonce. The query has 44 bytes, in the context of the
proofs of work. -/
def workParts? : Context × List UInt8 → Option WorkParts
  | (context, bytes) =>
    if context = .openingWork ∧ bytes.length = 44 then
      some
        { half := Vector.ofFn fun i : Fin 32 => bytes.getD i.val 0,
          bits := ofListLE ((bytes.drop 32).take 4),
          nonce := UInt64.ofNat (ofListLE (bytes.drop 36)) }
    else none

/-- A list of 32 bytes is the list of the vector of its bytes. -/
theorem toList_ofFn_getD {bytes : List UInt8} (h : 32 ≤ bytes.length) :
    (Vector.ofFn fun i : Fin 32 => bytes.getD i.val 0).toList = bytes.take 32 := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    have hi : i < 32 := by simpa using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < bytes.length by omega)]

/-- The nonce that eight bytes are, written back, is the eight bytes. -/
theorem encodeU64_ofNat_ofListLE {bytes : List UInt8} (h : bytes.length = 8) :
    encodeU64 (UInt64.ofNat (ofListLE bytes)).toNat = bytes := by
  have hlt : ofListLE bytes < 2 ^ 64 := by
    have := ofListLE_lt bytes
    rw [h] at this
    exact lt_of_lt_of_eq this (by norm_num)
  have hnat : (UInt64.ofNat (ofListLE bytes)).toNat = ofListLE bytes := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hlt
  rw [hnat, encodeU64]
  have := toListLE_ofListLE bytes
  rwa [h] at this

/-- The reader of a work's query gives three parts exactly when the bits are fewer than
`2 ^ 32` and the query is the 32 bytes, the bits in four bytes and the nonce in eight, in the
context of the proofs of work. -/
theorem workParts?_eq_some_iff {input : Context × List UInt8} {half : Vector UInt8 32}
    {bits : ℕ} {nonce : UInt64} :
    workParts? input = some { half := half, bits := bits, nonce := nonce }
      ↔ bits < 2 ^ 32
        ∧ input = (.openingWork, half.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat) := by
  obtain ⟨context, bytes⟩ := input
  rw [workParts?]
  constructor
  · intro h
    split at h
    · next hshape =>
      obtain ⟨rfl, hlength⟩ := hshape
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by
        simpa only [Option.some.injEq, WorkParts.mk.injEq] using h
      have h4 : ((bytes.drop 32).take 4).length = 4 := by
        rw [List.length_take, List.length_drop]
        omega
      refine ⟨?_, ?_⟩
      · have := ofListLE_lt ((bytes.drop 32).take 4)
        rw [h4] at this
        exact lt_of_lt_of_eq this (by norm_num)
      · have hbits : toListLE 4 (ofListLE ((bytes.drop 32).take 4)) = (bytes.drop 32).take 4 := by
          have := toListLE_ofListLE ((bytes.drop 32).take 4)
          rwa [h4] at this
        have hnonce := encodeU64_ofNat_ofListLE (bytes := bytes.drop 36)
          (by rw [List.length_drop]; omega)
        rw [toList_ofFn_getD (by omega), hbits, hnonce]
        have hdrop : bytes.drop 36 = (bytes.drop 32).drop 4 := by rw [List.drop_drop]
        rw [hdrop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    · exact absurd h (by simp)
  · rintro ⟨hbits, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hlength : (half.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat).length = 44 := by
      simp
    rw [ite_eq_left ⟨rfl, hlength⟩]
    have hhalf : (half.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat).take 32
        = half.toList := by
      rw [List.append_assoc]
      exact List.take_left' (by simp)
    have hfour : ((half.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat).drop 32).take 4
        = toListLE 4 bits := by
      rw [List.append_assoc, List.drop_left' (by simp)]
      exact List.take_left' (by simp)
    have hlast : (half.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat).drop 36
        = encodeU64 nonce.toNat := List.drop_left' (by simp)
    have hvector : (Vector.ofFn fun i : Fin 32 =>
        (half.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat).getD i.val 0) = half :=
      Vector.toList_inj.mp ((toList_ofFn_getD (by omega)).trans hhalf)
    rw [hvector, hfour, hlast, ofListLE_toListLE_of_lt (lt_of_lt_of_eq hbits (by norm_num)),
      encodeU64, ofListLE_toListLE_of_lt (lt_of_lt_of_eq nonce.toNat_lt (by norm_num)),
      UInt64.ofNat_toNat]

/-- The query of a proof of work is read as the first 32 bytes of its digest, its bits and its
nonce, for fewer than `2 ^ 32` bits. -/
theorem workParts?_workQuery (digest : Block) {bits : ℕ} (hbits : bits < 2 ^ 32)
    (nonce : UInt64) :
    workParts? (workQuery digest bits nonce)
      = some { half := half digest, bits := bits, nonce := nonce } := by
  refine workParts?_eq_some_iff.mpr ⟨hbits, ?_⟩
  have hhalf : (half digest).toList = digest.toList.take 32 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [half]
  rw [workQuery, hhalf]

/-- **The parts of the query of a proof of work of the circuit transcript**, read from the
query: the seed and the nonce. The query has 40 bytes, in the context of those proofs of
work. -/
def circuitWorkParts? : Context × List UInt8 → Option (Vector UInt8 32 × UInt64)
  | (context, bytes) =>
    if context = .circuitWork ∧ bytes.length = 40 then
      some (Vector.ofFn fun i : Fin 32 => bytes.getD i.val 0,
        UInt64.ofNat (ofListLE (bytes.drop 32)))
    else none

/-- The reader of a circuit work's query gives a seed and a nonce exactly when the query is
that of the proof of work of the circuit transcript for them. -/
theorem circuitWorkParts?_eq_some_iff {input : Context × List UInt8} {seed : Vector UInt8 32}
    {nonce : UInt64} :
    circuitWorkParts? input = some (seed, nonce) ↔ input = circuitWorkQuery seed nonce := by
  obtain ⟨context, bytes⟩ := input
  rw [circuitWorkParts?, circuitWorkQuery]
  constructor
  · intro h
    split at h
    · next hshape =>
      obtain ⟨rfl, hlength⟩ := hshape
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using h
      have hnonce := encodeU64_ofNat_ofListLE (bytes := bytes.drop 32)
        (by rw [List.length_drop]; omega)
      rw [toList_ofFn_getD (by omega), hnonce, List.take_append_drop]
    · exact absurd h (by simp)
  · intro heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hlength : (seed.toList ++ encodeU64 nonce.toNat).length = 40 := by simp
    rw [ite_eq_left ⟨rfl, hlength⟩]
    have hseed : (seed.toList ++ encodeU64 nonce.toNat).take 32 = seed.toList :=
      List.take_left' (by simp)
    have hlast : (seed.toList ++ encodeU64 nonce.toNat).drop 32 = encodeU64 nonce.toNat :=
      List.drop_left' (by simp)
    have hvector : (Vector.ofFn fun i : Fin 32 =>
        (seed.toList ++ encodeU64 nonce.toNat).getD i.val 0) = seed :=
      Vector.toList_inj.mp ((toList_ofFn_getD (by omega)).trans hseed)
    rw [hvector, hlast, encodeU64,
      ofListLE_toListLE_of_lt (lt_of_lt_of_eq nonce.toNat_lt (by norm_num)), UInt64.ofNat_toNat]

end PQZcash.Hinoki.Transcript
