module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Steps

@[expose] public section

/-!
# What the product tree's exchange leaves in the transcript

The set of a challenge of the product tree depends on what the prover sent before it, and the
composition takes a set as a function of the state that the challenge is sampled from. This
file says what the transcript of the BitZ reduction holds after each step of the product tree,
so that a state can be told from what was read before it.

* `Item` is a step of the transcript: a message that is absorbed, or a block of challenges
  behind its proof of work, which adds the nonce and the samples. `after t items` is the
  transcript after the items. `ItemsRan O Q t items` says that each block of the items was
  sampled in a run with the queries `Q` (`Sampled`), from the transcript that the items before
  it leave, and `ItemsRan.sampled_of_append` reads that off for one block.
* `Ran O Q e last items`: the exchange went from `e` to `last` through the items.
* `RawRound` and `RawLayer` are a round and a layer as bytes, with the nonces. `ran_round`,
  `ran_rounds`, `ran_layer` and `ran_layers`: an accepted round or layer went through its
  items, and it is the round or layer that the bytes spell.
* `rounds_eq_of_entries`, `layer_eq_of_entries` and `layers_eq_of_entries`: the entries of
  rounds and of layers determine them, for the same numbers of rounds, so two histories that
  are equal hold the same rounds and layers.

Proved: the statements above, for any oracles. Not proved here: what the sets of the
challenges are for these items.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {O : blake3.Tables} {Q : List blake3.Query}

/-- Two transcripts with the same context and the same history are the same. -/
theorem transcript_eq {t t' : Transcript} (hcontext : t.context = t'.context)
    (hhistory : t.history = t'.history) : t = t' := by
  obtain ⟨context, history⟩ := t
  obtain ⟨context', history'⟩ := t'
  cases hcontext
  cases hhistory
  rfl

/-! ## Items -/

/-- **A step of the transcript in the product tree**: a message that is read and absorbed, or a
block of challenges behind its proof of work, with the bytes of the nonce and of each sample. -/
inductive Item
  /-- A message that the transcript absorbs. -/
  | message (bytes : List UInt8)
  /-- A block of challenges: the nonce of its proof of work, and the bytes of its samples. -/
  | challenge (nonce : List UInt8) (answers : List (List UInt8))

/-- What an item adds to the history: the message, or the nonce and then the samples. -/
def Item.entries : Item → List Transcript.Entry
  | .message bytes => [.absorbed bytes]
  | .challenge nonce answers => .absorbed nonce :: answers.map .sampled

/-- The transcript after items. -/
def after (t : Transcript) (items : List Item) : Transcript :=
  ⟨t.context, t.history ++ items.flatMap Item.entries⟩

/-- No item leaves the transcript as it is. -/
theorem after_nil (t : Transcript) : after t [] = t :=
  transcript_eq rfl (List.append_nil _)

/-- Items one after the other. -/
theorem after_append (t : Transcript) (a b : List Item) :
    after t (a ++ b) = after (after t a) b :=
  transcript_eq rfl (by simp [after, List.flatMap_append, List.append_assoc])

/-- **The blocks of the items were sampled**, in a run with the queries `Q`, from the transcript
`t`: each block behind its proof of work, from the transcript that the items before it leave,
with the bytes that the answers give. A message is short enough for its length to fit in 8
bytes. -/
def ItemsRan (O : blake3.Tables) (Q : List blake3.Query) : Transcript → List Item → Prop
  | _, [] => True
  | t, .message bytes :: rest =>
    bytes.length < 2 ^ 64 ∧ ItemsRan O Q (after t [.message bytes]) rest
  | t, .challenge nonce answers :: rest =>
    (∃ n : UInt64, nonce = encodeU64 n.toNat ∧ Sampled O Q t n answers.length
        ∧ answers = sampledBytes O (afterWork t n) answers.length)
      ∧ ItemsRan O Q (after t [.challenge nonce answers]) rest

/-- Items one after the other were sampled if each part was, the second from the transcript
that the first leaves. -/
theorem itemsRan_append : ∀ (t : Transcript) (a b : List Item),
    ItemsRan O Q t (a ++ b) ↔ ItemsRan O Q t a ∧ ItemsRan O Q (after t a) b
  | t, [], b => by
    rw [List.nil_append, after_nil]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | t, .message bytes :: a, b => by
    rw [List.cons_append, ItemsRan, ItemsRan, itemsRan_append _ a b, and_assoc,
      ← after_append, List.singleton_append]
  | t, .challenge nonce answers :: a, b => by
    rw [List.cons_append, ItemsRan, ItemsRan, itemsRan_append _ a b, and_assoc,
      ← after_append, List.singleton_append]

/-- **A block of the items was sampled from the transcript that the items before it leave.** -/
theorem ItemsRan.sampled_of_append {t : Transcript} {a b : List Item} {nonce : List UInt8}
    {answers : List (List UInt8)} (h : ItemsRan O Q t (a ++ .challenge nonce answers :: b)) :
    ∃ n : UInt64, nonce = encodeU64 n.toNat ∧ Sampled O Q (after t a) n answers.length
      ∧ answers = sampledBytes O (afterWork (after t a) n) answers.length :=
  ((itemsRan_append t a _).mp h).2.1

/-- The items keep a transcript valid. -/
theorem valid_after : ∀ {t : Transcript} {items : List Item}, t.Valid →
    ItemsRan O Q t items → (after t items).Valid
  | t, [], ht, _ => by rw [after_nil]; exact ht
  | t, .message bytes :: rest, ht, h => by
    rw [← List.singleton_append, after_append]
    exact valid_after (ht.absorb h.1) h.2
  | t, .challenge nonce answers :: rest, ht, h => by
    rw [← List.singleton_append, after_append]
    refine valid_after ?_ h.2
    obtain ⟨n, rfl, -, hanswers⟩ := h.1
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ht e he
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.entries,
        List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨bytes, hbytes, rfl⟩
      · simp [Transcript.Entry.payload]
      · rw [hanswers] at hbytes
        rw [Transcript.Entry.payload, length_of_mem_sampledBytes _ _ _ _ hbytes]
        norm_num

/-! ## The exchange through items -/

/-- **The exchange went through the items**, in a run with the queries `Q`: from the state `e`
to the state `last`, whose transcript is the one after the items, with each block sampled. -/
structure Ran (O : blake3.Tables) (Q : List blake3.Query) (e last : Bitz.Exchange)
    (items : List Item) : Prop where
  /-- The transcript at the end is the one after the items. -/
  transcript : last.transcript = after e.transcript items
  /-- The exchange keeps the width of its nonces. -/
  compact : last.compactWork = e.compactWork
  /-- Each block of the items was sampled. -/
  items : ItemsRan O Q e.transcript items

/-- Two parts of the exchange, one after the other. -/
theorem Ran.trans {e mid last : Bitz.Exchange} {a b : List Item} (hab : Ran O Q e mid a)
    (hbc : Ran O Q mid last b) : Ran O Q e last (a ++ b) where
  transcript := by rw [hbc.transcript, hab.transcript, after_append]
  compact := hbc.compact.trans hab.compact
  items := (itemsRan_append _ a b).mpr ⟨hab.items, hab.transcript ▸ hbc.items⟩

/-- **A field that is read is a message item.** -/
theorem ran_field {e last : Bitz.Exchange} {x : F128} (h : Runs Bitz.field O Q e x last) :
    ∃ bytes : List UInt8, x = Bitz.fieldOfBytes bytes ∧ Ran O Q e last [.message bytes] := by
  obtain ⟨bytes, hlength, rfl, htranscript, hcompact⟩ := of_field h
  exact ⟨bytes, rfl, htranscript, hcompact, by rw [hlength]; norm_num, trivial⟩

/-- **A block of challenges is a challenge item**, and the challenges are the fields that the
bytes of its samples spell. -/
theorem ran_challenge {count : ℕ} (hcount : count ≠ 0) {e last : Bitz.Exchange}
    {block : List F128} (h : Runs (Bitz.challenge count) O Q e block last) :
    ∃ (nonce : List UInt8) (answers : List (List UInt8)), answers.length = count
      ∧ block = answers.map Bitz.fieldOfBytes ∧ Ran O Q e last [.challenge nonce answers] := by
  obtain ⟨n, hsampled, rfl, htranscript, hcompact⟩ := of_challenge hcount h
  have hlength := length_sampledBytes O (afterWork e.transcript n) count
  refine ⟨encodeU64 n.toNat, sampledBytes O (afterWork e.transcript n) count, hlength,
    blockOf_eq_map _ _ _, ?_, hcompact, ⟨n, rfl, by rw [hlength]; exact hsampled,
      by rw [hlength]⟩, trivial⟩
  rw [htranscript]
  refine transcript_eq (context_afterBlock _ _ _) ?_
  rw [history_afterBlock]
  simp [after, afterWork, Item.entries, Transcript.absorb]

/-- **One challenge is a challenge item with one sample.** -/
theorem ran_scalar {e last : Bitz.Exchange} {c : F128} (h : Runs Bitz.scalar O Q e c last) :
    ∃ nonce answer : List UInt8, c = Bitz.fieldOfBytes answer
      ∧ Ran O Q e last [.challenge nonce [answer]] := by
  rw [Bitz.scalar] at h
  obtain ⟨block, state, hblock, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := h.of_pure
  obtain ⟨nonce, answers, hlength, rfl, hran⟩ := ran_challenge one_ne_zero hblock
  obtain ⟨answer, rfl⟩ := List.length_eq_one_iff.mp hlength
  exact ⟨nonce, answer, rfl, hran⟩

/-! ## Rounds and layers, as bytes -/

/-- A round of the product tree as bytes: the two masked fields, the nonce of the proof of work
of its challenge, and the sample of the challenge. -/
structure RawRound where
  /-- The bytes of the masked endpoint. -/
  endpoint : List UInt8
  /-- The bytes of the masked leading coefficient. -/
  high : List UInt8
  /-- The bytes of the nonce. -/
  nonce : List UInt8
  /-- The bytes of the sample of the challenge. -/
  challenge : List UInt8

/-- The items of a round. -/
def RawRound.items (r : RawRound) : List Item :=
  [.message r.endpoint, .message r.high, .challenge r.nonce [r.challenge]]

/-- The round that the bytes spell. -/
def RawRound.round (r : RawRound) : Bitz.Round where
  endpoint := Bitz.fieldOfBytes r.endpoint
  high := Bitz.fieldOfBytes r.high
  challenge := Bitz.fieldOfBytes r.challenge

/-- A layer of the product tree as bytes: its rounds, the two masked children, the nonce and the
sample of the sacrifice challenge, the two differences, and the nonce and the sample of the
challenge that joins the children. -/
structure RawLayer where
  /-- The rounds. -/
  rounds : List RawRound
  /-- The bytes of the masked left child. -/
  left : List UInt8
  /-- The bytes of the masked right child. -/
  right : List UInt8
  /-- The bytes of the nonce of the sacrifice challenge. -/
  tauNonce : List UInt8
  /-- The bytes of the sample of the sacrifice challenge. -/
  tau : List UInt8
  /-- The bytes of the first difference. -/
  first : List UInt8
  /-- The bytes of the second difference. -/
  second : List UInt8
  /-- The bytes of the nonce of the challenge that joins the children. -/
  joinNonce : List UInt8
  /-- The bytes of the sample of the challenge that joins the children. -/
  join : List UInt8

/-- The items of the end of a layer, after its rounds. -/
def RawLayer.ending (l : RawLayer) : List Item :=
  [.message l.left, .message l.right, .challenge l.tauNonce [l.tau], .message l.first,
    .message l.second, .challenge l.joinNonce [l.join]]

/-- The items of a layer: its rounds, and its end. -/
def RawLayer.items (l : RawLayer) : List Item := l.rounds.flatMap RawRound.items ++ l.ending

/-- The layer that the bytes spell. -/
def RawLayer.layer (l : RawLayer) : Bitz.Layer where
  rounds := l.rounds.map RawRound.round
  left := Bitz.fieldOfBytes l.left
  right := Bitz.fieldOfBytes l.right
  tau := Bitz.fieldOfBytes l.tau
  first := Bitz.fieldOfBytes l.first
  second := Bitz.fieldOfBytes l.second
  join := Bitz.fieldOfBytes l.join

/-- **An accepted round went through its items.** -/
theorem ran_round {e last : Bitz.Exchange} {round : Bitz.Round}
    (h : Runs Bitz.round O Q e round last) :
    ∃ raw : RawRound, round = raw.round ∧ Ran O Q e last raw.items := by
  rw [Bitz.round] at h
  obtain ⟨endpoint, s1, hendpoint, h⟩ := h.of_bind
  obtain ⟨high, s2, hhigh, h⟩ := h.of_bind
  obtain ⟨challenge, s3, hchallenge, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := h.of_pure
  obtain ⟨be, rfl, r1⟩ := ran_field hendpoint
  obtain ⟨bh, rfl, r2⟩ := ran_field hhigh
  obtain ⟨nonce, answer, rfl, r3⟩ := ran_scalar hchallenge
  exact ⟨⟨be, bh, nonce, answer⟩, rfl, (r1.trans r2).trans r3⟩

/-- **Accepted rounds went through their items.** -/
theorem ran_rounds : ∀ {count : ℕ} {e last : Bitz.Exchange} {rounds : List Bitz.Round},
    Runs (Bitz.rounds count) O Q e rounds last →
    ∃ raws : List RawRound, rounds = raws.map RawRound.round ∧ raws.length = count
      ∧ Ran O Q e last (raws.flatMap RawRound.items)
  | 0, e, last, rounds, h => by
    rw [Bitz.rounds] at h
    obtain ⟨rfl, rfl⟩ := h.of_pure
    exact ⟨[], rfl, rfl, (after_nil _).symm, rfl, trivial⟩
  | count + 1, e, last, rounds, h => by
    rw [Bitz.rounds] at h
    obtain ⟨first, s1, hfirst, h⟩ := h.of_bind
    obtain ⟨rest, s2, hrest, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := h.of_pure
    obtain ⟨raw, rfl, r1⟩ := ran_round hfirst
    obtain ⟨raws, rfl, hlength, r2⟩ := ran_rounds hrest
    exact ⟨raw :: raws, rfl, by rw [List.length_cons, hlength], by
      rw [List.flatMap_cons]
      exact r1.trans r2⟩

/-- **An accepted layer went through its items.** -/
theorem ran_layer {count : ℕ} {e last : Bitz.Exchange} {layer : Bitz.Layer}
    (h : Runs (Bitz.layer count) O Q e layer last) :
    ∃ raw : RawLayer, layer = raw.layer ∧ raw.rounds.length = count
      ∧ Ran O Q e last raw.items := by
  rw [Bitz.layer] at h
  obtain ⟨rounds, s1, hrounds, h⟩ := h.of_bind
  obtain ⟨left, s2, hleft, h⟩ := h.of_bind
  obtain ⟨right, s3, hright, h⟩ := h.of_bind
  obtain ⟨tau, s4, htau, h⟩ := h.of_bind
  by_cases hzero : tau = 0
  · rw [ite_eq_left hzero] at h
    exact absurd h Runs.not_refuse
  · rw [ite_eq_right hzero] at h
    obtain ⟨first, s5, hfirst, h⟩ := h.of_bind
    obtain ⟨second, s6, hsecond, h⟩ := h.of_bind
    obtain ⟨join, s7, hjoin, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := h.of_pure
    obtain ⟨raws, rfl, hlength, r1⟩ := ran_rounds hrounds
    obtain ⟨bl, rfl, r2⟩ := ran_field hleft
    obtain ⟨br, rfl, r3⟩ := ran_field hright
    obtain ⟨tn, bt, rfl, r4⟩ := ran_scalar htau
    obtain ⟨bf, rfl, r5⟩ := ran_field hfirst
    obtain ⟨bs, rfl, r6⟩ := ran_field hsecond
    obtain ⟨jn, bj, rfl, r7⟩ := ran_scalar hjoin
    exact ⟨⟨raws, bl, br, tn, bt, bf, bs, jn, bj⟩, rfl, hlength,
      r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7)))))⟩

/-- **Accepted layers went through their items.** -/
theorem ran_layers : ∀ {counts : List ℕ} {e last : Bitz.Exchange} {layers : List Bitz.Layer},
    Runs (Bitz.layers counts) O Q e layers last →
    ∃ raws : List RawLayer, layers = raws.map RawLayer.layer
      ∧ raws.map (·.rounds.length) = counts ∧ Ran O Q e last (raws.flatMap RawLayer.items)
  | [], e, last, layers, h => by
    rw [Bitz.layers] at h
    obtain ⟨rfl, rfl⟩ := h.of_pure
    exact ⟨[], rfl, rfl, (after_nil _).symm, rfl, trivial⟩
  | count :: counts, e, last, layers, h => by
    rw [Bitz.layers] at h
    obtain ⟨first, s1, hfirst, h⟩ := h.of_bind
    obtain ⟨rest, s2, hrest, h⟩ := h.of_bind
    obtain ⟨rfl, rfl⟩ := h.of_pure
    obtain ⟨raw, rfl, hcount, r1⟩ := ran_layer hfirst
    obtain ⟨raws, rfl, hcounts, r2⟩ := ran_layers hrest
    exact ⟨raw :: raws, rfl, by rw [List.map_cons, hcount, hcounts], by
      rw [List.flatMap_cons]
      exact r1.trans r2⟩

/-! ## The entries of rounds and of layers -/

/-- What a round adds to the history. -/
def RawRound.entries (r : RawRound) : List Transcript.Entry :=
  [.absorbed r.endpoint, .absorbed r.high, .absorbed r.nonce, .sampled r.challenge]

/-- What a layer adds to the history. -/
def RawLayer.entries (l : RawLayer) : List Transcript.Entry :=
  l.rounds.flatMap RawRound.entries
    ++ [.absorbed l.left, .absorbed l.right, .absorbed l.tauNonce, .sampled l.tau,
      .absorbed l.first, .absorbed l.second, .absorbed l.joinNonce, .sampled l.join]

/-- The items of rounds add the entries of the rounds. -/
theorem flatMap_entries_rounds (rounds : List RawRound) :
    (rounds.flatMap RawRound.items).flatMap Item.entries = rounds.flatMap RawRound.entries := by
  induction rounds with
  | nil => rfl
  | cons r rounds ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]
    rfl

/-- The items of a layer add the entries of the layer. -/
theorem flatMap_entries_layer (l : RawLayer) :
    l.items.flatMap Item.entries = l.entries := by
  rw [RawLayer.items, List.flatMap_append, flatMap_entries_rounds]
  rfl

/-- The items of layers add the entries of the layers. -/
theorem flatMap_entries_layers (layers : List RawLayer) :
    (layers.flatMap RawLayer.items).flatMap Item.entries = layers.flatMap RawLayer.entries := by
  induction layers with
  | nil => rfl
  | cons l layers ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons, flatMap_entries_layer]

/-- Rounds add four entries each. -/
theorem length_flatMap_rounds (rounds : List RawRound) :
    (rounds.flatMap RawRound.entries).length = 4 * rounds.length := by
  induction rounds with
  | nil => rfl
  | cons r rounds ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [RawRound.entries, List.length_cons, List.length_nil]
    omega

/-- A layer adds four entries for each round, and eight. -/
theorem RawLayer.length_entries (l : RawLayer) :
    l.entries.length = 4 * l.rounds.length + 8 := by
  rw [RawLayer.entries, List.length_append, length_flatMap_rounds]
  rfl

/-- **The entries of rounds determine them**, for as many rounds. -/
theorem rounds_eq_of_entries : ∀ {rounds rounds' : List RawRound},
    rounds.length = rounds'.length →
    rounds.flatMap RawRound.entries = rounds'.flatMap RawRound.entries → rounds = rounds'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rounds, r' :: rounds', hlength, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨hhead, htail⟩ := List.append_inj h rfl
    have hr : r = r' := by
      obtain ⟨e, g, n, c⟩ := r
      obtain ⟨e', g', n', c'⟩ := r'
      simp only [RawRound.entries, List.cons.injEq, Transcript.Entry.absorbed.injEq,
        Transcript.Entry.sampled.injEq, and_true] at hhead
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hhead
      rfl
    rw [hr, rounds_eq_of_entries (by simpa using hlength) htail]

/-- **The entries of a layer determine it**, for as many rounds. -/
theorem layer_eq_of_entries {l l' : RawLayer} (hlength : l.rounds.length = l'.rounds.length)
    (h : l.entries = l'.entries) : l = l' := by
  obtain ⟨hrounds, hend⟩ := List.append_inj h
    (by rw [length_flatMap_rounds, length_flatMap_rounds, hlength])
  have hsame := rounds_eq_of_entries hlength hrounds
  obtain ⟨rounds, a, b, c, d, e, f, g, i⟩ := l
  obtain ⟨rounds', a', b', c', d', e', f', g', i'⟩ := l'
  simp only [List.cons.injEq, Transcript.Entry.absorbed.injEq, Transcript.Entry.sampled.injEq,
    and_true] at hend
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hend
  cases hsame
  rfl

/-- **The entries of layers determine them**, for the same numbers of rounds. -/
theorem layers_eq_of_entries : ∀ {layers layers' : List RawLayer},
    layers.map (·.rounds.length) = layers'.map (·.rounds.length) →
    layers.flatMap RawLayer.entries = layers'.flatMap RawLayer.entries → layers = layers'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | l :: layers, l' :: layers', hcounts, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hcounts
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨hhead, htail⟩ := List.append_inj h
      (by rw [RawLayer.length_entries, RawLayer.length_entries, hcounts.1])
    rw [layer_eq_of_entries hcounts.1 hhead, layers_eq_of_entries hcounts.2 htail]

/-- Layers add four entries for each round and eight for each layer. -/
theorem length_flatMap_layers_eq (layers : List RawLayer) :
    (layers.flatMap RawLayer.entries).length
      = 4 * (layers.map (·.rounds.length)).sum + 8 * (layers.map (·.rounds.length)).length := by
  induction layers with
  | nil => rfl
  | cons l layers ih =>
    rw [List.flatMap_cons, List.length_append, RawLayer.length_entries, ih, List.map_cons,
      List.sum_cons, List.length_cons]
    omega

/-- Layers with the same numbers of rounds add as many entries. -/
theorem length_flatMap_layers {layers layers' : List RawLayer}
    (h : layers.map (·.rounds.length) = layers'.map (·.rounds.length)) :
    (layers.flatMap RawLayer.entries).length = (layers'.flatMap RawLayer.entries).length := by
  rw [length_flatMap_layers_eq, length_flatMap_layers_eq, h]

end PQZcash.Hinoki.Composition.BitzTie
