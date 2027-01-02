module

public import PQZcash.Hinoki.ZK.KeyProfilesRom
public import PQZcash.Hinoki.ZK.WorkChainsFirst
public import PQZcash.Hinoki.ZK.WorkChainsPlain
public import PQZcash.Hinoki.ZK.RustDecoderUpper
public import PQZcash.Hinoki.ZK.FramerCuts
public import PQZcash.Hinoki.ZK.KeyRomFirstUpper
public import PQZcash.Hinoki.ZK.KeyRomFirstUpperProfiles
public import PQZcash.Hinoki.Spec.Prover.TranscriptReplay

@[expose] public section

/-!
# The shape of the transcript of the model, as data

A layout `WorkChainLayout` says what each of the five chains hashes: the headers `pre` and
`post` around the first root, and the steps that the rounds of its stages add (`steps₁`,
`steps₂`, `tail₃E`, and the run `crunH` of the third stage). This file evaluates these
definitions on one tape and writes the result as a list of tokens: an absorbed string with its
number of bytes, a sample with its number of bytes, or a place where the theorems leave the
absorbed strings free. The checker compares such a list with the events of a captured run of
the Rust (`hinoki-check layout`, `TraceRefinement/Check/Layout.lean`). The
[note](notes/layout-replay.md) has the results.

## What is evaluated

* The layout is `Recovery.keyWorkChains` at a geometry, the caps of the loops of the positions
  and the sites of a profile: the layout that the endpoints of the keys name. `Instance.layout`
  is that term (`ksPinned_layout`, `js2Pinned_layout`). With `first` it is
  `WorkChainLayout.atFirst` of it, the layout of the order of the Rust (`WorkChainsFirst.lean`).
* The sites are `Recovery.labelSites`, so that `Instance.stepSites` is `StepSites.ofProfile`
  (`stepSites_labelSites`), or `Recovery.labelSitesUpper`, the table with the round challenge
  of the Pallas gate read from 16 bytes (`RustDecoderUpper.lean`).
* **Two instances are layouts of endpoints at a key.** `pinned` is the layout of the pinned
  endpoints of the two keys. `first-upper` is `Recovery.keyFirstChains` at the sites
  `keySwitchKeyUpperSites` (`ksFirstUpper_layout`) and `joinSplit2UpperSites`
  (`js2FirstUpper_layout`): the layouts of
  `keySwitchKey_firstUpper_profile_rom_chk_finite_security` (`KeyRomFirstUpper.lean`) and of
  `joinSplit2_firstUpper_profile_rom_chk_finite_security` (`KeyRomFirstUpperProfiles.lean`)
  at the framers `oneString`, which are short (`oneString_short`). No endpoint at a profile is
  stated at the other instances, `first` and `upper` of either key. The statements of
  `KeyOpeningRomPlain.lean` for any codes, any valid layout and any due rounds cover their
  layouts, but no theorem fixes their sites and sizes.
* The steps of a stage are the second component of `trace`, which is `crunH` (`trace_fst`): the
  fold of `cstepH`, with the number of the step of the schedule kept for each entry. So the
  entries of the first two stages are `WorkChainLayout.steps₁` and `steps₂`
  (`trace₁_entries`, `trace₂_entries`), and those of the third are `steps₃`, a definition of
  this file written as the two of the library are.
* The first opening adds `plainOpeningEntries` of an opening of one column, one field element
  and one sibling, as in `WorkChainLayout.plainRules`, the rules of the key games. An instance
  with `plain := false` has `openingEntries` of one with a salt, as in `WorkChainLayout.rules`;
  `ks` and `js2` do not use it. Each of its entries has the mode `many`: the model has one for
  every element of the opening.
* **A fifth instance, `rust-opening`, has the first opening in the framing of the Rust before
  upstream #1511** (`rustOpeningShape`; at `2e9acf38a` the Rust absorbs the rows alone, the
  instance `first-upper-point-rows` of `scripts/hinoki_layout_shape.lean`): it is `first-upper` with
  `rustOpeningEntries` in place of `plainOpeningEntries`, one string for the opened rows and one for
  the siblings, each written as a line for a string of a multiple of the length of one element
  (`stringLine`). Outside these lines its shape is that of `first-upper`: `chains_eq_firstChains`
  and `lastItems_eq_head_tail` say that the items of `first-upper` are those of `firstChains`,
  `lastHead`, the entries of the opening and `lastTail`, and that `renderRust` writes these as
  `render` does is by reading the two folds; no lemma says it. For the key switch it is the shape of
  the statements at `rustOpeningEntries`
  (`Fixed.keySwitchKey_rustOpening_publication_finite_security_of_satisfies`), by reading: no lemma
  ties a shape to a game. IronwoodJoinSplit has no such statement. It is not an `Instance`: the
  entries of an `Instance` are fixed by its flag `plain`.
* **A sixth instance, `rust`, has no place** (`rustShape`): the layout in the order of the Rust with
  the short round challenge, at headers of zero bytes and framers `Framer.cuts` whose lengths are
  those of the strings that captures of the Rust prover have (`Strings`, `ksStrings`, `js2Strings`,
  `Instance.cutLayout`), with the first opening as in `rust-opening`. The lengths are read from
  captures and not from the source of the Rust: for each place of `first-upper`, the lengths of the
  strings that fell in it. So agreement of a capture with this shape says that the recorded prover
  absorbs strings of these lengths at these steps; it does not say what the strings are. For the key
  switch the framers are `ksCuts₁`, `ksCuts₂`, `ksCuts₃`, and
  `Fixed.keySwitchKey_rustStrings_publication_finite_security_of_satisfies` is the publication
  statement at them. A difference from the Rust that the library removes gets an instance of its
  own, so that this one can be run again: `rust-context` (`LayoutReplayContext.lean`) is this
  instance with the context sample of the ring switch.

## The tape and the parameters

The theorems hold for every tape, every message of the prover and every choice of the
parameters of the layout. The shape is evaluated at one choice:

* every block of the tape is 32 zero bytes, which passes the test of every search, so a search
  ends at its first answer and no stage stops at a cap (`complete` tests it);
* the two roots are zero bytes;
* every message of the prover is empty, and the framing `frame` and the framers of the order
  of the Rust absorb the message as one string;
* the statement bytes `stmt`, the head `head` and the headers `post`, `postO₁`, `postO₂` are
  one empty string each, and the number `n₀` of header samples of the base reading is `0`.

So an absorbed entry of length `0` marks a place where the theorems allow any list of strings:
a parameter of `rustWorkChains`, or the framed message of the prover at a round. `tokOf` writes
it as `wild`. The other entries are fixed by the layout: the two roots, a context of 32 bytes
(`linkContext`), the nonce of a search in 8 bytes, a sample, and the entries of the first
opening.

## What is the library's and what is this file's

The layout, the sites, the schedules and the steps of each stage are terms of the library.
The header of a chain (`headerEntries`), the steps of the third stage (`steps₃`) and the order
of the parts of the last chain are written here. `headerItems_tok`, `chainItems_tok` and
`lastItems_tok` say that the tokens of a chain are those of `headerEntries` followed by
`WorkChainLayout.steps₁`, or by `WorkChainLayout.tail₃E` and `steps₃`. No lemma mentions a
query: that these are the header and the steps from which `WorkChainLayout.q₁` and `q₃E` are
built is by reading the two definitions. A query also hashes the strings of the framer for
its own round (`chashed`), and the last sample of a chain is in no query of that chain.
Three more things are this file's own and have no lemma: the list of the five chains
and their order (`chains`), the blocks of the tape that each chain of the first stage is given
(`cut` of the next chain), and the numbers of the step from which a loop is optional.

## What is not claimed

* The shape is one evaluation. No theorem says that the entries on another tape have the same
  lengths, though the lengths of `workAdd` do not read the bytes of a block.
* The stop rules of the stages are not run. The steps of the loops of the positions, the last
  `K₀` steps of the second stage and the last `K₁` of the third (`openSites₂`, `openSites₃`),
  have the mode `optional`: a run of the model ends the stage when the positions are found
  (`RustDecoder.stop₂`, `stop₃`), and no statement here says at which step.
* Agreement of a shape with the events of a capture is agreement of kinds and lengths in
  order. Of the bytes it says something for the tokens with a value source alone, the first
  root and the contexts, and it is not `MatchesPublication`. For the opening the checker takes
  the context from a sample of the run that this model does not have, so a match there finds
  the place of the context and not the value that the model hashes. What a capture absorbs at
  a `wild` token is not compared at all, and need not be a function of what the parameter may
  read.
* The notes of a token (the step of the step list, its coin codes and the numbers of blocks
  that the decoder reads for them) are text for a reader. They are computed from `kind` and
  from the count of the decoder, and no statement is about them.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields

namespace LayoutReplay

open Recovery Schedule Disclosures RustDecoder

/-! ## Tokens -/

/-- A token of a shape. `wild` is a place where the theorems allow any list of absorbed
strings. `absorb n` is one absorbed string of `n` bytes and `sample n` one sample of `n`
bytes. -/
inductive Tok where
  | wild
  | absorb (n : ℕ)
  | sample (n : ℕ)
  deriving DecidableEq

/-- How often a token occurs in a run: once; at most once, for a step of a loop of the
positions that the stop rule of the stage may not reach; or once for each element of the
first opening. -/
inductive Mode where
  | once
  | optional
  | many
  deriving DecidableEq

/-- A token with its mode and a note for the reader. -/
structure Item where
  /-- The token. -/
  tok : Tok
  /-- How often it occurs. -/
  mode : Mode
  /-- The value that the token stands for, if a capture has a source for it: `-` for none,
  `root` for the first root, `context` for the context that a chain absorbs (`linkContext`).
  The checker matches such a token by its bytes. -/
  src : String
  /-- Where the token comes from. -/
  note : String

/-- The token of an entry of a transcript: its kind and the number of its bytes. An absorbed
string of length `0` is `wild`: at the parameters of this file it is a place where the theorems
allow any list of strings (module docstring). -/
def tokOf : Transcript.Entry → Tok
  | .absorbed m => if m.isEmpty then .wild else .absorb m.length
  | .sampled o => .sample o.length

/-- One line of a shape file: the kind `W`, `A` or `S`, the number of bytes, the mode `1`, `?`
or `+`, the value source, and the note. -/
def Item.line (it : Item) : String :=
  (match it.tok with
    | .wild => "W 0"
    | .absorb n => "A " ++ toString n
    | .sample n => "S " ++ toString n) ++
  (match it.mode with
    | .once => " 1 "
    | .optional => " ? "
    | .many => " + ") ++ it.src ++ " " ++ it.note

/-- One line of a shape file for a string that holds several elements of the first opening:
the kind and the number of bytes of ONE element, and the mode `*`. The checker matches it to
one string of that kind whose length is a positive multiple of that number; the number of
elements is not compared. -/
def stringLine (e : Transcript.Entry) (note : String) : String :=
  (match tokOf e with
    | .wild => "W 0"
    | .absorb n => "A " ++ toString n
    | .sample n => "S " ++ toString n) ++ " * - " ++ note

/-! ## The tape -/

/-- The block of 32 zero bytes. It passes the test of every search: `blake2sWorkOk` and
`circuitWorkOk` count its leading zeros. -/
def zero : Block := Vector.replicate 32 0

/-- The number of blocks that a schedule reads on the tape of zero blocks. A step reads at
most its lead blocks, a seed and one answer, so `4` rounds for each step are enough for the
schedules of sites. -/
def rounds (steps : List (WStep Block)) : ℕ :=
  ((List.range (4 * steps.length)).foldl
    (fun (s : WState Block) _ => if s.stopped then s else s.step zero)
    ⟨steps, none, false, 0⟩).len

/-- The tape of zero blocks on which a schedule is run. -/
def tape (steps : List (WStep Block)) : List Block := List.replicate (rounds steps) zero

/-- The schedule is complete on its tape: every step is done and no search reached its cap. -/
def complete (steps : List (WStep Block)) : Bool :=
  (wrun steps (tape steps)).todo.isEmpty && !(wrun steps (tape steps)).dead

/-! ## A run with the step of each entry -/

section Trace

variable (len blk : ℕ → ℕ) (circ gate : ℕ → Bool)

/-- One round of `cstepH`, with the number of the step of a schedule of `n` steps written down
once for each entry that the round adds. -/
def traceStep (n : ℕ) (fr : ℕ → List (List UInt8))
    (s : (WState Block × List Transcript.Entry) × List ℕ) (b : Block) :
    (WState Block × List Transcript.Entry) × List ℕ :=
  (cstepH len blk circ gate fr s.1 b,
    s.2 ++ List.replicate ((cstepH len blk circ gate fr s.1 b).2.length - s.1.2.length)
      (n - s.1.1.todo.length))

/-- The run of a schedule on the blocks `bs`: the state and the entries of `crunH`, and for
each entry the number of the step that added it. -/
def trace (steps : List (WStep Block)) (fr : ℕ → List (List UInt8)) (bs : List Block) :
    (WState Block × List Transcript.Entry) × List ℕ :=
  bs.foldl (traceStep len blk circ gate steps.length fr) ((⟨steps, none, false, 0⟩, []), [])

/-- The rounds of `traceStep` run the chain as `cstepH` does. -/
theorem foldl_traceStep_fst (n : ℕ) (fr : ℕ → List (List UInt8)) (bs : List Block)
    (s : (WState Block × List Transcript.Entry) × List ℕ) :
    (bs.foldl (traceStep len blk circ gate n fr) s).1 =
      bs.foldl (cstepH len blk circ gate fr) s.1 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- **The entries of a traced run are those of `crunH`**, the run of the chain machine from
which the queries of a layout are built. -/
theorem trace_fst (steps : List (WStep Block)) (fr : ℕ → List (List UInt8))
    (bs : List Block) :
    (trace len blk circ gate steps fr bs).1 = crunH len blk circ gate steps fr bs :=
  foldl_traceStep_fst len blk circ gate steps.length fr bs _

end Trace

/-- The items of a traced run: the token of each entry, with the note of its step. A step
from number `opt` on has the mode `optional`. -/
def items (notes : List String) (opt : ℕ)
    (t : (WState Block × List Transcript.Entry) × List ℕ) : List Item :=
  t.1.2.zipIdx.map fun ej =>
    ⟨tokOf ej.1, if opt ≤ t.2.getD ej.2 0 then .optional else .once, "-",
      notes.getD (t.2.getD ej.2 0) ""⟩

/-- A function of the first components of a list with its indices is a function of the
list. -/
theorem map_zipIdx_fst {α β : Type} (f : α → β) (l : List α) (k : ℕ) :
    (l.zipIdx k).map (fun ej => f ej.1) = l.map f := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [List.zipIdx_cons, List.map_cons, List.map_cons, ih]

/-- **The tokens of the items of a traced run are those of its entries.** The notes and the
modes do not change a token. -/
theorem items_tok (notes : List String) (opt : ℕ)
    (t : (WState Block × List Transcript.Entry) × List ℕ) :
    (items notes opt t).map Item.tok = t.1.2.map tokOf := by
  rw [items, List.map_map]
  exact map_zipIdx_fst tokOf t.1.2 0

/-! ## The chains of a layout -/

section Layout

variable (L : WorkChainLayout)

/-- The steps that the rounds of the third stage added to the last chain: the run `crunH` on
the schedule and the framer of the third stage. This is a definition of this file, written
as `WorkChainLayout.steps₁` and `steps₂` are for the first two stages. By reading, it is the
run from which `WStage.queryC` builds the queries `q₃` and `q₃E`; no lemma says so. -/
def steps₃ (ms : List (List UInt8)) (bs : List Block) : List Transcript.Entry :=
  (crunH L.st₃.len L.st₃.blk L.circL (fun _ => true) L.st₃.steps
    (frameAt L.frame₃ L.st₃.steps ms bs) bs).2

/-- The traced run of the first stage in the chain `k`, with empty messages of the prover. -/
def trace₁ (k : Context) (bs : List Block) :
    (WState Block × List Transcript.Entry) × List ℕ :=
  trace L.st₁.len L.st₁.blk L.circ₁ (L.gate k) L.st₁.steps (frameAt L.frame₁ L.st₁.steps [] bs) bs

/-- The traced run of the second stage, with empty messages of the prover. -/
def trace₂ (bs : List Block) : (WState Block × List Transcript.Entry) × List ℕ :=
  trace L.st₂.len L.st₂.blk L.circL (fun _ => true) L.st₂.steps
    (frameAt L.frame₂ L.st₂.steps [] bs) bs

/-- The traced run of the third stage, with empty messages of the prover. -/
def trace₃ (bs : List Block) : (WState Block × List Transcript.Entry) × List ℕ :=
  trace L.st₃.len L.st₃.blk L.circL (fun _ => true) L.st₃.steps
    (frameAt L.frame₃ L.st₃.steps [] bs) bs

/-- **The entries of the traced first stage are `WorkChainLayout.steps₁`**, the steps of the
rounds of the first stage in the chain `k`. -/
theorem trace₁_entries (k : Context) (bs : List Block) :
    (trace₁ L k bs).1.2 = L.steps₁ k [] bs :=
  congrArg Prod.snd (trace_fst _ _ _ _ _ _ _)

/-- **The entries of the traced second stage are `WorkChainLayout.steps₂`.** -/
theorem trace₂_entries (bs : List Block) : (trace₂ L bs).1.2 = L.steps₂ [] bs :=
  congrArg Prod.snd (trace_fst _ _ _ _ _ _ _)

/-- **The entries of the traced third stage are `steps₃`.** -/
theorem trace₃_entries (bs : List Block) : (trace₃ L bs).1.2 = steps₃ L [] bs :=
  congrArg Prod.snd (trace_fst _ _ _ _ _ _ _)

/-- The value source of an entry of a header. At the parameters of this file the headers of
`rustWorkChains` are empty strings and contexts (`linkContext`), so an entry that is not a
place is a context. -/
def headerSrc (e : Transcript.Entry) : String := if tokOf e = .wild then "-" else "context"

/-- The entries of a chain before its rounds: `pre`, the first root and `post`, read off the
blocks `bs`. The root is 32 zero bytes. This is a definition of this file. By reading, it is
the list that `WorkChainLayout.q₁` and `q₃E` put before the steps of a chain, at the chain
`k`, empty messages and a root of zeros; no lemma relates it to a query. -/
def headerEntries (k : Context) (bs : List Block) : List Transcript.Entry :=
  absorbs (L.pre₁ k [] bs) ++
    .absorbed (zero : Digest).toList :: absorbs (L.post₁ k [] bs)

/-- The items of what a chain absorbs before its rounds: those of `headerEntries`, with the
value sources of the root and of the contexts. -/
def headerItems (k : Context) (bs : List Block) : List Item :=
  (absorbs (L.pre₁ k [] bs)).map
      (fun e => ⟨tokOf e, .once, headerSrc e, "header before the root (pre)"⟩) ++
    ⟨tokOf (.absorbed (zero : Digest).toList), .once, "root", "first root"⟩ ::
      (absorbs (L.post₁ k [] bs)).map
        fun e => ⟨tokOf e, .once, headerSrc e, "header after the root (post)"⟩

/-- The tokens of the items of a header are those of `headerEntries`. -/
theorem headerItems_tok (k : Context) (bs : List Block) :
    (headerItems L k bs).map Item.tok = (headerEntries L k bs).map tokOf := by
  simp only [headerItems, headerEntries, List.map_append, List.map_cons, List.map_map,
    Function.comp_def]

/-- A chain of a shape: the label of its context and its items. -/
structure Chain where
  /-- The label of the context (`Context.label`). -/
  label : String
  /-- The items, in the order of the transcript. -/
  items : List Item

/-- The items of a chain of the first stage that ends before the chain `next` begins: its
header and the steps of its rounds, on the blocks of the tape `bs` before `next`. -/
def chainItems (notes : List String) (k next : Context) (bs : List Block) : List Item :=
  headerItems L k (bs.take (L.cut next bs)) ++
    items notes L.st₁.steps.length (trace₁ L k (bs.take (L.cut next bs)))

/-- The items of the last chain: its header, the steps of its rounds of the first stage, the
second root, the steps of the second stage, the entries `E` of the first opening with the mode
`many`, and the steps of the third stage. The order is that of `WorkChainLayout.tail₃E` and
`q₃E`. Steps of the second stage from number `opt₂` on and of the third from `opt₃` on are
optional. -/
def lastItems (notes₁ notes₂ notes₃ : List String) (opt₂ opt₃ : ℕ)
    (E : List Transcript.Entry) (bs₁ bs₂ bs₃ : List Block) : List Item :=
  headerItems L L.last bs₁ ++ items notes₁ L.st₁.steps.length (trace₁ L L.last bs₁) ++
    ⟨tokOf (.absorbed (zero : Digest).toList), .once, "-", "second root"⟩ ::
      (items notes₂ opt₂ (trace₂ L bs₂) ++
        E.map (fun e => ⟨tokOf e, .many, "-", "first opening, one or more strings"⟩) ++
          items notes₃ opt₃ (trace₃ L bs₃))

/-- The items of the last chain before the first opening: its header, the steps of its rounds
of the first stage, the second root and the steps of the second stage. -/
def lastHead (notes₁ notes₂ : List String) (opt₂ : ℕ) (bs₁ bs₂ : List Block) : List Item :=
  headerItems L L.last bs₁ ++ items notes₁ L.st₁.steps.length (trace₁ L L.last bs₁) ++
    ⟨tokOf (.absorbed (zero : Digest).toList), .once, "-", "second root"⟩ ::
      items notes₂ opt₂ (trace₂ L bs₂)

/-- The items of the last chain after the first opening: the steps of the third stage. -/
def lastTail (notes₃ : List String) (opt₃ : ℕ) (bs₃ : List Block) : List Item :=
  items notes₃ opt₃ (trace₃ L bs₃)

/-- **The items of the last chain are `lastHead`, the entries of the first opening and
`lastTail`.** So a shape that writes other lines for the first opening between `lastHead` and
`lastTail` differs from the shape of `lastItems` at the first opening only. -/
theorem lastItems_eq_head_tail (notes₁ notes₂ notes₃ : List String) (opt₂ opt₃ : ℕ)
    (E : List Transcript.Entry) (bs₁ bs₂ bs₃ : List Block) :
    lastItems L notes₁ notes₂ notes₃ opt₂ opt₃ E bs₁ bs₂ bs₃ =
      lastHead L notes₁ notes₂ opt₂ bs₁ bs₂ ++
        (E.map (fun e => ⟨tokOf e, .many, "-", "first opening, one or more strings"⟩) ++
          lastTail L notes₃ opt₃ bs₃) := by
  simp only [lastItems, lastHead, lastTail, List.append_assoc, List.cons_append]

/-- **The tokens of a chain of the first stage are those of its header and its steps**:
`headerEntries`, and then the steps `WorkChainLayout.steps₁` of its rounds, on the blocks
before the next chain. These are the header and the steps that `WorkChainLayout.q₁` is built
from, by reading its definition; the statement does not mention `q₁`. A query also hashes the
strings of the framer for its own round, and the last sample of a chain is in no query of
that chain. Which blocks a chain is given (`cut` of the next chain) is the choice of this
file, and no lemma is about it. -/
theorem chainItems_tok (notes : List String) (k next : Context) (bs : List Block) :
    (chainItems L notes k next bs).map Item.tok =
      (headerEntries L k (bs.take (L.cut next bs)) ++
        L.steps₁ k [] (bs.take (L.cut next bs))).map tokOf := by
  rw [chainItems, List.map_append, List.map_append, headerItems_tok, items_tok, trace₁_entries]

/-- **The tokens of the last chain are those of its header and its steps**: `headerEntries`,
then `WorkChainLayout.tail₃E` with the second root and the entries `E` of the first opening,
then the steps `steps₃` of the third stage. These are the header and the steps that
`WorkChainLayout.q₃E` is built from, by reading its definition; the statement does not
mention `q₃E`, and `headerEntries` and `steps₃` are definitions of this file. -/
theorem lastItems_tok (notes₁ notes₂ notes₃ : List String) (opt₂ opt₃ : ℕ)
    (E : List Transcript.Entry) (bs₁ bs₂ bs₃ : List Block) :
    (lastItems L notes₁ notes₂ notes₃ opt₂ opt₃ E bs₁ bs₂ bs₃).map Item.tok =
      (headerEntries L L.last bs₁ ++ (L.tail₃E zero E [] bs₁ [] bs₂ ++ steps₃ L [] bs₃)).map
        tokOf := by
  simp only [lastItems, WorkChainLayout.tail₃E, List.map_append, List.map_cons, List.map_map,
    Function.comp_def, headerItems_tok, items_tok, trace₁_entries, trace₂_entries,
    trace₃_entries, List.append_assoc, List.cons_append]

/-- **The label of the witness binding is the domain with which the trace checker replays a
capture** (`Spec.TranscriptReplay.bindingDomain`). The checker accepts a bundle only if the
start-domain event of the binding has that string, so this ties the label of the model to the
captures that the checker accepts. -/
theorem label_witnessBinding :
    Context.witnessBinding.label = some PQZcash.Hinoki.Spec.TranscriptReplay.bindingDomain := rfl

/-- **The label of the reduction chain is the domain with which the trace checker replays a
capture** (`Spec.TranscriptReplay.bitzReductionDomain`). The specification has no named
constant for the circuit chain, the ring switch and the opening; `hinoki-check layout`
compares all five labels with the start-domain events of a run
(`TraceRefinement.Layout.labelDifferences`). -/
theorem label_fp64Reduction :
    Context.fp64Reduction.label =
      some PQZcash.Hinoki.Spec.TranscriptReplay.bitzReductionDomain := rfl

/-- The label of a context as text, and a marker for a context without a label. -/
def labelOf (k : Context) : String := k.label.getD "(no label)"

/-- The first four chains of a layout of `rustWorkChains`, as items: witness binding, circuit,
reduction, ring switch. They are the first four of `chains` (`chains_eq_firstChains`). -/
def firstChains (notes₁ : List String) : List Chain :=
  let bs := tape L.st₁.steps
  [⟨labelOf .witnessBinding, chainItems L notes₁ .witnessBinding .circuitProof bs⟩,
    ⟨labelOf .circuitProof, chainItems L notes₁ .circuitProof .fp64Reduction bs⟩,
    ⟨labelOf .fp64Reduction, chainItems L notes₁ .fp64Reduction .ringSwitch bs⟩,
    ⟨labelOf .ringSwitch, chainItems L notes₁ .ringSwitch .opening bs⟩]

/-- **The five chains of a layout of `rustWorkChains`, as items**, in the order of the prover:
witness binding, circuit, reduction, ring switch, opening. The tapes are those of the three
schedules. -/
def chains (notes₁ notes₂ notes₃ : List String) (opt₂ opt₃ : ℕ)
    (E : List Transcript.Entry) : List Chain :=
  let bs := tape L.st₁.steps
  [⟨labelOf .witnessBinding, chainItems L notes₁ .witnessBinding .circuitProof bs⟩,
    ⟨labelOf .circuitProof, chainItems L notes₁ .circuitProof .fp64Reduction bs⟩,
    ⟨labelOf .fp64Reduction, chainItems L notes₁ .fp64Reduction .ringSwitch bs⟩,
    ⟨labelOf .ringSwitch, chainItems L notes₁ .ringSwitch .opening bs⟩,
    ⟨labelOf L.last, lastItems L notes₁ notes₂ notes₃ opt₂ opt₃ E bs (tape L.st₂.steps)
      (tape L.st₃.steps)⟩]

/-- **The five chains are `firstChains` and the last chain**, by definition. -/
theorem chains_eq_firstChains (notes₁ notes₂ notes₃ : List String) (opt₂ opt₃ : ℕ)
    (E : List Transcript.Entry) :
    chains L notes₁ notes₂ notes₃ opt₂ opt₃ E =
      firstChains L notes₁ ++
        [⟨labelOf L.last, lastItems L notes₁ notes₂ notes₃ opt₂ opt₃ E (tape L.st₁.steps)
          (tape L.st₂.steps) (tape L.st₃.steps)⟩] :=
  rfl

end Layout

/-! ## Notes -/

/-- The name of a step of the step list. -/
def labelName : Label → String
  | .slack => "slack"
  | .headerWork => "headerWork"
  | .pallasLinear => "pallasLinear"
  | .pallasRound t => "pallasRound " ++ toString t
  | .terminalFactor g j => "terminalFactor " ++ toString g ++ " " ++ toString j
  | .productOperands g j => "productOperands " ++ toString g ++ " " ++ toString j
  | .projection => "projection"
  | .batchMix => "batchMix"
  | .batchRound t => "batchRound " ++ toString t
  | .batchTerminal => "batchTerminal"
  | .pallasFinal => "pallasFinal"
  | .columns => "columns"
  | .fp64Round t => "fp64Round " ++ toString t
  | .context => "context"
  | .folds => "folds"
  | .pallasQuotient => "pallasQuotient"
  | .fingerprintQuotients => "fingerprintQuotients"
  | .coordinateQuotients => "coordinateQuotients"
  | .gkrRound e t => "gkrRound " ++ toString e ++ " " ++ toString t
  | .gkrChildren e => "gkrChildren " ++ toString e
  | .gkrJoin e => "gkrJoin " ++ toString e
  | .gkrFinish => "gkrFinish"
  | .gateBatch => "gateBatch"
  | .gateClaim => "gateClaim"
  | .gateRound t => "gateRound " ++ toString t
  | .gateChildren => "gateChildren"
  | .gateEta => "gateEta"
  | .gateFinish => "gateFinish"
  | .bindingSeed => "bindingSeed"
  | .batchBeta => "batchBeta"
  | .openingRound t => "openingRound " ++ toString t
  | .trace => "trace"
  | .productPair g j => "productPair " ++ toString g ++ " " ++ toString j
  | .pallasPoint => "pallasPoint"
  | .pallasEvals => "pallasEvals"
  | .gkrKids e => "gkrKids " ++ toString e
  | .gkrPoint => "gkrPoint"
  | .gkrEvals => "gkrEvals"
  | .gkrFinishPoint => "gkrFinishPoint"

/-- The name of a coin code, with the number of blocks `cnt` that a decoder reads for it. -/
def codeName (cnt : CoinCode → ℕ) (c : CoinCode) : String :=
  (match c with
    | .none => "none"
    | .pallas n => "pallas " ++ toString n
    | .pallasGate n => "pallasGate " ++ toString n
    | .fq2 n => "fq2 " ++ toString n
    | .f128 n => "f128 " ++ toString n
    | .bytes n => "bytes " ++ toString n
    | .primes => "primes") ++ " in " ++ toString (cnt c) ++ " blocks"

/-- The coin codes of a step, in the order in which it draws them. -/
def kindCodes : Kind FieldCode CoinCode → List CoinCode
  | .coins c => [c]
  | .free _ _ => []
  | .mask _ _ c => [c]
  | .xor _ _ c => [c]
  | .triple _ c => [c]
  | .trace _ c₁ c₂ => [c₁, c₂]

/-- The name of a site. -/
def siteName : Site → String
  | .sample n => "sample of " ++ toString n ++ " bytes"
  | .more i n => "block " ++ toString i ++ " of the sample of " ++ toString n ++ " bytes"
  | .compact b => "search of " ++ toString b ++ " bits"
  | .beep i => "search " ++ toString i ++ " of the opening"
  | .circuit => "search of the circuit transcript"
  | .digest => "digest of the chain"

/-- The note of the sites of a step of the step list: the step, its coin codes with the blocks
of the decoder, and the site. -/
def labelNotes (p : Profile) (cnt : CoinCode → ℕ) (sites : Profile → Label → List Site)
    (l : Label) : List String :=
  (sites p l).map fun s =>
    labelName l ++ " [" ++ ", ".intercalate ((kindCodes (kind p l)).map (codeName cnt)) ++ "]: " ++
      siteName s

/-- The notes of the sites outside the step list: the header samples and the opening. -/
def plainNotes (what : String) (sites : List Site) : List String :=
  sites.map fun s => what ++ ": " ++ siteName s

/-! ## The instances -/

/-- The framer that absorbs the message of the prover as one string: the argument of
`WorkChainLayout.atFirst` at which the shape of the order of the Rust is evaluated. -/
def oneString : Framer := fun _ a _ => [a]

/-- The framer `oneString` is short: it absorbs the message, which is short. -/
theorem oneString_short : oneString.Short := by
  intro left a coins ha x hx
  have hx' : x ∈ [a] := hx
  rw [List.mem_singleton.mp hx']
  exact ha

/-- A layout to evaluate: a geometry, the caps of the loops of the positions, a profile, a
table of sites with the count of its decoder, the bits of the searches of the opening, whether
the framers are those of the order of the Rust, and whether the first opening has no salts. -/
structure Instance where
  /-- The geometry of the opening. -/
  G : Geometry
  /-- The cap of the loop of the positions of level 0. -/
  K₀ : ℕ
  /-- The cap of the loop of the positions of level 1. -/
  K₁ : ℕ
  /-- The profile. -/
  p : Profile
  /-- The table of sites: `labelSites` or `labelSitesUpper`. -/
  sites : Profile → Label → List Site
  /-- The number of blocks that the decoder of the table reads for a coin code. -/
  cnt : CoinCode → ℕ
  /-- The bits of the searches of the opening. -/
  bb : ℕ → ℕ
  /-- The framers are `Framer.atFirst`, the order of the Rust. -/
  first : Bool
  /-- The first opening is `plainOpeningEntries`, as in `plainRules`. -/
  plain : Bool

namespace Instance

variable (I : Instance)

/-- The sites of the three transcripts of the step list, by the table of the instance. -/
def stepSites : StepSites where
  circuit := (pallasSteps I.p ++ bridgeSteps I.p).flatMap (I.sites I.p)
  reduction := (reductionSteps I.p).flatMap (I.sites I.p)
  ringSwitch := (ringSwitchSteps I.p).flatMap (I.sites I.p)

/-- The layout `keyWorkChains` of the instance at the parameters of the module docstring: one
empty string for each of `stmt`, `head`, `post`, `postO₁` and `postO₂`, the message as one
string, no header sample, and the cap `128` of the model. -/
def base : WorkChainLayout :=
  keyWorkChains I.G I.K₀ I.K₁ I.stepSites 128 I.bb 0 [[]] [[]] (fun _ _ _ => [[]])
    (fun _ _ => [[]]) (fun _ _ => [[]]) fun a => [a]

/-- The layout of the instance: `base`, or `base` in the order of the Rust. -/
def layout : WorkChainLayout :=
  if I.first then I.base.atFirst oneString oneString oneString else I.base

/-- The notes of the steps of the first stage, in the order of `stage₁SitesOf`. -/
def notes₁ : List String :=
  plainNotes "binding point" (headerSitesOf I.G.pins 0) ++
    (pallasSteps I.p ++ bridgeSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    (reductionSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    (ringSwitchSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    plainNotes "opening" (openSites₁ I.G I.K₀ I.K₁)

/-- The entries of a first opening of one column with one field element and one sibling:
without its salt for `plain`, and with it otherwise. -/
def openingUnit : List Transcript.Entry :=
  if I.plain then plainOpeningEntries ⟨[⟨0, [0]⟩], [zero]⟩
  else openingEntries ⟨[⟨0, [0], zero⟩], [zero]⟩

/-- **The five chains of the instance.** The steps of the loops of the positions are
optional: the last `K₀` steps of the second stage and the last `K₁` of the third. -/
def chains : List Chain :=
  LayoutReplay.chains I.layout I.notes₁ (plainNotes "opening" (openSites₂ I.G I.K₀))
    (plainNotes "opening" (openSites₃ I.G I.K₀ I.K₁))
    ((openSites₂ I.G I.K₀).length - I.K₀) ((openSites₃ I.G I.K₀ I.K₁).length - I.K₁)
    I.openingUnit

/-- The three schedules of the layout are complete on their tapes. -/
def complete : Bool :=
  LayoutReplay.complete I.layout.st₁.steps && LayoutReplay.complete I.layout.st₂.steps &&
    LayoutReplay.complete I.layout.st₃.steps

/-- The text of a shape file: a line with the format, the circuit, the name of the instance,
and for each chain its label and one line for each item. -/
def render (circuit name : String) : String :=
  I.chains.foldl
    (fun acc c => c.items.foldl (fun a it => a ++ it.line ++ "\n")
      (acc ++ "chain " ++ c.label ++ "\n"))
    ("hinoki-layout-shape 2\ncircuit " ++ circuit ++ "\ninstance " ++ name ++ "\n")

/-- The text of the items of a chain after `acc`, one line for each. -/
def itemLines (acc : String) (its : List Item) : String :=
  its.foldl (fun a it => a ++ it.line ++ "\n") acc

/-- **The text of the shape file with the first opening in the framing of the Rust before
upstream #1511.** The
first four chains and the last chain up to the first opening are those of `render`
(`firstChains`, `lastHead`); then one line `stringLine` for each entry of
`rustOpeningEntries` of an opening of one column with one field element and one sibling: a
string of a multiple of 16 bytes for the rows and one of a multiple of 32 for the siblings;
then the third stage (`lastTail`). The flag `plain` of the instance is not read. What the
lines of the opening say of a capture: the run has one string for the rows and one for the
siblings, of these kinds and of multiples of these lengths; the numbers of rows and of
siblings are not compared. -/
def renderRust (circuit name : String) : String :=
  let L := I.layout
  let first := (firstChains L I.notes₁).foldl
    (fun acc c => itemLines (acc ++ "chain " ++ c.label ++ "\n") c.items)
    ("hinoki-layout-shape 2\ncircuit " ++ circuit ++ "\ninstance " ++ name ++ "\n")
  let head := itemLines (first ++ "chain " ++ labelOf L.last ++ "\n")
    (lastHead L I.notes₁ (plainNotes "opening" (openSites₂ I.G I.K₀))
      ((openSites₂ I.G I.K₀).length - I.K₀) (tape L.st₁.steps) (tape L.st₂.steps))
  let mid := (rustOpeningEntries ⟨[⟨0, [0]⟩], [zero]⟩).foldl
    (fun a e => a ++ stringLine e "first opening, one string of one or more elements" ++ "\n")
    head
  itemLines mid (lastTail L (plainNotes "opening" (openSites₃ I.G I.K₀ I.K₁))
    ((openSites₃ I.G I.K₀ I.K₁).length - I.K₁) (tape L.st₃.steps))

end Instance

/-! ## The strings of the Rust, by their lengths -/

/-- **The lengths of the strings that a prover of the Rust absorbs besides the fixed tokens of
a shape**, for one circuit: in the headers of the five chains, and before the steps.
They are read from captures of the recorder, and not from the source: for each place of the
shape `first-upper`, the lengths of the strings that fell in it. What each string is (a label,
a value of the key, a part of a message, a value that the verifier computes) is not recorded
here. The strings between the first root of a chain and its first sample or search are put in
the header after the root, whatever they are; a comparison of lengths cannot tell a header
from the strings of the first step, and the theorems hold for both. -/
structure Strings where
  /-- The header of the circuit chain before its root: the statement. -/
  stmt : List ℕ
  /-- The header after the root, for the four chains before the opening. -/
  post : Context → List ℕ
  /-- The header of the opening chain after its root and before its context. -/
  postO₁ : List ℕ
  /-- The header of the opening chain after its context. -/
  postO₂ : List ℕ
  /-- The strings before the steps of a label of the step list: the number of the step among
  the sites of the label, and the lengths. A step that is not listed has none. -/
  label : Profile → Label → List (ℕ × List ℕ)
  /-- The strings before search `i` of the opening. -/
  beep : ℕ → List ℕ

/-- The strings of a label that both circuits with captures have, with the four lists in which
they differ: before the first round of the Pallas gate, before a later round, before the
projection and before the last step of the Pallas side. A round of a sumcheck of the compact
proof has two strings of 16 bytes, and the first round of the gate of the ring switch three.
The two strings of 8 bytes at `pallasQuotient` and the first at `coordinateQuotients` are the
three primes that the loop of the Rust absorbs when it accepts them; the model has three
samples there and no loop. The message of trace packing has 16 bytes for each lane. -/
def labelStrings (round₀ round projection final : List ℕ) (p : Profile) :
    Label → List (ℕ × List ℕ)
  | .pallasRound 0 => [(0, round₀)]
  | .pallasRound _ => [(0, round)]
  | .productOperands _ _ => [(0, [32, 32, 32, 32])]
  | .projection => [(0, projection)]
  | .pallasFinal => [(0, final)]
  | .batchRound _ => [(0, [32, 32])]
  | .batchTerminal => [(0, [32, 32])]
  | .columns => [(0, List.replicate 25 8)]
  | .fp64Round _ => [(0, [16, 16])]
  | .pallasQuotient => [(1, [8]), (2, [8])]
  | .coordinateQuotients => [(0, 8 :: List.replicate 5 3)]
  | .gkrRound _ _ => [(0, [16, 16])]
  | .gkrChildren _ => [(0, [16, 16])]
  | .gkrJoin _ => [(0, [16, 16])]
  | .gateRound 0 => [(0, [16, 16, 16])]
  | .gateRound _ => [(0, [16, 16])]
  | .gateChildren => [(0, [16, 16])]
  | .gateEta => [(0, [16, 16])]
  | .bindingSeed => [(0, [34])]
  | .batchBeta => [(0, [16, 16])]
  | .openingRound _ => [(0, [16, 16])]
  | .trace => [(0, [16 * p.lanes]), (p.lanes + 1, [16])]
  | _ => []

/-- **The strings of the key switch authorization**, from the capture of case 1 on tape 1; the
capture of case 2 on tape 7 has the same. The lengths `208`, `12016`, `320` and `848`, the
number of the strings of 32 bytes of the statement and the lists of the Pallas side are those
of this key; no formula in the geometry is given for them. -/
def ksStrings : Strings where
  stmt := [43, 32, 8, 8] ++ List.replicate 8 32 ++ [8, 32, 32]
  post
    | .witnessBinding => [6, 8, 13]
    | .circuitProof => [6, 26, 32, 32]
    | .fp64Reduction => [32, 2, 6, 26, 22, 320, 3]
    | .ringSwitch => [32, 2, 6, 26, 22, 32, 30]
    | _ => []
  postO₁ := [6, 8, 13, 32]
  postO₂ := [8, 8, 208, 8, 2048, 8, 12016, 16]
  label := labelStrings [45, 32, 32, 32] [32, 32] [32, 32] []
  beep i :=
    if i = 9 then [32] else if i = 17 then [848]
    else if i % 2 = 1 then (if i < 9 then [96, 32] else [64, 32]) else []

/-- **The strings of IronwoodJoinSplit with two inputs**, from the capture of case 1 on
tape 1. The lengths that differ from those of the key switch are those of this key. -/
def js2Strings : Strings where
  stmt := [52, 32, 8, 8] ++ List.replicate 7 32 ++ [8, 32, 32, 8, 32]
  post
    | .witnessBinding => [6, 8, 13]
    | .circuitProof => [6, 26, 32, 32]
    | .fp64Reduction => [32, 2, 6, 23, 26, 22, 740, 3]
    | .ringSwitch => [32, 2, 6, 23, 26, 22, 32, 30]
    | _ => []
  postO₁ := [6, 8, 13, 32]
  postO₂ := [8, 8, 240, 8, 2048, 8, 13904, 16]
  label := labelStrings (45 :: List.replicate 6 32) (List.replicate 5 32) (List.replicate 41 32)
    [32, 32]
  beep i :=
    if i = 9 then [32] else if i = 17 then [4256]
    else if i % 2 = 1 then (if i < 13 then [96, 32] else [64, 32]) else []

/-- Strings of zero bytes of the given lengths: the value of a header at which a shape is
evaluated. Only the lengths reach a shape file. -/
def zeros (ns : List ℕ) : List (List UInt8) := ns.map fun n => List.replicate n 0

/-- The lengths of the strings before each of the steps `sites` of a label, from the listed
steps `sp`: one list for each step, empty for a step that is not listed. -/
def spread (sites : List Site) (sp : List (ℕ × List ℕ)) : List (List ℕ) :=
  (List.range sites.length).map fun i => (sp.lookup i).getD []

/-- The lengths of the strings before a step of the opening: those of its search, and none
before a sample. -/
def beepStrings (C : Strings) : Site → List ℕ
  | .beep i => C.beep i
  | _ => []

/-- In a list of items of a chain, keep the value source `context` only where the layout has
a context: in the `npre` items of the header before the root if `pre` is set, and at the item
`post` of the header after the root. `headerItems` gives the source `context` to every header
string that is not a place, which is right when the other header strings are places and
wrong when they have lengths. The items after the header have no such source. -/
def retag (pre : Bool) (npre : ℕ) (post : Option ℕ) (its : List Item) : List Item :=
  its.zipIdx.map fun x =>
    if x.1.src = "context" ∧ ¬((pre = true ∧ x.2 < npre) ∨ post = some (x.2 - (npre + 1))) then
      { x.1 with src := "-" }
    else x.1

namespace Instance

variable (I : Instance)

/-- The table of the framer of the first stage: no string before a header sample, the strings
of the labels of the three step lists, and those of the searches of the opening. It has one
entry for each site of `stage₁SitesOf` at the sites of the instance. -/
def cuts₁ (C : Strings) : List (List ℕ) :=
  (headerSitesOf I.G.pins 0).map (fun _ => []) ++
    (pallasSteps I.p ++ bridgeSteps I.p ++ reductionSteps I.p ++ ringSwitchSteps I.p).flatMap
      (fun l => spread (I.sites I.p l) (C.label I.p l)) ++
    (openSites₁ I.G I.K₀ I.K₁).map (beepStrings C)

/-- The table of the framer of the second stage. -/
def cuts₂ (C : Strings) : List (List ℕ) := (openSites₂ I.G I.K₀).map (beepStrings C)

/-- The table of the framer of the third stage. -/
def cuts₃ (C : Strings) : List (List ℕ) := (openSites₃ I.G I.K₀ I.K₁).map (beepStrings C)

/-- **The layout of the instance with the strings `C`**: `keyWorkChains` in the order of the
Rust (`WorkChainLayout.atFirst`), with headers of zero bytes of the lengths of `C` and no
header before the first root of the witness binding and of the opening, and the framers
`Framer.cuts` of the tables `cuts₁`, `cuts₂`, `cuts₃`. It is the layout of `Instance.layout`
at other values of the headers and the framers; the flag `first` is not read. -/
def cutLayout (C : Strings) : WorkChainLayout :=
  (keyWorkChains I.G I.K₀ I.K₁ I.stepSites 128 I.bb 0 (zeros C.stmt) []
      (fun k _ _ => zeros (C.post k)) (fun _ _ => zeros C.postO₁) (fun _ _ => zeros C.postO₂)
      fun a => [a]).atFirst
    (Framer.cuts (I.cuts₁ C)) (Framer.cuts (I.cuts₂ C)) (Framer.cuts (I.cuts₃ C))

/-- **The text of the shape file with the strings of the Rust by their lengths.** As
`renderRust`, at the layout `cutLayout C`: every header string and every string before a step
is a line with its length, and no line is a place. The two lines of the first opening are
those of `renderRust`. -/
def renderCuts (C : Strings) (circuit name : String) : String :=
  let L := I.cutLayout C
  let bs := tape L.st₁.steps
  let first := [
      (labelOf .witnessBinding,
        retag false 0 none (chainItems L I.notes₁ .witnessBinding .circuitProof bs)),
      (labelOf .circuitProof,
        retag false C.stmt.length none (chainItems L I.notes₁ .circuitProof .fp64Reduction bs)),
      (labelOf .fp64Reduction,
        retag true 1 none (chainItems L I.notes₁ .fp64Reduction .ringSwitch bs)),
      (labelOf .ringSwitch,
        retag true 1 none (chainItems L I.notes₁ .ringSwitch .opening bs))].foldl
    (fun acc c => itemLines (acc ++ "chain " ++ c.1 ++ "\n") c.2)
    ("hinoki-layout-shape 2\ncircuit " ++ circuit ++ "\ninstance " ++ name ++ "\n")
  let head := itemLines (first ++ "chain " ++ labelOf L.last ++ "\n")
    (retag false 0 (some C.postO₁.length)
      (lastHead L I.notes₁ (plainNotes "opening" (openSites₂ I.G I.K₀))
        ((openSites₂ I.G I.K₀).length - I.K₀) bs (tape L.st₂.steps)))
  let mid := (rustOpeningEntries ⟨[⟨0, [0]⟩], [zero]⟩).foldl
    (fun a e => a ++ stringLine e "first opening, one string of one or more elements" ++ "\n")
    head
  itemLines mid (lastTail L (plainNotes "opening" (openSites₃ I.G I.K₀ I.K₁))
    ((openSites₃ I.G I.K₀ I.K₁).length - I.K₁) (tape L.st₃.steps))

end Instance

/-- The sites of an instance with the table `labelSites` are `StepSites.ofProfile`, the sites
that the endpoints of the profiles name. -/
theorem stepSites_labelSites (G : Geometry) (K₀ K₁ : ℕ) (p : Profile) (cnt : CoinCode → ℕ)
    (bb : ℕ → ℕ) (first plain : Bool) :
    (Instance.mk G K₀ K₁ p labelSites cnt bb first plain).stepSites = StepSites.ofProfile p :=
  rfl

/-- The key switch authorization, at the layout of its pinned endpoints: the geometry
`Geometry.keySwitch`, the caps `128`, the profile `Profile.keySwitchKey`, the table
`labelSites` and the bits `keySwitchBits`. `first` and `upper` choose the order of the Rust and
the table `labelSitesUpper`. The first opening has no salts at every choice, as in the key
games (`WorkChainLayout.plainRules`). -/
def ks (first upper : Bool) : Instance where
  G := Geometry.keySwitch
  K₀ := 128
  K₁ := 128
  p := Profile.keySwitchKey 0
  sites := if upper then labelSitesUpper else labelSites
  cnt := if upper then upperCnt else rustCnt
  bb := keySwitchBits
  first := first
  plain := true

/-- IronwoodJoinSplit with two inputs, at the layout of its pinned endpoints: the geometry
`Geometry.joinSplit2`, the caps `64`, the profile `Profile.joinSplit2`, the table `labelSites`
and the bits `joinSplit2Bits`. `first` and `upper` are as in `ks`. -/
def js2 (first upper : Bool) : Instance where
  G := Geometry.joinSplit2
  K₀ := 64
  K₁ := 64
  p := Profile.joinSplit2 0
  sites := if upper then labelSitesUpper else labelSites
  cnt := if upper then upperCnt else rustCnt
  bb := joinSplit2Bits
  first := first
  plain := true

/-- **The pinned instance of the key switch is the layout of its endpoints**:
`keyWorkChains` at `Geometry.keySwitch`, the caps `128`, the sites `keySwitchKeySites` and the
bits `keySwitchBits`, at the parameters of the module docstring. -/
theorem ksPinned_layout :
    (ks false false).layout =
      keyWorkChains Geometry.keySwitch 128 128 keySwitchKeySites 128 keySwitchBits 0 [[]] [[]]
        (fun _ _ _ => [[]]) (fun _ _ => [[]]) (fun _ _ => [[]]) fun a => [a] := by
  simp only [Instance.layout, Instance.base, Instance.stepSites, ks, keySwitchKeySites,
    StepSites.ofProfile, chainSites, Bool.false_eq_true, ↓reduceIte]

/-- **The pinned instance of IronwoodJoinSplit with two inputs is the layout of its
endpoints**: `keyWorkChains` at `Geometry.joinSplit2`, the caps `64`, the sites
`joinSplit2Sites` and the bits `joinSplit2Bits`, at the parameters of the module docstring. -/
theorem js2Pinned_layout :
    (js2 false false).layout =
      keyWorkChains Geometry.joinSplit2 64 64 joinSplit2Sites 128 joinSplit2Bits 0 [[]] [[]]
        (fun _ _ _ => [[]]) (fun _ _ => [[]]) (fun _ _ => [[]]) fun a => [a] := by
  simp only [Instance.layout, Instance.base, Instance.stepSites, js2, joinSplit2Sites,
    StepSites.ofProfile, chainSites, Bool.false_eq_true, ↓reduceIte]

/-- **The instance `first-upper` of the key switch is the layout of its endpoint in the order of
the Rust**: `Recovery.keyFirstChains` at `Geometry.keySwitch`, the caps `128`, the sites
`keySwitchKeyUpperSites` and the bits `keySwitchBits`, at the parameters of the module docstring
and the framers `oneString`. This is the layout of the games of
`keySwitchKey_firstUpper_profile_rom_chk_finite_security` at these headers and framers, with no
header sample; the release and the publication statements of this key in the order of the Rust
are stated for those games (`TraceRefinement/Internal/ComposedFirstUpper.lean`). It says nothing
of a capture. -/
theorem ksFirstUpper_layout :
    (ks true true).layout =
      keyFirstChains Geometry.keySwitch 128 128 keySwitchKeyUpperSites 128 keySwitchBits 0 [[]]
        [[]] (fun _ _ _ => [[]]) (fun _ _ => [[]]) (fun _ _ => [[]]) oneString oneString
        oneString := by
  simp only [Instance.layout, Instance.base, Instance.stepSites, ks, keySwitchKeyUpperSites,
    StepSites.ofProfileUpper, keyFirstChains, ↓reduceIte]

/-- **The instance `first-upper` of IronwoodJoinSplit with two inputs is the layout of its
endpoint in the order of the Rust**: `Recovery.keyFirstChains` at `Geometry.joinSplit2`, the
caps `64`, the sites `joinSplit2UpperSites` and the bits `joinSplit2Bits`, at the parameters
of the module docstring and the framers `oneString`. This is the layout of the games of
`joinSplit2_firstUpper_profile_rom_chk_finite_security` at these headers and framers, with no
header sample. It says nothing of a capture. -/
theorem js2FirstUpper_layout :
    (js2 true true).layout =
      keyFirstChains Geometry.joinSplit2 64 64 joinSplit2UpperSites 128 joinSplit2Bits 0 [[]]
        [[]] (fun _ _ _ => [[]]) (fun _ _ => [[]]) (fun _ _ => [[]]) oneString oneString
        oneString := by
  simp only [Instance.layout, Instance.base, Instance.stepSites, js2, joinSplit2UpperSites,
    StepSites.ofProfileUpper, keyFirstChains, ↓reduceIte]

/-- **The shape file of a circuit at an instance of the model.** The circuit is `ks` or `js2`.
The instance is `pinned` (the layout of the pinned endpoints: the message absorbed at the
`coin` step, the table `labelSites`), `first` (the order of the Rust), `upper` (the table
`labelSitesUpper`) or `first-upper` (both). Every instance has the first opening without
salts, as the key games have it. It fails on another name, and if a schedule is not complete
on its tape. -/
def shape (circuit name : String) : Except String String := do
  let (first, upper) ← match name with
    | "pinned" => pure (false, false)
    | "first" => pure (true, false)
    | "upper" => pure (false, true)
    | "first-upper" => pure (true, true)
    | _ => throw ("unknown instance " ++ name ++ ": pinned, first, upper or first-upper")
  let I ← match circuit with
    | "ks" => pure (ks first upper)
    | "js2" => pure (js2 first upper)
    | _ => throw ("unknown circuit " ++ circuit ++ ": ks or js2")
  unless I.complete do throw "a schedule is not complete on its tape"
  return I.render circuit name

/-- **The shape file of a circuit at the instance `rust-opening`**: the instance `first-upper`
(the order of the Rust, the table `labelSitesUpper`) with the first opening in the framing of
the Rust, `Instance.renderRust`, and places for the headers and before the steps, as the other
four instances have them. The circuit is `ks` or `js2`. This was the instance `rust` before
the strings of the Rust had lengths in the shape (`rustShape`); it is kept so that the
measurement of that revision can be run again. It fails on another circuit name, and if a
schedule is not complete on its tape. -/
def rustOpeningShape (circuit : String) : Except String String := do
  let I ← match circuit with
    | "ks" => pure (ks true true)
    | "js2" => pure (js2 true true)
    | _ => throw ("unknown circuit " ++ circuit ++ ": ks or js2")
  unless I.complete do throw "a schedule is not complete on its tape"
  return I.renderRust circuit "rust-opening"

/-- The framer of the first stage of the key switch authorization with the strings
`ksStrings`: `Framer.cuts` of the table `Instance.cuts₁` of the instance in the order of the
Rust with the short round challenge. It is short (`Framer.cuts_short`).

As every `Framer.cuts`, it gives strings of the lengths of the table whatever the message of
the prover is: zero bytes where the message is too short, as for the 8 bytes of each accepted
prime if the message of that step does not hold them, and nothing of the message at a step
with no length. The strings are a cut of the message only for a serialisation `ser` that
gives exactly the total length of each step (`flatten_cutTo`); none is given. -/
def ksCuts₁ : Framer := Framer.cuts ((ks true true).cuts₁ ksStrings)

/-- The framer of the second stage of the key switch authorization with the strings
`ksStrings`. It fills and drops as `ksCuts₁` does: its strings are a cut of the message only
at a serialisation of exactly the total length of each step. -/
def ksCuts₂ : Framer := Framer.cuts ((ks true true).cuts₂ ksStrings)

/-- The framer of the third stage of the key switch authorization with the strings
`ksStrings`. It fills and drops as `ksCuts₁` does: its strings are a cut of the message only
at a serialisation of exactly the total length of each step. -/
def ksCuts₃ : Framer := Framer.cuts ((ks true true).cuts₃ ksStrings)

/-- **The layout of the instance `rust` of the key switch is the layout of the games in the
order of the Rust at the framers `ksCuts₁`, `ksCuts₂`, `ksCuts₃`**: `Recovery.keyFirstChains`
at `Geometry.keySwitch`, the caps `128`, the sites `keySwitchKeyUpperSites` and the bits
`keySwitchBits`, at headers of zero bytes of the lengths of `ksStrings` and no header before
the first root of the witness binding and of the opening. The games of
`keySwitchKeyFirstUpperEncProfileRealGameChk` have this layout at their own headers, by
reading their definition; this lemma is about the term that the shape is evaluated at, and not
about a game. -/
theorem ksRust_layout :
    (ks true true).cutLayout ksStrings =
      keyFirstChains Geometry.keySwitch 128 128 keySwitchKeyUpperSites 128 keySwitchBits 0
        (zeros ksStrings.stmt) [] (fun k _ _ => zeros (ksStrings.post k))
        (fun _ _ => zeros ksStrings.postO₁) (fun _ _ => zeros ksStrings.postO₂) ksCuts₁ ksCuts₂
        ksCuts₃ := by
  simp only [Instance.cutLayout, Instance.stepSites, ks, keySwitchKeyUpperSites,
    StepSites.ofProfileUpper, keyFirstChains, ksCuts₁, ksCuts₂, ksCuts₃, ↓reduceIte]

/-- **The shape file of a circuit at the instance `rust`**: the layout in the order of the
Rust with the short round challenge, at the headers and the framers of the strings of the
circuit (`Instance.cutLayout` at `ksStrings` or `js2Strings`), with the first opening in the
framing of the Rust before upstream #1511 (`rustOpeningEntries`), `Instance.renderCuts`. The
circuit is `ks` or `js2`. No line of this shape is a place: every string that the model absorbs has
a length.

For the key switch authorization the framers are `ksCuts₁`, `ksCuts₂`, `ksCuts₃`, and the
shape is that of the statements at `rustOpeningEntries` and these framers
(`Fixed.keySwitchKey_rustStrings_publication_finite_security_of_satisfies` and the form at the
exact check), at headers of these lengths. **No lemma ties this shape to those statements**:
`ksRust_layout` says that the layout is `Recovery.keyFirstChains` at these headers and
framers, that the games have this layout is by reading their definition, and the two lines of
the first opening are written here from `rustOpeningEntries`. No statement
for any entries is proved at the other profile.

The lengths are read from captures (`Strings`), so that a capture agrees with them says that
the recorded prover absorbs strings of these lengths at these steps, and no more: not what
the strings are, and not that the model absorbs their bytes. A difference from the Rust that
the library removes gets an instance of its own and this shape stays, so that a measured line
can be run again: `rustContextShape` (`LayoutReplayContext.lean`) is this instance with the
context sample of the ring switch. It fails on another circuit name, and if a schedule is not
complete on its tape; the schedules are those of `first-upper`, which the headers and the
framers do not change. -/
def rustShape (circuit : String) : Except String String := do
  let (I, C) ← match circuit with
    | "ks" => pure (ks true true, ksStrings)
    | "js2" => pure (js2 true true, js2Strings)
    | _ => throw ("unknown circuit " ++ circuit ++ ": ks or js2")
  unless I.complete do throw "a schedule is not complete on its tape"
  return I.renderCuts C circuit "rust"

end LayoutReplay

end PQZcash.Hinoki.ZK
