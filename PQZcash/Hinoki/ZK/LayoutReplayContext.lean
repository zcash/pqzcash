module

public import PQZcash.Hinoki.ZK.LayoutReplay
public import PQZcash.Hinoki.ZK.KeySwitchContext

@[expose] public section

/-!
# The shape of the transcript of the model with the context sample of the ring switch

`LayoutReplay.lean` evaluates the layouts of the model as lists of tokens, for the comparison
with captured runs of the Rust. Its instance `rust` has every string by its length and no
sample at the end of the ring switch, where the Rust samples the context of the opening
(`pcs/mod.rs:719-723`, called at `:445`, at common `2aba31a01`).

This file adds the instance `rust-context` (`rustContextShape`): the instance `rust` at sites
with a sample of 32 bytes at the end of the ring-switch chain (`Instance.contextSites`), and
no string before that sample. For the key switch authorization the sites are
`Recovery.keySwitchKeyContextSites` (`ksContext_sites`) and the layout is
`Recovery.keyFirstChains` at them and at the framers `ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`
(`ksRustContext_layout`): the layout of the games with spare blocks at the record
`Recovery.keySwitchContext`, by reading their definition, and the shape of
`Fixed.keySwitchKey_rustContext_publication_finite_security_of_satisfies`
(`TraceRefinement/Internal/ComposedRustContext.lean`). For IronwoodJoinSplit the shape is
evaluated in the same way and no statement is proved at it.

The instance `rust` is not changed, so that its measurement can be run again; it is the shape
of the statements of `ComposedRustStrings.lean`, which are kept.

## What is not claimed

What `LayoutReplay.lean` does not claim, this file does not: the shape is one evaluation on a
tape of zeros, agreement with a capture is agreement of kinds and lengths in order, and a
shape is tied to a game by no lemma. In the opening chain the token of the context has the value
source `context`, and the checker takes that value from the last sample of the ring-switch
transcript of the run (`Check/Layout.lean`, `contextOf`). At this instance the model has that
sample, so a match of the token finds the string that the model hashes there; the bytes that
the model hashes are still those of its own tape, and the comparison does not say that they
are the bytes of the run.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields

namespace LayoutReplay

open Recovery Schedule Disclosures RustDecoder

namespace Instance

variable (I : Instance)

/-- The sites of the three transcripts of the step list with the context sample of the ring
switch: `stepSites` with a sample of 32 bytes at the end of the ring-switch chain. -/
def contextSites : StepSites where
  circuit := I.stepSites.circuit
  reduction := I.stepSites.reduction
  ringSwitch := I.stepSites.ringSwitch ++ [.sample 32]

/-- The notes of the steps of the first stage with the context sample: those of `notes₁`, with
the note of the sample between the ring switch and the opening. -/
def contextNotes₁ : List String :=
  plainNotes "binding point" (headerSitesOf I.G.pins 0) ++
    (pallasSteps I.p ++ bridgeSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    (reductionSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    (ringSwitchSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    plainNotes "context of the opening" [.sample 32] ++
    plainNotes "opening" (openSites₁ I.G I.K₀ I.K₁)

/-- The table of the framer of the first stage with the context sample: `cuts₁` with one more
entry, for the sample, which has no string before it. -/
def contextCuts₁ (C : Strings) : List (List ℕ) :=
  (headerSitesOf I.G.pins 0).map (fun _ => []) ++
    (pallasSteps I.p ++ bridgeSteps I.p ++ reductionSteps I.p ++ ringSwitchSteps I.p).flatMap
      (fun l => spread (I.sites I.p l) (C.label I.p l)) ++ [[]] ++
    (openSites₁ I.G I.K₀ I.K₁).map (beepStrings C)

/-- **The layout of the instance with the strings `C` and the context sample**: `cutLayout`
at the sites `contextSites` and the framer of the table `contextCuts₁` for the first stage.
The headers and the framers of the other two stages are those of `cutLayout`. -/
def contextLayout (C : Strings) : WorkChainLayout :=
  (keyWorkChains I.G I.K₀ I.K₁ I.contextSites 128 I.bb 0 (zeros C.stmt) []
      (fun k _ _ => zeros (C.post k)) (fun _ _ => zeros C.postO₁) (fun _ _ => zeros C.postO₂)
      fun a => [a]).atFirst
    (Framer.cuts (I.contextCuts₁ C)) (Framer.cuts (I.cuts₂ C)) (Framer.cuts (I.cuts₃ C))

/-- **The text of a shape file with the strings of the Rust by their lengths, at a layout `L`
and notes `notes₁` of its first stage.** It is `renderCuts` with the layout and the notes as
arguments (`renderCuts_eq_renderAt`): every header string and every string before a step is a
line with its length, and the two lines of the first opening are those of `renderRust`. -/
def renderAt (L : WorkChainLayout) (notes₁ : List String) (C : Strings)
    (circuit name : String) : String :=
  let bs := tape L.st₁.steps
  let first := [
      (labelOf .witnessBinding,
        retag false 0 none (chainItems L notes₁ .witnessBinding .circuitProof bs)),
      (labelOf .circuitProof,
        retag false C.stmt.length none (chainItems L notes₁ .circuitProof .fp64Reduction bs)),
      (labelOf .fp64Reduction,
        retag true 1 none (chainItems L notes₁ .fp64Reduction .ringSwitch bs)),
      (labelOf .ringSwitch,
        retag true 1 none (chainItems L notes₁ .ringSwitch .opening bs))].foldl
    (fun acc c => itemLines (acc ++ "chain " ++ c.1 ++ "\n") c.2)
    ("hinoki-layout-shape 2\ncircuit " ++ circuit ++ "\ninstance " ++ name ++ "\n")
  let head := itemLines (first ++ "chain " ++ labelOf L.last ++ "\n")
    (retag false 0 (some C.postO₁.length)
      (lastHead L notes₁ (plainNotes "opening" (openSites₂ I.G I.K₀))
        ((openSites₂ I.G I.K₀).length - I.K₀) bs (tape L.st₂.steps)))
  let mid := (rustOpeningEntries ⟨[⟨0, [0]⟩], [zero]⟩).foldl
    (fun a e => a ++ stringLine e "first opening, one string of one or more elements" ++ "\n")
    head
  itemLines mid (lastTail L (plainNotes "opening" (openSites₃ I.G I.K₀ I.K₁))
    ((openSites₃ I.G I.K₀ I.K₁).length - I.K₁) (tape L.st₃.steps))

/-- The text of the instance `rust` is `renderAt` at its layout and its notes, by
definition. -/
theorem renderCuts_eq_renderAt (C : Strings) (circuit name : String) :
    I.renderCuts C circuit name = I.renderAt (I.cutLayout C) I.notes₁ C circuit name :=
  rfl

/-- The three schedules of the layout with the context sample are complete on their tapes. -/
def contextComplete (C : Strings) : Bool :=
  LayoutReplay.complete (I.contextLayout C).st₁.steps &&
    LayoutReplay.complete (I.contextLayout C).st₂.steps &&
    LayoutReplay.complete (I.contextLayout C).st₃.steps

end Instance

/-- **The sites of the instance of the key switch with the context sample are
`keySwitchKeyContextSites`**, the sites of the record `keySwitchContext`. -/
theorem ksContext_sites : (ks true true).contextSites = keySwitchKeyContextSites := by
  simp only [Instance.contextSites, Instance.stepSites, ks, keySwitchKeyContextSites,
    keySwitchKeyUpperSites, StepSites.ofProfileUpper, ↓reduceIte]

/-- The framer of the first stage of the key switch authorization with the strings `ksStrings`
and the context sample of the ring switch: `Framer.cuts` of the table `Instance.contextCuts₁`.
It is short (`Framer.cuts_short`). It fills and drops as `ksCuts₁` does: its strings are a cut
of the message only at a serialisation of exactly the total length of each step. At the
context sample it gives no string; the prover of the games sends nothing before a later block
of a round (`SqueezeRounds.lean`), so the message there is empty. The framers of the other two
stages are `ksCuts₂` and `ksCuts₃`. -/
def ksContextCuts₁ : Framer := Framer.cuts ((ks true true).contextCuts₁ ksStrings)

/-- **The layout of the instance `rust-context` of the key switch is the layout of the games
in the order of the Rust at the sites `keySwitchKeyContextSites` and the framers
`ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`**: `Recovery.keyFirstChains` at `Geometry.keySwitch`,
the caps `128` and the bits `keySwitchBits`, at headers of zero bytes of the lengths of
`ksStrings` and no header before the first root of the witness binding and of the opening.
The games `keySwitchKeyFirstUpperSpareProfileRealGameChk` at the record `keySwitchContext`
have this layout at their own headers, by reading their definition; this lemma is about the
term that the shape is evaluated at, and not about a game. -/
theorem ksRustContext_layout :
    (ks true true).contextLayout ksStrings =
      keyFirstChains Geometry.keySwitch 128 128 keySwitchKeyContextSites 128 keySwitchBits 0
        (zeros ksStrings.stmt) [] (fun k _ _ => zeros (ksStrings.post k))
        (fun _ _ => zeros ksStrings.postO₁) (fun _ _ => zeros ksStrings.postO₂) ksContextCuts₁
        ksCuts₂ ksCuts₃ := by
  simp only [Instance.contextLayout, Instance.contextSites, Instance.stepSites, ks,
    keySwitchKeyContextSites, keySwitchKeyUpperSites, StepSites.ofProfileUpper, keyFirstChains,
    ksContextCuts₁, ksCuts₂, ksCuts₃, ↓reduceIte]

/-- **The shape file of a circuit at the instance `rust-context`**: the instance `rust` with a
sample of 32 bytes at the end of the ring-switch chain and no string before it
(`Instance.contextLayout` at `ksStrings` or `js2Strings`, `Instance.renderAt`). The circuit is
`ks` or `js2`. No line of this shape is a place.

For the key switch authorization the shape is that of the statements at the record
`keySwitchContext`, `rustOpeningEntries` and the framers `ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`
(`Fixed.keySwitchKey_rustContext_publication_finite_security_of_satisfies` and the form at
the exact check), at headers of these lengths. **This shape is tied to those statements by
no lemma**: `ksRustContext_layout` says that the layout is `Recovery.keyFirstChains` at these
sites, headers and framers, and that the games have this layout is by reading their
definition. No statement is proved at the other profile.

The lengths are read from captures (`Strings`), so that a capture agrees with them says that
the recorded prover absorbs strings of these lengths at these steps, and no more. It fails on
another circuit name, and if a schedule is not complete on its tape. -/
def rustContextShape (circuit : String) : Except String String := do
  let (I, C) ← match circuit with
    | "ks" => pure (ks true true, ksStrings)
    | "js2" => pure (js2 true true, js2Strings)
    | _ => throw ("unknown circuit " ++ circuit ++ ": ks or js2")
  unless I.contextComplete C do throw "a schedule is not complete on its tape"
  return I.renderAt (I.contextLayout C) I.contextNotes₁ C circuit "rust-context"

end LayoutReplay

end PQZcash.Hinoki.ZK
