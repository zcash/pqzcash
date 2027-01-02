import PQZcash.Hinoki.ZK.LayoutReplayContext
import PQZcash.Hinoki.ZK.PointKeys

/-! Prints the shape of the transcript layout of the zero-knowledge model for a circuit and an
instance, for `hinoki-check layout`. Run it after
`lake build PQZcash.Hinoki.ZK.LayoutReplayContext`:

    lake env lean --run scripts/hinoki_layout_shape.lean ks pinned > ks-pinned.shape

The circuit is `ks` or `js2`. The instance is `pinned`, `first`, `upper` or `first-upper`
(`PQZcash.Hinoki.ZK.LayoutReplay.shape`), or `rust`: the order of the Rust with the strings of the
Rust by their lengths and the first opening in its framing
(`PQZcash.Hinoki.ZK.LayoutReplay.rustShape`), or `rust-opening`: `first-upper` with the first
opening in the framing of the Rust and places elsewhere (`rustOpeningShape`), or `rust-context`:
`rust` with the context sample of the ring switch
(`PQZcash.Hinoki.ZK.LayoutReplay.rustContextShape`), or `first-upper-point`: `first-upper` at the
profile with the layers of the product trees checked at one point (`Recovery.Profile.atPoint`).
At `js2` that profile is a hybrid: its Pallas products keep their product sumcheck. -/

/-- The instance `first-upper` at the profile with the flag `Recovery.Profile.pointwise`. -/
def pointShape (circuit : String) : Except String String := do
  let I ← match circuit with
    | "ks" => pure { PQZcash.Hinoki.ZK.LayoutReplay.ks true true with
        p := (PQZcash.Hinoki.ZK.Recovery.Profile.keySwitchKey 0).atPoint }
    | "js2" => pure { PQZcash.Hinoki.ZK.LayoutReplay.js2 true true with
        p := (PQZcash.Hinoki.ZK.Recovery.Profile.joinSplit2 0).atPoint }
    | _ => throw ("unknown circuit " ++ circuit ++ ": ks or js2")
  unless I.complete do throw "a schedule is not complete on its tape"
  return I.render circuit "first-upper-point"

def main (args : List String) : IO UInt32 := do
  match args with
  | [circuit, name] =>
    let text := if name == "rust" then PQZcash.Hinoki.ZK.LayoutReplay.rustShape circuit
      else if name == "rust-opening" then
        PQZcash.Hinoki.ZK.LayoutReplay.rustOpeningShape circuit
      else if name == "rust-context" then
        PQZcash.Hinoki.ZK.LayoutReplay.rustContextShape circuit
      else if name == "first-upper-point" then pointShape circuit
      else PQZcash.Hinoki.ZK.LayoutReplay.shape circuit name
    match text with
    | .ok text =>
      IO.print text
      return 0
    | .error msg =>
      IO.eprintln msg
      return 1
  | _ =>
    IO.eprintln
      "usage: hinoki_layout_shape.lean (ks|js2) \
        (pinned|first|upper|first-upper|rust|rust-opening|rust-context|first-upper-point)"
    return 1
