import PQZcash.Hinoki.ZK.LayoutReplayContext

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
(`PQZcash.Hinoki.ZK.LayoutReplay.rustContextShape`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [circuit, name] =>
    let text := if name == "rust" then PQZcash.Hinoki.ZK.LayoutReplay.rustShape circuit
      else if name == "rust-opening" then
        PQZcash.Hinoki.ZK.LayoutReplay.rustOpeningShape circuit
      else if name == "rust-context" then
        PQZcash.Hinoki.ZK.LayoutReplay.rustContextShape circuit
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
        (pinned|first|upper|first-upper|rust|rust-opening|rust-context)"
    return 1
