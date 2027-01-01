import PQZcash.Hinoki.ZK.LayoutReplay

/-! Prints the shape of the transcript layout of the zero-knowledge model for a circuit and an
instance, for `hinoki-check layout`. Run it after `lake build PQZcash.Hinoki.ZK.LayoutReplay`:

    lake env lean --run scripts/hinoki_layout_shape.lean ks pinned > ks-pinned.shape

The circuit is `ks` or `js2`. The instance is `pinned`, `first`, `upper` or `first-upper`
(`PQZcash.Hinoki.ZK.LayoutReplay.shape`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [circuit, name] =>
    match PQZcash.Hinoki.ZK.LayoutReplay.shape circuit name with
    | .ok text =>
      IO.print text
      return 0
    | .error msg =>
      IO.eprintln msg
      return 1
  | _ =>
    IO.eprintln "usage: hinoki_layout_shape.lean (ks|js2) (pinned|first|upper|first-upper)"
    return 1
