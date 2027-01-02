module
public import PQZcash.Hinoki.Spec.Keygen.PallasTables

public import PQZcash.Hinoki.Spec.Prover.WitnessPacking
public import PQZcash.Hinoki.Spec.Prover.TranscriptReplay

/-!
# Step 2. From Pallas equations to slot weights

A random point gives each equation a weight. The linear terms already form a
claim on slots, so sumcheck only needs to reduce the products. Once their factors
are evaluated at the final point, each is affine in the slots as well. Transposing
these forms gives one coefficient per slot. The target and its dependence on the
committed pads travel with those coefficients into the limb bridge.
-/

@[expose] public section
namespace PQZcash.Hinoki.Spec

namespace PallasRun

open FieldRelation (Read failRead readN field available checked linear label)
open TranscriptReplay (Frame)
/-- Add the constant and degree ≥2 coefficients of the polynomial obtained
by interpolating each factor along the next Boolean coordinate. -/
def coeffs (groups : Array Group) (degree : Nat) : Array Nat := Id.run do
  let mut sums := Array.replicate degree 0
  for group in groups do
    for j in [:group.rows.size:2] do
      let a := group.rows[j]!
      let b := group.rows.getD (j+1) #[]
      let mut poly := #[1]
      for k in [:group.degree] do
        let v := a[k]!
        let δ := minus (b.getD k 0) v
        let d := poly.size
        poly := poly.push 0
        for rev in [:d] do
          let i := d-rev
          poly := poly.set! i ((v*poly[i]! + δ*poly[i-1]!) % q)
        poly := poly.modify 0 (mul v)
      sums := sums.modify 0 (· + poly[0]!)
      for i in [1:group.degree] do sums := sums.modify i (· + poly[i+1]!)
  return sums.map (· % q)

def fold (group : Group) (r : Nat) : Group := Id.run do
  let mut rows := #[]
  for j in [:group.rows.size:2] do
    let a := group.rows[j]!
    let b := group.rows.getD (j+1) #[]
    let mut row := #[]
    for i in [:a.size] do row := row.push (interp a[i]! (b.getD i 0) r)
    rows := rows.push row
  return ⟨group.degree,rows⟩

structure Exchange where
  events : ByteArray
  frames : Array Frame
  pos : Nat
  pad : Nat := 0

abbrev Step := EStateM String Exchange

def frame (tag : UInt8) (width : Nat) : Step Nat := do
  let s ← get
  let some f := s.frames[s.pos]? | throw s!"truncated Pallas frame {s.pos}"
  unless f.tag == tag && f.size == width do throw s!"unexpected Pallas frame {s.pos} at byte {f.offset}"
  set {s with pos := s.pos+1}
  return readLE s.events f.payload width

def send (x : Nat) : Step Unit := do
  let s ← get
  unless (← frame 0 32) == x%q do throw s!"Pallas honest message mismatch at frame {s.pos}"

def challenge : Step Nat := do return (← frame 1 64) % q

/-- Rust places the low 126 sampled bits in the upper half of a 256-bit
Montgomery residue. Its ordinary field value is the sample times 2⁻¹²⁸. -/
def upperLimbChallenge (sample : Nat) : Nat :=
  mul (sample % 2^126) (Nat.powMod ((q+1)/2) 128 q)

def grind (upperLimb : Bool := false) : Step Nat := do
  let _ ← frame 1 32
  let _ ← frame 0 8
  if upperLimb then return upperLimbChallenge (← frame 1 16)
  else challenge

def masked (pads : Array Nat) (value : Nat) : Step Unit := do
  let s ← get
  let some pad := pads[s.pad]? | throw "missing Pallas message pad"
  set {s with pad := s.pad+1}
  send (value+pad)

def sacrifice (pads : Array Nat) (i : Nat) : Step Unit := do
  unless pads[i+5]! == mul pads[i+3]! pads[i+4]! do throw "invalid alternate Pallas triple"
  let tau ← challenge
  if tau == 0 then throw "zero Beaver sacrifice challenge"
  send (minus pads[i]! (mul tau pads[i+3]!))
  send (minus pads[i+1]! pads[i+4]!)

/-- The shared challenge must be outside the entire product polynomial's domain. -/
def batchPoint (products : Nat) : Step Nat := do
  let rho ← challenge
  if rho ≤ 2*products then throw "Pallas batch challenge in interpolation domain"
  return rho

/-- Replay the masked products and return the sumcheck point, projection challenge and factor values. -/
def rounds (p : Profile) (bat : Batch) (pads : Array Nat) : Step (Array Nat × Nat × Array Nat) := do
  let mut point := #[]
  let mut groups := bat.groups
  unless groups.map (·.degree) == p.groups.toArray do throw "unexpected Pallas group degrees"
  let mut height := 0
  for g in groups do height := max height (ceilLg g.rows.size)
  unless height == p.rounds do throw "unexpected Pallas gate table height"
  masked pads bat.lin
  let mut claim := minus (minus 0 bat.constant) bat.lin
  for _ in [:height] do
    let co := coeffs groups p.degree
    for a in co do masked pads a
    let r ← grind (p.degree ≤ 256)
    point := point.push r
    -- h(0)+h(1) fixes the omitted linear coefficient.
    let linCoeff := minus (minus claim co[0]!) (co.foldl (· + ·) 0 % q)
    let mut tail := 0
    for i in [1:co.size] do tail := (mul tail r + co[co.size-i]!) % q
    claim := (co[0]! + r*(linCoeff+r*tail)) % q
    groups := groups.map (fold · r)
  let mut product := 0
  let mut total := 0
  let mut terminal := #[]
  for g in groups do
    let factors := g.rows[0]!
    terminal := terminal ++ factors
    let mut acc := factors[0]!
    masked pads acc
    for k in [1:g.degree] do
      let y := factors[k]!
      masked pads y
      let (a,b,c) := tripleIndices p.messages p.products product
      unless pads[c]! == mul pads[a]! pads[b]! do throw "invalid Pallas product triple"
      send (acc+pads[a]!)
      send (y+pads[b]!)
      if p.products < 2 then sacrifice pads a
      product := product+1
      acc := mul acc y
    total := total+acc
  unless total % q == claim do throw "Pallas gate terminal differs from the reduced initial claim"
  let eta ← grind
  if p.products ≥ 2 then
    let rho ← batchPoint p.products
    let weights := pallasBasis (p.products+1) rho
    let (a,b,_) := tripleIndices p.messages p.products 0
    send (pallasEvaluation (pads[·]!) a weights)
    send (pallasEvaluation (pads[·]!) b weights)
  let _finish ← grind
  let s ← get
  unless s.pad == p.messages && product == p.products do throw "Pallas message schedule incomplete"
  return (point,eta,terminal)

/-- Slot coefficients and the row and power counts needed to continue with optional constraints. -/
structure Projected where
  words : Array Nat
  quadraticRows : Nat
  usedPowers : Nat

def skip (n : Nat) : Read Unit := do
  available n
  modify fun s => {s with pos := s.pos+n}

def indexedForm (coeff : Array Nat) (slots : Nat) : Read (Array (Nat × Nat)) := do
  let n ← readN 4
  available (8*n)
  let mut form := #[]
  for _ in [:n] do
    let i ← readN 4
    if i ≥ slots then failRead "Pallas projection term slot out of range"
    let c ← checked coeff (← readN 4) "projection coefficient"
    form := form.push (i,c)
  return form

def scatterForm (words : Array Nat) (form : Array (Nat × Nat)) (w : Nat) : Array Nat := Id.run do
  let mut a := words
  for (i,c) in form do a := a.modify i fun x => (x+w*c)%q
  return a

/-- Transpose the linear and product-factor rows back onto witness slots. -/
def projectGates (eqs cube powers : Array Nat) : Read Projected := do
  skip 24
  let nSlots ← readN 8
  let nEq ← readN 8
  let nProd ← readN 8
  let nPub ← readN 8
  skip 8
  label "Pallas relation in short numbers v1"
  skip (8*nSlots)
  label "Pallas coefficients by index v1"
  let nc ← readN 8
  available (32*nc)
  let mut coeff := #[]
  for _ in [:nc] do coeff := coeff.push (← field)
  let mut words := Array.replicate nSlots 0
  for i in [:nEq] do
    skip 4
    words := scatterForm words (← indexedForm coeff nSlots) (← checked eqs i "batch equation")
  let _ ← FieldRelation.takeLabel "factored Pallas gates v1"
  let mut power := 0
  let mut degree := 0
  let mut row := 0
  let mut quadratic := 0
  for _ in [:nProd] do
    let eq ← checked eqs (← readN 4) "product equation"
    let d ← readN 4
    unless 2 ≤ d && d ≤ 5 do failRead "unsupported projected product degree"
    if d != degree then
      power := power+degree
      degree := d
      row := 0
    let mut forms := #[]
    for _ in [:d] do forms := forms.push (← indexedForm coeff nSlots)
    let c ← checked coeff (← readN 4) "projected product coefficient"
    let eqRow ← checked cube row "product row"
    for j in [:d] do
      let pow ← checked powers (power+j) "projected terminal"
      let w := mul pow eqRow
      words := scatterForm words forms[j]! (if j+1 == d then mul (mul c eq) w else w)
    row := row+1
    if d == 2 then quadratic := row
  skip (12*nPub)
  return ⟨words,quadratic,power+degree⟩

/-- Convert evaluations on the Boolean cube to multilinear monomial coefficients. -/
def monomials (arr : Array Nat) (bits : Nat) : Array Nat := Id.run do
  let mut a := arr
  for bit in [:bits] do
    for mask in [:a.size] do
      if mask.testBit bit then a := a.set! mask (minus a[mask]! a[mask-2^bit]!)
  return a

def projectSide (coeff : Array Nat) (scale : Nat) (words : Array Nat) : Read (Array Nat) := do
  let mut a := words
  for c in coeff do
    match ← readN 1 with
    | 0 => pure ()
    | 1 =>
      let i ← readN 4
      if i ≥ a.size then failRead "selection projection slot out of range"
      a := a.modify i fun x => (x+c*scale)%q
    | _ => failRead "invalid selection projection tag"
  return a

def projectExtra (eqs point cube powers : Array Nat) (mix : Nat) (pr : Projected) :
    Read (Array Nat) := do
  let mut words := pr.words
  if ← FieldRelation.takeLabel "batched Pallas bit products v1" then
    let n ← readN 8
    let mut row := pr.quadraticRows
    let mut prev := none
    let mut leftWeight := 0
    for _ in [:n] do
      let eq ← checked eqs (← readN 8) "projected bit-product equation"
      let out ← readN 4
      let l ← readN 4
      let r ← readN 4
      if max out (max l r) ≥ words.size then failRead "projected bit-product slot out of range"
      words := words.modify out (minus · eq)
      if prev != some r then
        let scale ← checked cube row "projected bit-product row"
        words := words.modify r fun x => (x + powers[0]! * scale)%q
        leftWeight := mul powers[1]! scale
        prev := some r
        row := row+1
      words := words.modify l fun x => (x + leftWeight * eq)%q
  if ← FieldRelation.takeLabel "shared Pallas point selection v2" then
    let count ← readN 8
    let indices := point.extract 0 6
    let lo := monomials (equality (indices.extract 0 3)) 3
    let md := monomials (equality (indices.extract 3 6)) 3
    let ws := equality indices
    let query := equality (point.extract 6 point.size)
    let mut first := pr.usedPowers
    for _ in [:count] do
      let n ← readN 8
      let mut high := Array.replicate 16 0
      for i in [:64] do
        let mut xs := #[]
        for _ in [:16] do xs := xs.push (← field)
        for j in [:16] do
          let v := interp xs[j]! (← field) mix
          high := high.modify j fun x => (x + ws[i]!*v)%q
      high := monomials high 4
      let a ← checked powers first "low selection scale"
      let b ← checked powers (first+1) "middle selection scale"
      let c ← checked powers (first+2) "high selection scale"
      for j in [:n] do
        let idx ← readN 8
        let eq ← checked eqs idx "selection equation"
        let eq' ← checked eqs (idx+1) "selection equation"
        let w ← checked query j "selection row"
        words ← projectSide lo (mul a w) words
        words ← projectSide md (mul b w) words
        words ← projectSide high (mul (mul c w) (eq+eq')) words
      first := first+3
  return words

def encodeWords (words : Array Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (32*words.size)
  for x in words do
    for b in [:32] do out := out.push (x >>> (8*b)).toUInt8
  return out

/-- A verifier-side affine expression in the committed Pallas pads. -/
structure Affine where
  announced : Nat
  coeff : Array Nat
  deriving Inhabited

def expression (n c : Nat) (terms : Array (Nat × Nat) := #[]) : Affine := Id.run do
  let mut v := Array.replicate n 0
  for (i,w) in terms do v := v.modify i (fun a => (a+w)%q)
  return ⟨c%q,v⟩

def Affine.scaled (a : Affine) (w : Nat) : Affine :=
  ⟨mul a.announced w, a.coeff.map (mul · w)⟩

def Affine.add (a b : Affine) (w : Nat := 1) : Affine :=
  ⟨(a.announced+w*b.announced)%q, a.coeff.zipWith (fun x y => (x+w*y)%q) b.coeff⟩

def readMaskedAt (n i : Nat) : Step Affine := do
  return expression n (← frame 0 32) #[(i,q-1)]

def readPrivate (n : Nat) : Step Affine := do
  let s ← get
  set {s with pad := s.pad+1}
  readMaskedAt n s.pad

/-- For each announced masked operand, constrain the new masked expression
to equal the incoming one. The triple supplies the output expression. -/
def multiplyAffine (n i j k : Nat) (a b : Affine) (checks : Array Affine) :
    Step (Affine × Array Affine) := do
  let x ← readMaskedAt n i
  let y ← readMaskedAt n j
  let v := expression n (mul x.announced y.announced)
    #[(i,minus 0 y.announced),(j,minus 0 x.announced),(k,1)]
  return (v,(checks.push (x.add a (q-1))).push (y.add b (q-1)))

def sacrificeAffine (n i : Nat) (checks : Array Affine) : Step (Array Affine) := do
  let tau ← challenge
  let d ← frame 0 32
  let e ← frame 0 32
  return checks ++ #[
    expression n d #[(i,q-1),(i+3,tau)],
    expression n e #[(i+1,q-1),(i+4,1)],
    expression n (mul d e) #[(i+2,q-1),(i+5,tau),(i+3,mul tau e),(i+4,d)]]

/-- The omitted linear coefficient is determined by h(0)+h(1). -/
def advance (claim : Affine) (c : Array Affine) (r : Nat) : Affine := Id.run do
  let mut z := (claim.scaled r).add c[0]! (minus 1 ((2*r)%q))
  let mut power := mul r r
  for j in [1:c.size] do
    z := z.add c[j]! (minus power r)
    power := mul power r
  return z

def checkTriplesAffine (p : Profile) (checks : Array Affine) : Step (Array Affine) := do
  let m := p.products
  let rho ← batchPoint m
  let ab := pallasBasis (m+1) rho
  let product := pallasBasis (2*m+1) rho
  let u ← frame 0 32
  let v ← frame 0 32
  let (a,b,c) := tripleIndices p.messages m 0
  let terms := fun (start : Nat) (weights : Array Nat) =>
    Array.ofFn (n := weights.size) fun i => (start+i.val, weights[i])
  return checks ++ #[
    expression p.arith (minus 0 u) (terms a ab),
    expression p.arith (minus 0 v) (terms b ab),
    expression p.arith (minus 0 (mul u v)) (terms c product)]

/-- Independently replay the verifier's affine algebra on the validated honest
messages. The bridge is its final announcement followed by one weight per pad. -/
def bridge (p : Profile) (constant : Nat) : Step Affine := do
  let n := p.arith
  let linear ← readPrivate n
  let mut claim := (expression n (minus 0 constant)).add linear (q-1)
  for _ in [:p.rounds] do
    let mut c := #[]
    for _ in [:p.degree] do c := c.push (← readPrivate n)
    claim := advance claim c (← grind (p.degree ≤ 256))
  let mut checks := #[]
  let mut factors := #[]
  let mut terminal := expression n 0
  let mut prod := 0
  for degree in p.groups do
    let mut a ← readPrivate n
    factors := factors.push a
    for _ in [1:degree] do
      let b ← readPrivate n
      factors := factors.push b
      let (i,j,k) := tripleIndices p.messages p.products prod
      let (v,cs) ← multiplyAffine n i j k a b checks
      a := v
      checks := cs
      if p.products < 2 then checks ← sacrificeAffine n i checks
      prod := prod+1
    terminal := terminal.add a
  checks := checks.push (terminal.add claim (q-1))
  let eta ← grind
  let mut projection := linear
  let mut power := eta
  for f in factors do
    projection := projection.add f power
    power := mul power eta
  if p.products ≥ 2 then checks ← checkTriplesAffine p checks
  let finish ← grind
  power := finish
  for c in checks do
    projection := projection.add c power
    power := mul power finish
  return projection

end PallasRun

/-- Recompute the honest masked Pallas messages through the final product checks.
The subsequent fp64 opening of the projected Pallas claim is a separate stage. -/
def pallasProjection (fields optional shape instanceBytes grid values data events : ByteArray) :
    Except String (ByteArray × ByteArray) := do
  let p ← if shape == (profile .js2).shapeBytes then pure (profile .js2)
    else if shape == (profile .ks).shapeBytes then pure (profile .ks)
    else throw "unsupported Pallas instance shape"
  unless fields.size ≥ 64 do throw "truncated Pallas relation header"
  let nEq := readLE fields 32 8
  unless nEq ≤ fields.size/8 do throw "invalid Pallas equation count"
  let l := layout p (readLE fields 0 8)
  unless data.size == 16*l.active && data.extract 0 grid.size == grid do
    throw "Pallas packed data length or grid prefix mismatch"
  let mut pads := #[]
  for i in [:p.arith] do
    let v := readLE data (l.pallasStart*16+32*i) 32
    unless v < FieldRelation.modulus do throw s!"noncanonical Pallas pad {i}"
    pads := pads.push v
  let (start,active,_) ← TranscriptReplay.readBinding events
  let mid := start + (events.size-start)/2
  unless active == l.active && events.extract start mid == events.extract mid events.size do
    throw "Pallas transcript copies or active count disagree"
  let allFrames ← TranscriptReplay.readFrames events start mid
  let some first := allFrames[0]? | throw "missing circuit transcript"
  let initial ← TranscriptReplay.startDomain events first "Halo2 BitZ circuit proof v1"
  let stop := (allFrames.extract 1 allFrames.size).findIdx (·.tag == TranscriptReplay.domainTag) + 1
  let fs := allFrames.extract 1 stop
  let begin := fs.findIdx fun f => f.tag == 0 &&
    events.extract f.payload f.stop == pallasReductionTag
  let log := ceilLg nEq
  unless log ≤ begin && begin < fs.size do throw "missing Pallas batching point or domain"
  let mut point := #[]
  for i in [begin-log:begin] do
    let f := fs[i]!
    unless f.tag == 1 && f.size == 64 do throw "invalid equation batching challenge"
    point := point.push (readLE events f.payload f.size % PallasRun.q)
  let eq := (PallasRun.equality point).extract 0 nEq
  let bat ← FieldRelation.exact "Pallas gate tables" fields (PallasRun.readGates shape instanceBytes grid values eq)
  let bat ← FieldRelation.exact "Pallas lookup tables" optional (PallasRun.readExtra bat eq (point.getD 0 0))
  match PallasRun.rounds p bat pads ⟨events,fs,begin+1,0⟩ with
  | .error msg _ => throw msg
  | .ok (foldPoint,eta,terminal) s =>
    let _ ← TranscriptReplay.replay events initial (fs.extract 0 s.pos)
    let some next := fs[s.pos]? | throw "missing post-Pallas trace"
    unless next.tag == 0 && next.size == 8 do throw "surplus masked Pallas messages"
    let cube := PallasRun.equality foldPoint
    let mut t := eta
    let mut powers := #[]
    let mut expected := bat.lin
    for a in terminal do
      powers := powers.push t
      expected := (expected+t*a)%PallasRun.q
      t := PallasRun.mul t eta
    let proj ← FieldRelation.exact "Pallas factor projection" fields
      (PallasRun.projectGates eq cube powers)
    let words ← FieldRelation.exact "Pallas lookup projection" optional
      (PallasRun.projectExtra eq foldPoint cube powers (point.getD 0 0) proj)
    let mut actual := 0
    for i in [:words.size] do actual := actual+words[i]!*bat.slots[i]!
    unless actual % PallasRun.q == expected do throw "Pallas projected dot product mismatch"
    let a ← match PallasRun.bridge p bat.constant ⟨events,fs,begin+1,0⟩ with
      | .ok v finalState =>
        unless finalState.pos == s.pos && finalState.pad == p.messages do
          throw "incomplete Pallas affine transcript replay"
        pure v
      | .error msg _ => throw msg
    let mut value := a.announced
    for i in [:pads.size] do value := value+a.coeff[i]!*pads[i]!
    unless value % PallasRun.q == expected do throw "Pallas bridge evaluation differs from slot projection"
    return (PallasRun.encodeWords words,PallasRun.encodeWords (#[a.announced] ++ a.coeff))

/-- Return only the witness-slot coefficients of the Pallas projection. -/
def pallasWeights (fields optional shape instanceBytes grid values data events : ByteArray) :
    Except String ByteArray := do
  return (← pallasProjection fields optional shape instanceBytes grid values data events).1

/-- Check the masked Pallas wire and its projection onto the packed witness slots. -/
def checkPallas (fields optional shape instanceBytes grid values data events : ByteArray) :
    Except String Unit := do
  let _ ← pallasWeights fields optional shape instanceBytes grid values data events
  return ()

end PQZcash.Hinoki.Spec
