module

public import PQZcash.Hinoki.Spec.Prover.BeepCommitment
public import PQZcash.Hinoki.Spec.Prover.OpeningWork

@[expose] public section

/-!
# Step 4. Reducing the BitZ products with GKR

Each column fold or auxiliary product is the root of a tree. The prover builds
the trees from the leaves up. GKR goes the other way, reducing a claim on a
layer to a claim on its children. Recomputing the layers lets us check every
masked round. At the leaves, each factor depends on at most one bit, so the
last evaluation gives a linear claim on the grid and its pads.
-/

namespace PQZcash.Hinoki.Spec
namespace ProductForest

open HonestRows HonestCommitment TranscriptReplay

structure Input where
  rowsLog : Nat
  columns : Nat
  active : Nat
  images : Array (Array Nat)
  trees : Std.HashMap Nat (Array Nat)

def readInput (p : Profile) (l : Layout) : FieldRelation.Read Input := do
  let r ← FieldRelation.readN 8
  let c ← FieldRelation.readN 8
  let a ← FieldRelation.readN 8
  let f ← FieldRelation.readN 8
  unless r == p.rowLog && c == l.logBits-r && c == 6 && (r == 14 || r == 16) &&
    a == p.columns && a ≤ 2^c && f == 2 do FieldRelation.failRead "invalid product-forest geometry"
  let rows := 2 ^ r
  let readWords (n : Nat) : FieldRelation.Read (Array Nat) := do
    FieldRelation.available (16*n)
    let cursor ← get
    let v := Array.ofFn (n := n) fun i => readLE cursor.bytes (cursor.pos+16*i.val) 16
    set {cursor with pos := cursor.pos+16*n}
    return v
  let mut images := #[]
  for _ in [:f] do images := images.push (← readWords rows)
  let n ← FieldRelation.readN 8
  let mut trees := {}
  for _ in [:n] do
    let lane ← FieldRelation.readN 8
    let len ← FieldRelation.readN 8
    unless len ≤ rows && lane < 8*2^c && !trees.contains lane &&
      !(lane / 2^c < 2 && lane % 2^c < a) do FieldRelation.failRead "invalid auxiliary tree lane"
    trees := trees.insert lane (← readWords len)
  return ⟨r,2^c,a,images,trees⟩

@[inline] def mul (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else if a == 1 then b else if b == 1 then a
  else timesSpaced (spaced a) b

/-- Image of a public integer under the BitZ exponent map, whose base is X. -/
def image (exponent : Nat) : Nat := Id.run do
  let mut point := 2
  let mut value := 1
  let mut e := exponent
  for _ in [:exponent.log2 + 1] do
    if e % 2 == 1 then value := mul value point
    e := e / 2
    point := mul point point
  return value

def eqTable (point : Array Nat) : Array Nat := Id.run do
  let mut ws := #[1]
  for x in point do
    let table := byteProducts x
    let half := ws.size
    for i in [:half] do
      let w := ws[i]!
      let hi := product table w
      ws := (ws.set! i (w ^^^ hi)).push hi
  return ws

structure Round where
  point : Nat
  challenge : Nat
  /-- Byte-spaced equality weights of the lower coordinates. -/
  lower : Array Nat
  scalars : Array Nat

def rounds (ys xs : Array Nat) : Array Round := Id.run do
  let mut out := #[]
  for j in [:ys.size] do
    let i := ys.size-1-j
    out := out.push ⟨ys[i]!, xs[i]!, (eqTable (ys.extract 0 i)).map spaced, byteProducts xs[i]!⟩
  return out

structure Plan where
  laneRounds : Array Round
  rowRounds : Array Round
  laneWeights : Array Nat
  expected : Array (Nat × Nat)
  children : Nat × Nat
  deriving Inhabited

structure LaneResult where
  rounds : Array (Nat × Nat)
  lo : Nat
  hi : Nat
  deriving Inhabited

/-- Reduce both child tables in the reverse coordinate order. The endpoint is one
when the current target coordinate is zero, and zero otherwise. -/
def reduce (a₀ a₁ : Array Nat) (rs : Array Round) : LaneResult := Id.run do
  let mut a := a₀
  let mut b := a₁
  let mut messages := #[]
  for r in rs do
    let n := a.size/2
    let mut aa := Array.emptyWithCapacity n
    let mut bb := Array.emptyWithCapacity n
    -- Adding the differences from one avoids multiplying the unit padding by its
    -- equality weights. The full equality table sums to one.
    let mut endValue := 1
    let mut top := 0
    for j in [:n] do
      let lo := a[j]!
      let hi := b[j]!
      let a1 := a[n+j]!
      let b1 := b[n+j]!
      let da := lo ^^^ a1
      let db := hi ^^^ b1
      let endpoint := (if r.point == 0 then mul a1 b1 else mul lo hi) ^^^ 1
      let quad := mul da db
      if endpoint != 0 then endValue := endValue ^^^ timesSpaced r.lower[j]! endpoint
      if quad != 0 then top := top ^^^ timesSpaced r.lower[j]! quad
      aa := aa.push (lo ^^^ product r.scalars da)
      bb := bb.push (hi ^^^ product r.scalars db)
    messages := messages.push (endValue,top)
    a := aa
    b := bb
  return ⟨messages,a[0]!,b[0]!⟩

structure Lane where
  root : Nat
  layers : Array LaneResult
  deriving Inhabited

def lane (leaves : Array Nat) (plans : Array Plan) : Lane := Id.run do
  let mut table := leaves
  let mut layers := #[]
  -- Build upwards; plan zero concerns the two blocks of lane roots above all rows.
  for step in [:plans.size-1] do
    let depth := plans.size-1-step
    let n := table.size/2
    let a := table.extract 0 n
    let b := table.extract n table.size
    table := Array.ofFn (n := n) fun i => mul a[i.val]! b[i.val]!
    layers := layers.push (reduce a b plans[depth]!.rowRounds)
  return ⟨table[0]!, layers.reverse⟩

def laneData (input : Input) (grid : @& ByteArray) (i : Nat) : Option (Array Nat) := Id.run do
  let rows := 2 ^ input.rowsLog
  if let some aux := input.trees[i]? then
    return some (aux ++ Array.replicate (rows-aux.size) 1)
  let col := i % input.columns
  let fold := i / input.columns
  if fold ≥ 2 || col ≥ input.active then return none
  let image := input.images[fold]!
  return some (Array.ofFn (n := rows) fun j =>
    let bit := col*rows+j.val
    if ((grid[bit/8]?.getD 0) >>> (bit%8).toUInt8) &&& 1 == 1 then image[j.val]! else 1)

/-- Public integer announcements and the initial lane challenge from the BitZ domain. -/
def readHeader (p : Profile) (l : Layout) (events : ByteArray) :
    Except String (OpeningWork.Schedule × Array Nat × Array Nat) := do
  let (start,active,_) ← readBinding events
  unless active == l.active do throw "GKR field layout"
  let frames ← readFrames events start (start+(events.size-start)/2)
  let domains := frames.filter (·.tag == domainTag)
  unless domains.size == 5 && events.extract domains[1]!.payload domains[1]!.stop ==
    bitzReductionDomain.toUTF8 do throw "GKR transcript domain"
  let fs ← readFrames events domains[1]!.stop domains[2]!.offset
  let laneLog := l.logBits-p.rowLog+2
  let mut s ← OpeningWork.reductionHeader fs events (p.rowLog == 16)
  let announcements := s.next
  let integerBytes := (64+p.rowLog+7)/8
  s ← s.consume absorbTag (integerBytes * 2 * p.columns) 1
  let mut roots := #[]
  for i in [:2*p.columns] do
    let value := readLE events (fs[announcements]!.payload + i * integerBytes) integerBytes
    unless value < 2 ^ (64+p.rowLog) do throw "GKR integer announcement width"
    roots := roots.push (image value)
  s ← s.consume absorbTag 3 1
  let afterPrimes ← OpeningWork.checkPrimeFrames events fs s.next
  s := {s with next := afterPrimes}
  s ← s.consume absorbTag 3 (OpeningWork.primeCount+2)
  let pointAt := s.next+1
  s ← s.challenge laneLog
  return (s, frameValues events fs pointAt laneLog, roots)

/-- Read the GKR challenges and subtract the masks from the announced coefficients and
children. The layers share two interpolated operand polynomials. -/
def readPlans (p : Profile) (l : Layout) (events data : ByteArray) : Except String (Array Plan × Array Nat) := do
  unless data.size == 16*l.active do throw "GKR field layout"
  let (header,initial,roots) ← readHeader p l events
  let fs := header.frames
  let laneLog := initial.size
  let mut s := header
  let mut point := initial
  let mut pad := l.witness
  let mut plans := #[]
  let m := p.rowLog+1
  for depth in [:m] do
    let mut xs := point
    let mut expected := #[]
    for j in [:point.size] do
      let i := point.size-1-j
      let atFrame := s.next
      s ← s.rounds 1
      let v := fieldAt events fs[atFrame]! ^^^ word128 data pad
      let h := fieldAt events fs[atFrame+1]! ^^^ word128 data (pad+1)
      expected := expected.push (v,h)
      xs := xs.set! i (fieldAt events fs[atFrame+3]!)
      pad := pad+2
    let childAt := s.next
    s ← s.batchedChildren
    let (a,b,c) := tripleIndices (l.witness+l.gkrRounds) m depth
    let child := (fieldAt events fs[childAt]! ^^^ word128 data a,
                  fieldAt events fs[childAt+1]! ^^^ word128 data b)
    unless word128 data c == mul (word128 data a) (word128 data b) do
      throw s!"GKR masking triple at layer {depth}"
    let lanes := laneLog + (if depth == 0 then 0 else 1)
    let lp := point.extract 0 lanes
    plans := plans.push ⟨rounds lp (xs.extract 0 lanes),
      rounds (point.extract lanes point.size) (xs.extract lanes xs.size), eqTable lp, expected, child⟩
    point := xs.push (fieldAt events fs[childAt+3]!)
  let atBatch := s.next
  s ← s.batchEvaluations events m
  let rho := fieldAt events fs[atBatch+1]!
  let weights := binaryBasis (m+1) rho
  let (a,b,_) := tripleIndices (l.witness+l.gkrRounds) m 0
  unless fieldAt events fs[atBatch+2]! == binaryEvaluation (word128 data) a weights &&
      fieldAt events fs[atBatch+3]! == binaryEvaluation (word128 data) b weights do
    throw "GKR batch evaluations"
  s ← s.challenge (m+3)
  unless s.next == fs.size && pad == l.witness+l.gkrRounds do throw "GKR transcript or mask length"
  return (plans,roots)

/-- Check row-round sums across all lanes, then reduce the two remaining lane tables. -/
def verify (input : Input) (grid : ByteArray) (plans : Array Plan) (roots : Array Nat) : Except String Unit := do
  let laneCount := input.columns * 8
  let mut jobs := #[]
  for i in [:laneCount] do
    jobs := jobs.push (Task.spawn fun _ => (laneData input grid i).map (lane · plans))
  let lanes := jobs.map Task.get
  for depth in [:plans.size] do
    let plan := plans[depth]!
    let mut endpoints := Array.replicate plan.rowRounds.size 1
    let mut quadratic := Array.replicate plan.rowRounds.size 0
    let mut a := #[]
    let mut b := #[]
    for i in [:laneCount] do
      let entry := lanes[i]!
      if depth == 0 then
        let root := entry.elim 1 Lane.root
        if i < laneCount/2 then a := a.push root else b := b.push root
      else if let some lane := entry then
        let child := lane.layers[depth-1]!
        let weight := plan.laneWeights[i]!
        for j in [:plan.rowRounds.size] do
          let (v,h) := child.rounds[j]!
          endpoints := endpoints.modify j (· ^^^ mul weight (v ^^^ 1))
          quadratic := quadratic.modify j (· ^^^ mul weight h)
        a := a.push child.lo
        b := b.push child.hi
      else
        a := a.push 1
        b := b.push 1
    if depth == 0 then
      for i in [:a.size] do
        let fold := i / input.columns
        let col := i % input.columns
        let announced := if fold < 2 && col < input.active then roots[fold*input.active+col]! else 1
        unless mul a[i]! b[i]! == announced do throw s!"GKR root differs from announcement in lane {i}"
    for j in [:plan.rowRounds.size] do
      unless (endpoints[j]!,quadratic[j]!) == plan.expected[j]! do
        throw s!"GKR row polynomial at layer {depth}, round {j}"
    let result := reduce a b plan.laneRounds
    for j in [:result.rounds.size] do
      unless result.rounds[j]! == plan.expected[plan.rowRounds.size+j]! do
        throw s!"GKR lane polynomial at layer {depth}, round {j}"
    unless (result.lo,result.hi) == plan.children do throw s!"GKR children at layer {depth}"

/-- Public announcement plus a linear form in committed mask words. -/
structure MaskForm where
  value : Nat
  terms : Array (Nat × Nat)
  deriving Inhabited

def MaskForm.scaled (a : MaskForm) (s : Nat) : MaskForm :=
  ⟨mul s a.value, a.terms.map fun (i,c) => (i,mul s c)⟩

def MaskForm.plus (a b : MaskForm) : MaskForm :=
  ⟨a.value ^^^ b.value, a.terms ++ b.terms⟩

/-- Follow the masked sumcheck recurrence and batch the layer equations and three polynomial evaluations.
The returned point includes the auxiliary branch coordinate immediately after the lane. -/
def maskProjection (p : Profile) (l : Layout) (events : ByteArray) :
    Except String (Array Nat × Nat × Array Nat) := do
  let (header,initial,roots) ← readHeader p l events
  let fs := header.frames
  let field := fun i => fieldAt events fs[i]!
  let columns := 2^(l.logBits-p.rowLog)
  let ws := eqTable initial
  let mut root := 1
  for i in [:roots.size] do
    root := root ^^^ mul ws[(i/p.columns)*columns+i%p.columns]! (roots[i]! ^^^ 1)
  let mut claim : MaskForm := ⟨root,#[]⟩
  let mut checks : Array MaskForm := #[]
  let mut point := initial
  let mut s := header
  let mut mask := 0
  let m := p.rowLog+1
  for depth in [:m] do
    for j in [:point.size] do
      let i := point.size-1-j
      let y := point[i]!
      let atFrame := s.next
      s ← s.rounds 1
      let x := field (atFrame+3)
      let prev := if y == 0 then 1 ^^^ x else mul x (inverse y)
      let endWeight := if y == 0 then x else 1 ^^^ x ^^^ mul (1 ^^^ y) prev
      let highWeight := mul x (1 ^^^ x)
      claim := (claim.scaled prev).plus
        ⟨mul endWeight (field atFrame) ^^^ mul highWeight (field (atFrame+1)),
         #[(mask,endWeight),(mask+1,highWeight)]⟩
      point := point.set! i x
      mask := mask+2
    let f := s.next
    s ← s.batchedChildren
    let (a,b,c) := tripleIndices l.gkrRounds m depth
    let left := field f
    let right := field (f+1)
    let z := field (f+3)
    checks := checks.push (claim.plus ⟨mul left right,#[(a,right),(b,left),(c,1)]⟩)
    claim := ⟨left ^^^ mul z (left ^^^ right),#[(a,1 ^^^ z),(b,z)]⟩
    point := point.push z
  let f := s.next
  s ← s.batchEvaluations events m
  let rho := field (f+1)
  let u := field (f+2)
  let v := field (f+3)
  let (a,b,c) := tripleIndices l.gkrRounds m 0
  let terms := fun (start : Nat) (weights : Array Nat) =>
    Array.ofFn (n := weights.size) fun i => (start+i.val, weights[i])
  let ab := binaryBasis (m+1) rho
  checks := checks ++ #[⟨u,terms a ab⟩, ⟨v,terms b ab⟩,
    ⟨mul u v,terms c (binaryBasis (2*m+1) rho)⟩]
  let batch := s.next+1
  s ← s.challenge checks.size
  unless s.next == fs.size && mask == l.gkrRounds do throw "GKR affine mask schedule"
  for i in [:checks.size] do
    claim := claim.plus (checks[i]!.scaled (field (batch+i)))
  let mut weights := Array.replicate (l.gkrRounds+tripleWords m) 0
  for (address,c) in claim.terms do weights := weights.modify address (· ^^^ c)
  return (point,claim.value,weights)

end ProductForest

/-- Recompute the honest GKR transcript from the committed mask words, witness grid,
two row-image vectors, and supplied auxiliary lane leaves. -/
def checkProductGKR (p : Profile) (l : Layout) (events grid data forest : ByteArray) : Except String Unit := do
  let f ← FieldRelation.exact "forest" forest (ProductForest.readInput p l)
  let (plans, roots) ← ProductForest.readPlans p l events data
  ProductForest.verify f grid plans roots

/-- The arithmetic side of the Step 5 batch, with grid weights factored by row and column. -/
structure ArithmeticContribution where
  /-- Three factors of the bit-indexed arithmetic form: row, column, and auxiliary padding.
  The column field multipliers are expanded into byte lookup tables. -/
  rows : Array Nat
  columns : Array (Array Nat)
  firstBit : Nat
  padding : Array Nat
  masks : Array Nat
  target : Nat

/-- Recover one grid or pad coefficient without expanding the full matrix. -/
@[inline] def ArithmeticContribution.weight (a : @& ArithmeticContribution) (bit : Nat) : Nat :=
  if bit ≥ a.firstBit && bit < a.firstBit + a.padding.size then a.padding[bit-a.firstBit]!
  else
    let col := bit/a.rows.size
    if col < a.columns.size then HonestRows.product a.columns[col]! a.rows[bit%a.rows.size]!
    else 0

/-- Derive the pre-batching arithmetic target, GKR mask prefix and weights of physical
witness bits. Auxiliary descriptors give the address and linear coefficient of each
bit-dependent leaf, or the value of a constant leaf. -/
def arithmeticProjection (p : Profile) (l : Layout) (events forest : ByteArray)
    (trees : Array (Nat × Array (Option Nat × Nat))) : Except String ArithmeticContribution := do
  let input ← FieldRelation.exact "forest" forest (ProductForest.readInput p l)
  let (point, announced, masks) ← ProductForest.maskProjection p l events
  let colLog := l.logBits-p.rowLog
  let laneLog := colLog+2
  let branch := point[laneLog]!
  let laneWeights := ProductForest.eqTable (point.extract 0 laneLog)
  let rowWeights := ProductForest.eqTable (point.extract (laneLog+1) point.size)
  let firstBit := 128*l.first
  let endBit := 128*l.witness
  unless firstBit ≤ endBit && endBit ≤ 2^l.logBits do throw "GKR arithmetic padding bounds"
  let mut padding := Array.replicate (endBit-firstBit) 0
  let mut target := announced ^^^ 1
  let mut remaining := input.trees
  for (lane,factors) in trees do
    let some leaves := remaining[lane]? | throw "GKR arithmetic auxiliary lane"
    unless leaves.size == factors.size do throw "GKR arithmetic auxiliary leaf count"
    remaining := remaining.erase lane
    let half := if lane < laneWeights.size then 1 ^^^ branch else branch
    let scale := HonestRows.byteProducts (ProductForest.mul half laneWeights[lane%laneWeights.size]!)
    for i in [:factors.size] do
      let (bit,coeff) := factors[i]!
      if let some b := bit then
        unless firstBit ≤ b && b < endBit do throw "GKR arithmetic factor address"
        if coeff != 0 then
          let w := HonestRows.product scale rowWeights[i]!
          padding := padding.modify (b-firstBit) (· ^^^ ProductForest.mul w coeff)
      else if coeff != 1 then
        let w := HonestRows.product scale rowWeights[i]!
        target := target ^^^ ProductForest.mul w (coeff ^^^ 1)
  unless remaining.isEmpty do throw "GKR arithmetic auxiliary lane missing"
  let folds := ProductForest.eqTable (point.extract colLog laneLog)
  let lo := HonestRows.byteProducts (ProductForest.mul (1 ^^^ branch) folds[0]!)
  let hi := HonestRows.byteProducts (ProductForest.mul (1 ^^^ branch) folds[1]!)
  let rows := Array.ofFn (n := rowWeights.size) fun i =>
    let coefficient := HonestRows.product lo (input.images[0]![i.val]! ^^^ 1) ^^^
      HonestRows.product hi (input.images[1]![i.val]! ^^^ 1)
    ProductForest.mul rowWeights[i.val]! coefficient
  let columns := (ProductForest.eqTable (point.extract 0 colLog)).extract 0 input.active
  return ⟨rows,columns.map HonestRows.byteProducts,firstBit,padding,masks,target⟩

end PQZcash.Hinoki.Spec
