module

public import PQZcash.Hinoki.Common.Decode.Work
public import PQZcash.Hinoki.Common.Extraction

@[expose] public section

/-!
# A polynomial bound for the S1 extraction work model

Take the expanded verification parameters as input. They depend only on
the key and may be computed before the game. Count the proof and the
entire log, including variable-length query inputs. No new oracle is
consulted. The output agrees with `Common.extract` on every proof byte
string, including malformed ones.

The polynomial is uniform over schedules and logs. The cost of a packed
decoder call is as in `gsPrice`, with an arbitrary polynomial price for
backend operations. The cost of compiling and executing these primitives
on a specific machine lies outside the model.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis
open _root_.Polynomial

/-- Charge a fixed overhead per answer and address, the payload length
in bytes and the bit length of the block counter. -/
def querySize (x : blake3.Query) : ℕ :=
  let input := blake3Input x
  65 + input.2.1.length + input.2.2.size

def volume (log : blake3.Log) : ℕ := (log.map fun e => querySize e.1).sum

/-- Sizes are in bytes, entries and field words. In particular a code
with n positions contributes n to the size, even if its header encodes
only the logarithm. -/
def inputSize (params : Parameters) (log : blake3.Log) (bytes : List UInt8) : ℕ :=
  let p := params.schedule.policy
  let s := setting p .first
  1 + bytes.length + volume log + params.shape.rounds + p.dataWords + occupied p +
    2 ^ p.packedLog + s.code.lanes + s.code.positions + s.code.positions.log2

section Prices

variable {R : Type} [CommSemiring R]

/-- Parsing, two transcript lookups and materializing all the first
tree's rows. A path uses at most one scan per level and one for the leaf. -/
def readPrice (bytes rounds b n height : R) : R :=
  (bytes + rounds + 64)^2 + (2 + n * (height + 1)) * (b + 128)

/-- Final candidate checks include the two binding evaluations. The
mask recovery scans the copies and reads the corresponding message. -/
def finishPrice (n k lanes packed active slots count : R) : R :=
  batchPrice n k lanes count + count * (2 * (packed + 128)^2 + packed) +
    active * (slots + 1) * (packed + 1)

def envelope (x extra : R) : R :=
  readPrice x x x x x + x * perLane x extra +
    finishPrice x x x x x x (x^2 + 65536 + 1)

end Prices

variable (price : Polynomial ℕ)

/-- One uniform polynomial for every key and query log, given the
polynomial price of the packed decoder backend. -/
noncomputable def workPolynomial : Polynomial ℕ :=
  envelope X (price.comp (backendLimit X))

theorem workPolynomial_eval (x : ℕ) :
    (workPolynomial price).eval x = envelope x (price.eval (backendLimit x)) := by
  simp [workPolynomial, envelope, readPrice, finishPrice, perLane, backendLimit,
    stepPrice, batchPrice, gsPrice, matrixPrice, eval_comp]

variable (backend : BackendWork)

def measured (params : Parameters) (log : blake3.Log) (bytes : List UInt8) :
    Option Message × ℕ :=
  let p := params.schedule.policy
  let s := setting p .first
  let cost := readPrice bytes.length params.shape.rounds (volume log)
    s.code.positions s.code.positions.log2
  match decodeProof? params.shape bytes with
  | none => (none, cost)
  | some proof =>
    let w := cacheRows (firstWord log proof.root (Johnson.firstCode p))
    let points := pointsOf p log proof.root proof.mixerSeed
    let (ws, work) := meter backend s (Setting.lanesOf w) s.code.lanes
    let candidates := ws.filter (isCandidate p w points (bindingClaims proof.bindingValues))
    let msg := match candidates.argmax priority with
      | none => []
      | some full => Fixed.unmasked p full
    (some msg, cost + work + finishPrice s.code.positions (2 ^ s.rank) s.code.lanes
      (2 ^ p.packedLog) p.dataWords (occupied p) ws.length)

variable {key : Key} {params : Parameters}
  (log : blake3.Log) (bytes : List UInt8)

theorem measured_eq (hp : parameters? key = some params) :
    (measured backend params log bytes).1 = extract key log bytes := by
  simp only [measured, extract, hp, Bind.bind, Option.bind]
  cases decodeProof? params.shape bytes with
  | none => rfl
  | some proof => simp only [meter_eq]; rfl

theorem measured_bound (hb : BackendBound backend price)
    (hp : parameters? key = some params) :
    (measured backend params log bytes).2 ≤
      (workPolynomial price).eval (inputSize params log bytes) := by
  rw [workPolynomial_eval]
  let x := inputSize params log bytes
  let p := params.schedule.policy
  let s := setting p .first
  have hn : s.code.positions ≤ x := by simp only [x, inputSize, s, p]; lia
  have hw : s.code.lanes ≤ x := by simp only [x, inputSize, s, p]; lia
  have hk := (dimension_le s).trans hn
  have h := (ranges_of_parameters hp).first
  have read : readPrice bytes.length params.shape.rounds (volume log)
      s.code.positions s.code.positions.log2 ≤ readPrice x x x x x := by
    unfold readPrice
    gcongr <;> simp only [x, inputSize, s, p] <;> lia
  unfold measured envelope
  dsimp only
  split
  · exact read.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · rename_i proof heq
    let u : s.Word := Setting.lanesOf (cacheRows (firstWord log proof.root (Johnson.firstCode p)))
    have mw := meter_bound backend s u hb h (first_dimension hp) hn s.code.lanes hw
    have ml : (meter backend s u s.code.lanes).1.length ≤ x^2 + 65536 + 1 := by
      rw [meter_eq]
      apply (length_prefixes s h u _).trans
      have b := (list_le s h).trans (show s.code.positions ^ 2 + 65536 ≤ x^2 + 65536 by gcongr)
      exact Nat.add_le_add_right b _
    refine Nat.add_le_add (Nat.add_le_add read (mw.trans (Nat.mul_le_mul_right _ hw))) ?_
    have packed : 2 ^ p.packedLog ≤ x := by simp only [x, inputSize, p]; lia
    have active : p.dataWords ≤ x := by simp only [x, inputSize, p]; lia
    have slots : occupied p ≤ x := by simp only [x, inputSize, p]; lia
    unfold finishPrice batchPrice
    gcongr <;> exact ml

end PQZcash.Hinoki.Common.Decode
