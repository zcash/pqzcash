module

public import PQZcash.Hinoki.ZK.TranscriptScriptChain
public import PQZcash.Hinoki.ZK.RecoverySites

/-!
# A segment of a chain of a run as the run of one script

`TranscriptScriptChain` states each step of a chain as an operation of `Transcript`, for
blocks that are `WStage.Answered` and a chain that is at the start of the step. This file
derives both hypotheses for a run of the first stage of a layout, and composes the steps of a
segment of a chain.

## What is here

* **The blocks of a run are answered in each chain** (`WorkChainLayout.answered_q₁`). If
  each block of the first stage is the answer of the table to the query `q₁` of the layout
  at the messages of a prover so far, which is what the prover of the games asks, the blocks
  are `Answered` in every chain `k`, with the context, the gate and the header of `k` at the
  whole run, and `inC` the rounds of `k`. The layout must be valid.
* **A run that got past a step was at its start** (`wrun_reach`): a run that is not dead and
  has at most the steps `t` left was, after some blocks, at the start of `t`, and had more
  steps left before. **Before the gate of a chain opens its steps are empty**
  (`crunH_snd_of_gate_false`).
* **A segment** (`Recovery.Seg`): a list of sites of three kinds, a search of the circuit
  transcript, a sample of at most 32 bytes, and a sample of 33 to 64 bytes with its second
  block. `Recovery.segScript` is its script: at a search, absorb the messages of the framer
  and search; at a sample, absorb the messages of the framer and sample. It returns the
  number of the round after the segment and the values, a nonce or the bytes of a sample.
* **The run of the script of a segment** (`Recovery.Seg.run`). For answered blocks of a run
  that is not dead and got past the segment, if the chain is at the start of the segment
  inside its gate with the steps `H`: the script, run on the table from the transcript with
  the steps `H`, does not fail, and its transcript has the steps of the chain after the
  blocks of the segment. The samples and the nonces that the script returns are entries of
  that transcript. That they are the first bytes of the blocks of the `coin` rounds and the
  number of answers that failed is not stated.
* `Recovery.siteLens_lenAt` and `Recovery.seg_of_segOk`: the two hypotheses of `Seg.run` on
  the sites, for the stage of a list of sites and from a test that is evaluated.

## What is not claimed

* Nothing about the messages: the framer is a parameter, and the script absorbs what the
  framer gives at each round. That these are the strings of the Rust is not stated.
* Nothing about a run that is dead: if a search reached the cap of the model the run did not
  get past the segment, and `Transcript.circuitGrind` with that cap returns `none`.
* The other kinds of sites (a search of the compact proof or of the opening, a sample of
  more than 64 bytes) are not in `Seg`.
-/

@[expose] public section

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

/-! ## A run that got past a step was at its start -/

section Reach

variable {steps : List (WStep Block)}

/-- A block takes at most one step off the schedule, and then the schedule is at the start
of the next step. -/
theorem WState.step_todo_cases (s : WState Block) (b : Block) :
    (s.step b).todo = s.todo ∨
      ∃ st, s.todo = st :: (s.step b).todo ∧
        s.step b = ⟨(s.step b).todo, none, false, s.len + 1⟩ := by
  rcases s with ⟨todo, search, dead, len⟩
  by_cases hst : (WState.mk todo search dead len).stopped = true
  · left
    simp [WState.step, hst]
  · rw [Bool.not_eq_true] at hst
    rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩ <;> rcases search with _ | ⟨p, k⟩ <;>
        simp only [WState.step, hst, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, rfl⟩

/-- More blocks leave no more steps. -/
theorem foldl_step_todo_length_le (t : List Block) (s : WState Block) :
    (t.foldl WState.step s).todo.length ≤ s.todo.length := by
  induction t generalizing s with
  | nil => exact le_rfl
  | cons b t ih => exact (ih (s.step b)).trans (s.todo_length_step_le b)

/-- The whole run has no more steps left than the run on its first blocks. -/
theorem wrun_todo_length_le_take (bs : List Block) (i : ℕ) :
    (wrun steps bs).todo.length ≤ (wrun steps (bs.take i)).todo.length := by
  have e : wrun steps bs = (bs.drop i).foldl WState.step (wrun steps (bs.take i)) := by
    rw [← wrun_append, List.take_append_drop]
  rw [e]
  exact foldl_step_todo_length_le _ _

/-- Two lists of last steps of one schedule with the same length are equal. -/
theorem suffix_eq_of_length {α : Type} {l t u : List α} (ht : t <:+ l) (hu : u <:+ l)
    (h : t.length = u.length) : t = u := by
  rcases List.suffix_or_suffix_of_suffix ht hu with h' | h'
  · exact h'.eq_of_length h
  · exact (h'.eq_of_length h.symm).symm

/-- **A run that got past a step was at its start.** If a run on the schedule `steps` is not
dead and has at most as many steps left as `t`, a list of last steps of the schedule, then
after some number `r` of its blocks the schedule was at the start of `t`, and after fewer
blocks it had more steps left. -/
theorem wrun_reach {t : List (WStep Block)} (ht : t <:+ steps) :
    ∀ bs : List Block, (wrun steps bs).dead = false →
      (wrun steps bs).todo.length ≤ t.length →
      ∃ r, r ≤ bs.length ∧ wrun steps (bs.take r) = ⟨t, none, false, r⟩ ∧
        ∀ i, i < r → t.length < (wrun steps (bs.take i)).todo.length := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro _ hl
    have e : t = steps := ht.eq_of_length (le_antisymm ht.length_le hl)
    subst e
    exact ⟨0, le_rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | append_singleton bs b ih =>
    intro hd hl
    rw [wrun_snoc] at hd hl
    have hd' : (wrun steps bs).dead = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      rw [WState.dead_step h b] at hd
      exact absurd hd (by decide)
    by_cases hle : (wrun steps bs).todo.length ≤ t.length
    · obtain ⟨r, hr, hs, hlt⟩ := ih hd' hle
      refine ⟨r, by rw [List.length_append]; omega, ?_, fun i hi => ?_⟩
      · rw [List.take_append_of_le_length hr]
        exact hs
      · rw [List.take_append_of_le_length (by omega)]
        exact hlt i hi
    · rcases (wrun steps bs).step_todo_cases b with h | ⟨st, h1, h2⟩
      · rw [h] at hl
        exact absurd hl hle
      · have hlen : (wrun steps bs).len = bs.length := wrun_len steps bs
        have hsuf : ((wrun steps bs).step b).todo <:+ steps := by
          rw [← wrun_snoc]
          exact wrun_todo_suffix _ _
        have hl' : ((wrun steps bs).step b).todo.length = t.length := by
          have := congrArg List.length h1
          rw [List.length_cons] at this
          omega
        have ht' : ((wrun steps bs).step b).todo = t := suffix_eq_of_length hsuf ht hl'
        have hlen' : (bs ++ [b]).length = bs.length + 1 := by
          rw [List.length_append, List.length_singleton]
        refine ⟨bs.length + 1, hlen'.ge, ?_, fun i hi => ?_⟩
        · rw [← hlen', List.take_length, wrun_snoc, h2, ht', hlen, hlen']
        · rw [List.take_append_of_le_length (by omega)]
          have := wrun_todo_length_le_take (steps := steps) bs i
          omega

/-- **Before the gate of a chain opens, its steps are empty.** -/
theorem crunH_snd_of_gate_false {len blk : ℕ → ℕ} {circ gate : ℕ → Bool}
    {fr : ℕ → List (List UInt8)} {bs : List Block} :
    ∀ r, r ≤ bs.length → (∀ i, i < r → gate (wrun steps (bs.take i)).todo.length = false) →
      (crunH len blk circ gate steps fr (bs.take r)).2 = []
  | 0, _, _ => rfl
  | r + 1, hr, h => by
    have ih := crunH_snd_of_gate_false (len := len) (blk := blk) (circ := circ) (fr := fr) r
      (by omega) fun i hi => h i (by omega)
    have hg := h r (Nat.lt_succ_self r)
    rw [List.take_succ_eq_append_getElem (by omega), crunH_append]
    simp only [List.foldl_cons, List.foldl_nil, cstepH, chainAdd, crunH_fst, hg, ih,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- **A run that got past a `coin 2` step and the block `1` of its stream read their four
blocks.** -/
theorem wrun_coin_two_blocks {bs : List Block} {rest : List (WStep Block)} {r : ℕ}
    (hσ : wrun steps (bs.take r) = ⟨.coin 2 :: .coin 0 :: rest, none, false, r⟩)
    (hend : (wrun steps bs).todo.length ≤ rest.length) : r + 4 ≤ bs.length := by
  have h3 : r + 3 ≤ bs.length :=
    wrun_coin_blocks hσ (hend.trans (by rw [List.length_cons]; omega))
  have e1 := wrun_take_succ (steps := steps) (bs := bs) (i := r) (by omega)
  rw [hσ] at e1
  have e1' : wrun steps (bs.take (r + 1)) =
      ⟨.coin 2 :: .coin 0 :: rest, some (r, 0), false, r + 1⟩ := by
    rw [e1]
    simp [WState.step, WState.stopped]
  have e2 := wrun_take_succ (steps := steps) (bs := bs) (i := r + 1) (by omega)
  rw [e1'] at e2
  have e2' : wrun steps (bs.take (r + 1 + 1)) =
      ⟨.coin 2 :: .coin 0 :: rest, some (r, 1), false, r + 1 + 1⟩ := by
    rw [e2]
    simp [WState.step, WState.stopped]
  have e3 := wrun_take_succ (steps := steps) (bs := bs) (i := r + 1 + 1) (by omega)
  rw [e2'] at e3
  have e3' : (wrun steps (bs.take (r + 1 + 1 + 1))).todo = .coin 0 :: rest := by
    rw [e3]
    simp [WState.step, WState.stopped]
  by_contra hlt
  have e : r + 1 + 1 + 1 = bs.length := by omega
  rw [e, List.take_length] at e3'
  rw [e3', List.length_cons] at hend
  omega

end Reach

/-! ## A stage that ended in order read all its coins -/

section Ended

variable {steps : List (WStep Block)} {due : List Block → Bool} {n K : ℕ}
  {stop₀ : List Block → Bool} {b : List Block}

/-- While the stop rule `stopWithAt` lets a stage run, it has read at most `K` blocks that
are not blocks of `coin` rounds. -/
theorem length_le_of_running
    (hstop : ∀ i, i < b.length → stopWithAt due steps n K stop₀ (b.take i) = false) :
    ∀ i, i ≤ b.length → i ≤ K + (coinsOf steps (b.take i)).length
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have ih := length_le_of_running hstop i (by omega)
    have hs := hstop i (by omega)
    rw [List.take_succ_eq_append_getElem (by omega), coinsOf_snoc]
    by_cases hc : coinDue (wrun steps (b.take i)) = true
    · simp only [hc, ↓reduceIte, List.length_append, List.length_singleton]
      omega
    · simp only [stopWithAt, hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, List.length_take] at hs
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      omega

/-- **A stage that ended in order read all its coins.** If the stop rule `stopWithAt` let
the stage run before its last block, the stage ended at its budget of `n + K` blocks or at
the stop rule, it ended in order (`stageOkAt`) and the stop rule without searches does not
hold at its coins, then it read `n` blocks of `coin` rounds. A round is due only while the
schedule runs. -/
theorem coins_of_stage_end (hdue : ∀ bs, due bs = true → (wrun steps bs).stopped = false)
    (hstop : ∀ i, i < b.length → stopWithAt due steps n K stop₀ (b.take i) = false)
    (hfin : b.length = n + K ∨ stopWithAt due steps n K stop₀ b = true)
    (hok : stageOkAt due steps n K b = true) (hgo : stop₀ (coinsOf steps b) = false) :
    n ≤ (coinsOf steps b).length := by
  have hI := length_le_of_running hstop b.length le_rfl
  rw [List.take_length] at hI
  rcases hfin with hfin | hfin
  · omega
  by_contra hn
  have hK : ¬ n + K ≤ b.length := by omega
  simp only [stopWithAt, hgo, hn, hK, decide_false, Bool.or_false, Bool.and_false] at hfin
  by_cases hc : coinDue (wrun steps b) = true
  · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hfin
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hfin
    simp only [stageOkAt, hc, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hok
    rcases hok.2 with ⟨hd, hlt⟩ | ⟨-, he⟩
    · rcases hfin with h | h
      · rw [hdue b hd] at h
        exact absurd h (by decide)
      · omega
    · omega

/-- The last steps of a list of steps have at most its `coin` steps. -/
theorem coinCount_le_of_suffix {t u : List (WStep Block)} (h : t <:+ u) :
    coinCount t ≤ coinCount u := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rcases a with lead | ⟨lead, ok, cap⟩
    · exact ih.trans (Nat.le_succ _)
    · exact ih

/-- **A run that read all the coins of its schedule is past every step before a `coin`
step.** -/
theorem wrun_past_of_coins {rest : List (WStep Block)} (hrest : rest <:+ steps)
    (hc : 0 < coinCount rest) (hn : coinCount steps ≤ (coinsOf steps b).length) :
    (wrun steps b).todo.length ≤ rest.length := by
  have hadd := coinsOf_length_add steps b
  rcases List.suffix_or_suffix_of_suffix (wrun_todo_suffix steps b) hrest with h | h
  · exact h.length_le
  · have := coinCount_le_of_suffix h
    omega

end Ended

/-! ## The blocks of a run are answered in each chain -/

namespace WStage

/-- The query of a round reads the messages of the framer only up to that round. -/
theorem queryR_congr (W : WStage) (circ gate : ℕ → Bool) (ctx : Context)
    (H0 : List Transcript.Entry) {fr fr' : ℕ → List (List UInt8)} (bs : List Block)
    (h : ∀ k ≤ bs.length, fr k = fr' k) :
    W.queryR circ gate ctx H0 fr bs = W.queryR circ gate ctx H0 fr' bs := by
  unfold queryR
  rw [chashed_congr W.steps bs h]

end WStage

namespace WorkChainLayout

variable {L : WorkChainLayout}

/-- **The blocks of a run of the first stage are answered in each chain.** If each block of
the first stage is the answer of the table to the query `q₁` at the messages of the prover
so far, then in every chain `k` the blocks of the rounds of `k` are the answers to the
queries of `k`: with the context `k`, the gate of `k`, the header of `k` read off the whole
run and the framer at the messages of the whole run. `inC` says that the step of the round
is a step of `k`. -/
theorem answered_q₁ (hL : L.Valid) (msg : List Block → List UInt8) (root : Digest)
    (k : Context) (O : blake2s.Tables) {b : List Block}
    (h : ∀ i (hi : i < b.length), b[i] = O .transcript
      (L.q₁ root (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i))) :
    L.st₁.Answered L.circ₁ (L.gate k) k
      (absorbs (L.pre₁ k (msgsFrom msg [] b) b) ++
        .absorbed root.toList :: absorbs (L.post₁ k (msgsFrom msg [] b) b))
      (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b)
      (fun t => L.chainOf (L.st₁.steps.length - t) = k) O b := by
  intro i hi hin
  have hk : L.chainAt (b.take i) = k := hin
  have hgt : L.gate k (wrun L.st₁.steps (b.take i)).todo.length = true := by
    rw [← hk]
    exact gate_chainAt hL (b.take i)
  rw [h i hi, q₁, hk, WStage.queryC_eq_queryR, pre₁_take msg hi.le hgt,
    post₁_take msg hi.le hgt]
  congr 1
  refine WStage.queryR_congr _ _ _ _ _ _ fun j hj => ?_
  rw [List.length_take] at hj
  exact frameAt_take _ _ msg hi (by omega)

end WorkChainLayout

/-! ## A segment and its script -/

namespace Recovery

/-- A list of sites of the three kinds that `TranscriptScriptChain` covers: a search of the
circuit transcript; a sample of at most 32 bytes; a sample of 33 to 64 bytes with the site
of its second block. -/
inductive Seg : List Site → Prop
  | nil : Seg []
  | circuit {t : List Site} : Seg t → Seg (.circuit :: t)
  | short {n : ℕ} {t : List Site} : 0 < n → n ≤ 32 → Seg t → Seg (.sample n :: t)
  | long {n : ℕ} {t : List Site} : 32 < n → n ≤ 64 → Seg t →
      Seg (.sample n :: .more 1 n :: t)

/-- The test of `Seg`, to evaluate. The first argument is the number of bytes of a sample of
more than 32 bytes whose second block is the next site, if there is one. -/
def segOk : Option ℕ → List Site → Bool
  | none, [] => true
  | none, .circuit :: t => segOk none t
  | none, .sample n :: t =>
    decide (0 < n) && decide (n ≤ 64) && segOk (if 32 < n then some n else none) t
  | some n, .more i n' :: t => decide (i = 1) && decide (n' = n) && segOk none t
  | _, _ => false

/-- The script of a list of sites, from the round `r`: at a search of the circuit
transcript, absorb the messages of the framer at the round and search with the cap `cap`;
at a sample, absorb the messages of the framer at the round and sample. A search that
accepts the nonce `j` takes `3 + j + 1` rounds; a sample takes 3 rounds, or 4 with a second
block. The site of a second block has no operation of its own. The value is the round after
the sites and the values of the operations in order: the nonce of a search, the bytes of a
sample. -/
def segScript (fr : ℕ → List (List UInt8)) (cap : ℕ) :
    List Site → ℕ → Script (ℕ × List (ℕ ⊕ List UInt8))
  | [], r => pure (r, [])
  | .circuit :: t, r =>
    Script.absorbAll (fr r) >>= fun _ => Script.circuitWork cap >>= fun j =>
      segScript fr cap t (r + 3 + j + 1) >>= fun p => pure (p.1, .inl j :: p.2)
  | .sample n :: t, r =>
    Script.absorbAll (fr r) >>= fun _ => Script.sample n >>= fun x =>
      segScript fr cap t (r + if n ≤ 32 then 3 else 4) >>= fun p => pure (p.1, .inr x :: p.2)
  | _ :: t, r => segScript fr cap t r

/-- The bytes of the samples and the numbers of the blocks of a stage are those of the
sites `t`, which are the steps before the last `base` steps. -/
def SiteLens (len blk : ℕ → ℕ) (base : ℕ) : List Site → Prop
  | [] => True
  | a :: t => len (base + t.length + 1) = a.len ∧ blk (base + t.length + 1) = a.blk ∧
      SiteLens len blk base t

/-- The stage of a list of sites has the bytes and the numbers of the blocks of each part of
the list. -/
theorem siteLens_lenAt (s : List Site) : ∀ (t p : List Site),
    SiteLens (lenAt (p ++ t ++ s)) (blkAt (p ++ t ++ s)) s.length t
  | [], _ => trivial
  | a :: t, p => by
    have e : (p ++ a :: t ++ s).length - (s.length + t.length + 1) = p.length := by
      simp only [List.length_append, List.length_cons]
      omega
    have hget : (p ++ a :: t ++ s)[p.length]? = some a := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [lenAt, e, hget]
      rfl
    · rw [blkAt, e, hget]
      rfl
    · have h := siteLens_lenAt s t (p ++ [a])
      rw [List.append_assoc p [a] t, List.singleton_append] at h
      exact h

/-- The test `segOk`, in its two states: a list that passes is a segment, and a list that
passes after a sample of more than 32 bytes is a segment with that sample before it. -/
theorem seg_of_segOk_aux : ∀ (t : List Site), (segOk none t = true → Seg t) ∧
    ∀ n, 32 < n → n ≤ 64 → segOk (some n) t = true → Seg (.sample n :: t)
  | [] => ⟨fun _ => .nil, fun n _ _ h => by simp [segOk] at h⟩
  | .circuit :: t =>
    ⟨fun h => .circuit ((seg_of_segOk_aux t).1 (by simpa only [segOk] using h)),
      fun n _ _ h => by simp [segOk] at h⟩
  | .sample n :: t => by
    refine ⟨fun h => ?_, fun n' _ _ h => by simp [segOk] at h⟩
    simp only [segOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h64⟩, ht⟩ := h
    by_cases h32 : 32 < n
    · simp only [h32, ↓reduceIte] at ht
      exact (seg_of_segOk_aux t).2 n h32 h64 ht
    · simp only [h32, ↓reduceIte] at ht
      exact .short h0 (by omega) ((seg_of_segOk_aux t).1 ht)
  | .more i m :: t => by
    refine ⟨fun h => by simp [segOk] at h, fun n h32 h64 h => ?_⟩
    simp only [segOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hm⟩, ht⟩ := h
    subst hi hm
    exact .long h32 h64 ((seg_of_segOk_aux t).1 ht)
  | .compact _ :: _ => ⟨fun h => by simp [segOk] at h, fun n _ _ h => by simp [segOk] at h⟩
  | .beep _ :: _ => ⟨fun h => by simp [segOk] at h, fun n _ _ h => by simp [segOk] at h⟩
  | .digest :: _ => ⟨fun h => by simp [segOk] at h, fun n _ _ h => by simp [segOk] at h⟩

/-- **The test `segOk` is sound**: a list that passes is a segment. -/
theorem seg_of_segOk {t : List Site} (h : segOk none t = true) : Seg t :=
  (seg_of_segOk_aux t).1 h

/-! ## The run of the script of a segment -/

section Run

variable {W : WStage} {circ gate : ℕ → Bool} {ctx : Context} {H0 : List Transcript.Entry}
  {fr : ℕ → List (List UInt8)} {inC : ℕ → Prop} {O : blake2s.Tables} {bs : List Block}
  {m : ℕ} {bb : ℕ → ℕ} {rest : List (WStep Block)}

/-- The transcript after the strings `xs` are absorbed on the steps `H0 ++ H`. -/
theorem absorbed_state (ctx : Context) (H0 H : List Transcript.Entry)
    (xs : List (List UInt8)) :
    ({ (⟨ctx, H0 ++ H⟩ : Transcript) with
        history := H0 ++ H ++ xs.map Transcript.Entry.absorbed } : Transcript) =
      ⟨ctx, H0 ++ (H ++ absorbs xs)⟩ :=
  congrArg (Transcript.mk ctx) (List.append_assoc H0 H _)

/-- **The run of the script of a segment is the segment of the chain.** Let the blocks `bs`
of a run of the stage `W` be answered in a chain, the run not be dead, and have at most the
steps `rest` left. If after `r` blocks the chain is at the start of the steps of the
segment `t`, with the steps `H`, and every step of the segment is inside the gate of the
chain, a step of the chain (`inC`), of the circuit format, with the bytes and the numbers of
blocks of its site: then the script of the segment, run on the table from the transcript
with the steps `H`, returns a round `r'` and values, and its transcript has the steps of the
chain after `r'` blocks, where the schedule is at the start of `rest`. The cap of the
searches is that of the model, `2 ^ 10 * m`. -/
theorem Seg.run {t : List Site} (hseg : Seg t)
    (ha : W.Answered circ gate ctx H0 fr inC O bs)
    (hend : (wrun W.steps bs).todo.length ≤ rest.length)
    (hdead : (wrun W.steps bs).dead = false) :
    ∀ {r : ℕ} {H : List Transcript.Entry},
      crunH W.len W.blk circ gate W.steps fr (bs.take r) =
        (⟨t.map (Site.step m bb) ++ rest, none, false, r⟩, H) →
      (∀ k, rest.length < k → k ≤ rest.length + t.length →
        gate k = true ∧ circ k = true ∧ inC k) →
      SiteLens W.len W.blk rest.length t →
      ∃ r' o H', (segScript fr (2 ^ 10 * m) t r).runAt O ⟨ctx, H0 ++ H⟩ =
          some ((r', o), ⟨ctx, H0 ++ H'⟩) ∧
        crunH W.len W.blk circ gate W.steps fr (bs.take r') =
          (⟨rest, none, false, r'⟩, H') := by
  induction hseg with
  | nil =>
    intro r H hσ _ _
    exact ⟨r, [], H, rfl, hσ⟩
  | @circuit t _ ih =>
    intro r H hσ hpos hlens
    have hlen : (t.map (Site.step m bb) ++ rest).length = rest.length + t.length := by
      rw [List.length_append, List.length_map, Nat.add_comm]
    have hσ' : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
        (⟨.work 2 circuitWorkOk (2 ^ 10 * m) :: (t.map (Site.step m bb) ++ rest), none, false,
          r⟩, H) := by
      simpa only [List.map_cons, Site.step, List.cons_append] using hσ
    obtain ⟨hg, hc, hin⟩ := hpos (rest.length + t.length + 1) (by omega)
      (by rw [List.length_cons]; omega)
    rw [← hlen] at hg hc hin
    have hs : wrun W.steps (bs.take r) =
        ⟨.work 2 circuitWorkOk (2 ^ 10 * m) :: (t.map (Site.step m bb) ++ rest), none, false,
          r⟩ := by
      rw [← crunH_fst (len := W.len) (blk := W.blk) (circ := circ) (gate := gate) W.steps fr
        (bs.take r), hσ']
    obtain ⟨j, hcap, hj, hno, hacc⟩ :=
      wrun_work_blocks hs (hend.trans (by rw [hlen]; omega)) hdead
    obtain ⟨hgrind, hσ₁⟩ := WStage.circuitGrind_of_work ha hσ' hg hc hin (fun _ => rfl) hj
      hcap (fun i hi => hno i hi _) hacc
    obtain ⟨r', o, H', hrun, hσ₂⟩ := ih hσ₁
      (fun k h1 h2 => hpos k h1 (by rw [List.length_cons]; omega)) hlens.2.2
    refine ⟨r', .inl j :: o, H', ?_, hσ₂⟩
    rw [segScript, Script.runAt_bind, Script.runAt_absorbAll, Option.bind_some,
      absorbed_state, Script.runAt_bind, Script.runAt_circuitWork, hgrind, Option.bind_some,
      Script.runAt_bind, hrun, Option.bind_some, Script.runAt_pure]
  | @short n t h0 h32 _ ih =>
    intro r H hσ hpos hlens
    have hlen : (t.map (Site.step m bb) ++ rest).length = rest.length + t.length := by
      rw [List.length_append, List.length_map, Nat.add_comm]
    have hσ' : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
        (⟨.coin 2 :: (t.map (Site.step m bb) ++ rest), none, false, r⟩, H) := by
      simpa only [List.map_cons, Site.step, List.cons_append] using hσ
    obtain ⟨hg, -, hin⟩ := hpos (rest.length + t.length + 1) (by omega)
      (by rw [List.length_cons]; omega)
    have hl : W.len (rest.length + t.length + 1) = n := hlens.1
    rw [← hlen] at hg hin hl
    have hs : wrun W.steps (bs.take r) =
        ⟨.coin 2 :: (t.map (Site.step m bb) ++ rest), none, false, r⟩ := by
      rw [← crunH_fst (len := W.len) (blk := W.blk) (circ := circ) (gate := gate) W.steps fr
        (bs.take r), hσ']
    have hr := wrun_coin_blocks hs (hend.trans (by rw [hlen]; omega))
    obtain ⟨hsample, hσ₁⟩ := WStage.sample_of_coin ha hσ' hr hg hin (by rw [hl]; exact h0)
      (by rw [hl]; exact h32)
    rw [hl] at hsample hσ₁
    obtain ⟨r', o, H', hrun, hσ₂⟩ := ih hσ₁
      (fun k h1 h2 => hpos k h1 (by rw [List.length_cons]; omega)) hlens.2.2
    refine ⟨r', .inr ((bs[r + 2]'(by omega)).toList.take n) :: o, H', ?_, hσ₂⟩
    rw [segScript, Script.runAt_bind, Script.runAt_absorbAll, Option.bind_some,
      absorbed_state, Script.runAt_bind, Script.runAt_sample, hsample, Option.bind_some,
      Script.runAt_bind]
    simp only [h32, ↓reduceIte]
    rw [hrun, Option.bind_some, Script.runAt_pure]
  | @long n t h32 h64 _ ih =>
    intro r H hσ hpos hlens
    have hlen : (t.map (Site.step m bb) ++ rest).length = rest.length + t.length := by
      rw [List.length_append, List.length_map, Nat.add_comm]
    have hσ' : crunH W.len W.blk circ gate W.steps fr (bs.take r) =
        (⟨.coin 2 :: .coin 0 :: (t.map (Site.step m bb) ++ rest), none, false, r⟩, H) := by
      simpa only [List.map_cons, Site.step, List.cons_append] using hσ
    obtain ⟨hg₂, -, hin₂⟩ := hpos (rest.length + t.length + 2) (by omega)
      (by simp only [List.length_cons]; omega)
    obtain ⟨hg₁, -, hin₁⟩ := hpos (rest.length + t.length + 1) (by omega)
      (by simp only [List.length_cons]; omega)
    obtain ⟨hl₂, -, hl₁, hb, hlens'⟩ := hlens
    have hl₂ : W.len (rest.length + (Site.more 1 n :: t).length + 1) = n := hl₂
    have hl₁ : W.len (rest.length + t.length + 1) = n := hl₁
    have hb : W.blk (rest.length + t.length + 1) = 1 := hb
    have e2 : rest.length + (Site.more 1 n :: t).length + 1 = rest.length + t.length + 2 := by
      rw [List.length_cons]
      omega
    rw [e2] at hl₂
    rw [← hlen] at hg₂ hin₂ hg₁ hin₁ hl₂ hl₁ hb
    have hs : wrun W.steps (bs.take r) =
        ⟨.coin 2 :: .coin 0 :: (t.map (Site.step m bb) ++ rest), none, false, r⟩ := by
      rw [← crunH_fst (len := W.len) (blk := W.blk) (circ := circ) (gate := gate) W.steps fr
        (bs.take r), hσ']
    have hr := wrun_coin_two_blocks hs (hend.trans (by rw [hlen]; omega))
    obtain ⟨hsample, hσ₁⟩ :=
      WStage.sample_of_coin_two ha hσ' hr hg₂ hg₁ hin₂ hin₁ hb hl₂ hl₁ h32 h64
    obtain ⟨r', o, H', hrun, hσ₂⟩ := ih hσ₁
      (fun k h1 h2 => hpos k h1 (by simp only [List.length_cons]; omega)) hlens'
    refine ⟨r', .inr (((bs[r + 2]'(by omega)).toList ++
      (bs[r + 3]'(by omega)).toList).take n) :: o, H', ?_, hσ₂⟩
    have h32' : ¬ n ≤ 32 := by omega
    have hmore : segScript fr (2 ^ 10 * m) (.more 1 n :: t) (r + 4) =
        segScript fr (2 ^ 10 * m) t (r + 4) := rfl
    rw [segScript, Script.runAt_bind, Script.runAt_absorbAll, Option.bind_some,
      absorbed_state, Script.runAt_bind, Script.runAt_sample, hsample, Option.bind_some,
      Script.runAt_bind]
    simp only [h32', ↓reduceIte]
    rw [hmore, hrun, Option.bind_some, Script.runAt_pure]

end Run

end Recovery

/-! ## A segment at the start of a chain of a layout -/

namespace WorkChainLayout

variable {L : WorkChainLayout}

/-- **A segment at the start of a chain of a run of the first stage, as the run of its
script.** Let the schedule of the first stage of a valid layout be that of the sites
`p ++ t ++ s`, with the bytes and the numbers of blocks of these sites, let the chain `c`
of the circuit format start after the sites `p`, and let `t` be a segment (`Recovery.Seg`)
of steps of `c`. If each block of the run `b` is the answer of the table to the query `q₁`
at the messages `msg` of a prover so far, and the run is not dead and has at most the steps
of `s` left: there are rounds `r` and `r'` such that the schedule is at the start of the segment
after `r` blocks and at its end after `r'`, and the script of the segment with the messages
of the framer of the run, run on the table from the transcript of `c` with its header,
returns `r'` and its transcript has the header and the steps of the chain `c` after `r'`
blocks.

The header is the one the layout gives `c` at the whole run: `pre₁`, the first root and
`post₁`. Nothing is said of what the framer gives; it is the framer of the layout at the
messages `msg` of the whole run. -/
theorem segment_run (hL : L.Valid) (msg : List Block → List UInt8) (root : Digest)
    (c : Context) (O : blake2s.Tables) {b : List Block} {p t s : List Recovery.Site} {m : ℕ}
    {bb : ℕ → ℕ}
    (hsteps : L.st₁.steps = (p ++ t ++ s).map (Recovery.Site.step m bb))
    (hlen : L.st₁.len = Recovery.lenAt (p ++ t ++ s))
    (hblk : L.st₁.blk = Recovery.blkAt (p ++ t ++ s))
    (hstart : L.start c = p.length)
    (hcof : ∀ i, p.length ≤ i → i < p.length + t.length → L.chainOf i = c)
    (hcirc : L.circ c = true) (hseg : Recovery.Seg t)
    (h : ∀ i (hi : i < b.length), b[i] = O .transcript
      (L.q₁ root (msgsFrom msg [] (b.take i) ++ [msg (b.take i)]) (b.take i)))
    (hdead : (wrun L.st₁.steps b).dead = false)
    (hend : (wrun L.st₁.steps b).todo.length ≤ s.length) :
    ∃ r r' o H', r ≤ b.length ∧
      wrun L.st₁.steps (b.take r) =
        ⟨(t ++ s).map (Recovery.Site.step m bb), none, false, r⟩ ∧
      (Recovery.segScript (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b) (2 ^ 10 * m) t
          r).runAt O
          ⟨c, absorbs (L.pre₁ c (msgsFrom msg [] b) b) ++
            .absorbed root.toList :: absorbs (L.post₁ c (msgsFrom msg [] b) b)⟩ =
        some ((r', o), ⟨c, (absorbs (L.pre₁ c (msgsFrom msg [] b) b) ++
            .absorbed root.toList :: absorbs (L.post₁ c (msgsFrom msg [] b) b)) ++ H'⟩) ∧
      crunH L.st₁.len L.st₁.blk L.circ₁ (L.gate c) L.st₁.steps
          (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b) (b.take r') =
        (⟨s.map (Recovery.Site.step m bb), none, false, r'⟩, H') := by
  have ha := answered_q₁ hL msg root c O h
  have hsplit : L.st₁.steps = p.map (Recovery.Site.step m bb) ++
      (t.map (Recovery.Site.step m bb) ++ s.map (Recovery.Site.step m bb)) := by
    rw [hsteps, List.map_append, List.map_append, List.append_assoc]
  have hlen₁ : L.st₁.steps.length = p.length + (t.length + s.length) := by
    rw [hsplit]
    simp only [List.length_append, List.length_map]
  have hsuf : t.map (Recovery.Site.step m bb) ++ s.map (Recovery.Site.step m bb) <:+
      L.st₁.steps := ⟨_, hsplit.symm⟩
  have hts : (t.map (Recovery.Site.step m bb) ++ s.map (Recovery.Site.step m bb)).length =
      t.length + s.length := by
    simp only [List.length_append, List.length_map]
  obtain ⟨r, hr, hs, hlt⟩ := wrun_reach hsuf b hdead (by rw [hts]; omega)
  have hgate : ∀ i, i < r → L.gate c (wrun L.st₁.steps (b.take i)).todo.length = false := by
    intro i hi
    have h1 := hlt i hi
    have h2 := (wrun_todo_suffix L.st₁.steps (b.take i)).length_le
    rw [hts] at h1
    rw [gate, hstart, decide_eq_false_iff_not]
    omega
  have hσ : crunH L.st₁.len L.st₁.blk L.circ₁ (L.gate c) L.st₁.steps
      (frameAt L.frame₁ L.st₁.steps (msgsFrom msg [] b) b) (b.take r) =
      (⟨t.map (Recovery.Site.step m bb) ++ s.map (Recovery.Site.step m bb), none, false, r⟩,
        []) :=
    Prod.ext ((crunH_fst _ _ _).trans hs) (crunH_snd_of_gate_false r hr hgate)
  have hpos : ∀ k, (s.map (Recovery.Site.step m bb)).length < k →
      k ≤ (s.map (Recovery.Site.step m bb)).length + t.length →
      L.gate c k = true ∧ L.circ₁ k = true ∧ L.chainOf (L.st₁.steps.length - k) = c := by
    intro k h1 h2
    rw [List.length_map] at h1 h2
    have hk := hcof (L.st₁.steps.length - k) (by omega) (by omega)
    refine ⟨?_, ?_, hk⟩
    · rw [gate, hstart, decide_eq_true_eq]
      omega
    · rw [circ₁, hk, hcirc]
  have hlens : Recovery.SiteLens L.st₁.len L.st₁.blk
      (s.map (Recovery.Site.step m bb)).length t := by
    rw [hlen, hblk, List.length_map]
    exact Recovery.siteLens_lenAt s t p
  obtain ⟨r', o, H', hrun, hσ'⟩ := hseg.run ha
    (by rw [List.length_map]; exact hend) hdead hσ hpos hlens
  rw [List.append_nil] at hrun
  refine ⟨r, r', o, H', hr, ?_, hrun, hσ'⟩
  rw [hs, List.map_append]

end WorkChainLayout

end PQZcash.Hinoki.ZK
