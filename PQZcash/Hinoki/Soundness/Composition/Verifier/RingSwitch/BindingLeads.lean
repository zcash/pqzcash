module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingReplay

@[expose] public section

/-!
# The replay of a lead through the weights of the bound bits

A lead of the shape of `betaLead` and of `firstLead` for a circuit: a step `X` that returns the
messages `m` of the sumcheck over the products, the step of the weights of the bound bits, the
absorbed bytes of a value `A p` of the parameter, the absorbed bytes of the target
`tgt m weights`, and then a step `Z m`. The target is the part that does not take the weights
and `c.boundConstant weights` (`htgt`).

`bindingLeadReplay`: such a lead has the replay that the tests take (`LeadReplay`), with

* the parameter `mk xa`, for the value `xa` that the bytes after the weights spell (`hmk`: `A`
  of it is `xa`);
* the oracles `weightTables` of the history with the weights `solveWeights c v`, for `v` the
  recorded target less the part that does not take the weights, at the messages that the
  entries of `X` spell.

A run that leaves the state took weights whose `boundConstant` is `v`; the solved weights have
the same `boundConstant` (`boundConstant_boundWeights`), so the replay absorbs the same target.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open Bitz (fieldBytes)
open PQZcash.Hinoki.RingSwitch.Gates

variable {π δ : Type}

/-! ## Steps in sequence, by their results -/

/-- Steps in sequence, grouped either way, leave the same. -/
theorem result_bind_assoc {σ α β γ : Type} (a : Step σ α) (f : α → Step σ β)
    (g : β → Step σ γ) (O : blake3.Tables) (s : σ) :
    ((a >>= f) >>= g).result O s = (a >>= fun x => f x >>= g).result O s := by
  simp only [Step.result_bind]
  cases a.result O s with
  | error e => rfl
  | ok p => rfl

/-- A step after one that only returns is that step. -/
theorem result_pure_bind {σ α β : Type} (x : α) (f : α → Step σ β) (O : blake3.Tables)
    (s : σ) : (Pure.pure x >>= f).result O s = (f x).result O s := by
  rw [Step.result_bind, Step.result_pure]

/-- Steps in sequence whose second steps leave the same leave the same. -/
theorem result_bind_congr {σ α β : Type} {a : Step σ α} {f g : α → Step σ β}
    (h : ∀ x O s, (f x).result O s = (g x).result O s) (O : blake3.Tables) (s : σ) :
    (a >>= f).result O s = (a >>= g).result O s := by
  simp only [Step.result_bind]
  cases a.result O s with
  | error e => rfl
  | ok p => exact h p.1 O p.2

/-- **The solved weights give the constant of the bindings of any weights that the step took.**
-/
theorem boundConstant_boundWeights {c : Circuit} {O : blake3.Tables} {e last : Bitz.Exchange}
    {w : Array F128} (h : (bindingStep c).result O e = .ok (w, last)) :
    c.boundConstant (boundWeights c (solveWeights c (c.boundConstant w))) = c.boundConstant w := by
  rcases of_bindingStep h with ⟨hnone, rfl, -⟩ | ⟨bindings, hsome, -, -⟩
  · unfold boundWeights
    rw [hnone]
  · cases hfirst : firstConstant c with
    | none => rw [boundConstant_of_none hfirst, boundConstant_of_none hfirst]
    | some k =>
      refine boundConstant_solve hfirst _ _ fun i hi => ?_
      unfold boundWeights
      obtain ⟨placement, hplacement⟩ := Option.isSome_iff_exists.mp hsome
      rw [hplacement]
      rw [length_boundList] at hi
      simp [Array.getD_eq_getD_getElem?, hi]

/-- The number of entries of a lead through the weights. -/
def bindingLeadEntries (c : Circuit) (nX nZ : ℕ) : ℕ := nX + (bindingEntries c + (1 + (1 + nZ)))

/-- The bytes that a lead through the weights reads. -/
def bindingLeadConsume (c : Circuit) (nX : ℕ) (cX cZ : Bool → List Transcript.Entry → List UInt8) :
    Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind nX cX (Consume.bind (bindingEntries c) Consume.none
    (Consume.bind 1 Consume.none (Consume.bind 1 Consume.none cZ)))

/-- The bytes of the entry at a place of the last entries of a state. -/
def entryBytes (n place : ℕ) (t : Transcript) : List UInt8 :=
  ((lastEntries n t).getD place (.absorbed [])).payload

/-- **The oracles of the replay of a lead through the weights**: those of the history, with the
weights that give the recorded target, at the messages that the entries of `X` spell. -/
def bindingTables (c : Circuit) (nX nZ : ℕ) (sX : List Transcript.Entry → BinaryMessages)
    (tgt : BinaryMessages → Array F128 → F128) (t : Transcript) : blake3.Tables :=
  let n := bindingLeadEntries c nX nZ
  let m := sX ((lastEntries n t).take nX)
  weightTables t.history (solveWeights c
    (Bitz.fieldOfBytes (entryBytes n (nX + bindingEntries c + 1) t) - tgt m #[]))

/-- **The parameter of the replay of a lead through the weights**: the one whose value the
bytes after the weights spell. -/
def bindingParam (c : Circuit) (nX nZ : ℕ) (mk : F128 → π) (t : Transcript) : π :=
  mk (Bitz.fieldOfBytes (entryBytes (bindingLeadEntries c nX nZ) (nX + bindingEntries c) t))

section

variable {c : Circuit} {X : Bitz.Step BinaryMessages} {nX nZ : ℕ}
  {cX cZ : Bool → List Transcript.Entry → List UInt8} {sX : List Transcript.Entry → BinaryMessages}
  {A : π → F128} {mk : F128 → π} {tgt : BinaryMessages → Array F128 → F128}
  {Z : BinaryMessages → Bitz.Step δ} {lead : π → Bitz.Step δ}

/-- What a run of a lead through the weights did, step by step. -/
theorem of_bindingLead
    (hlead : ∀ p O e, (lead p).result O e = (X >>= fun m => bindingStep c >>= fun w =>
      RingSwitch.absorb (fieldBytes (A p)) >>= fun _ =>
        RingSwitch.absorb (fieldBytes (tgt m w)) >>= fun _ => Z m).result O e)
    {O : blake3.Tables} {p : π} {first e : Bitz.Exchange} {d : δ}
    (h : (lead p).result O first = .ok (d, e)) :
    ∃ m e₁ w e₂, X.result O first = .ok (m, e₁) ∧ (bindingStep c).result O e₁ = .ok (w, e₂)
      ∧ (Z m).result O { e₂ with transcript :=
          (e₂.transcript.absorb (fieldBytes (A p))).absorb (fieldBytes (tgt m w)) }
        = .ok (d, e) := by
  rw [hlead] at h
  obtain ⟨m, e₁, hx, h⟩ := Step.of_result_bind h
  obtain ⟨w, e₂, hb, h⟩ := Step.of_result_bind h
  obtain ⟨u, e₃, ha, h⟩ := Step.of_result_bind h
  obtain ⟨u', e₄, ht, h⟩ := Step.of_result_bind h
  have ha' : (RingSwitch.absorb (fieldBytes (A p))).result O e₂
      = .ok ((), { e₂ with transcript := e₂.transcript.absorb (fieldBytes (A p)) }) := rfl
  have ht' : (RingSwitch.absorb (fieldBytes (tgt m w))).result O e₃
      = .ok ((), { e₃ with transcript := e₃.transcript.absorb (fieldBytes (tgt m w)) }) := rfl
  rw [ha', Except.ok.injEq, Prod.mk.injEq] at ha
  rw [ht', Except.ok.injEq, Prod.mk.injEq] at ht
  obtain ⟨-, rfl⟩ := ha
  obtain ⟨-, rfl⟩ := ht
  exact ⟨m, e₁, w, e₂, hx, hb, h⟩

/-- The entry at the end of a front of a list. -/
theorem getD_append_cons {l₁ l₂ : List Transcript.Entry} {x d : Transcript.Entry} :
    (l₁ ++ x :: l₂).getD l₁.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- **What a run of a lead through the weights did**, entry by entry: the entries of `X`, of the
weights, the two targets and those of `Z`; what it read; and that it kept the width of a nonce
and the context. -/
theorem bindingLead_parts
    (hlead : ∀ p O e, (lead p).result O e = (X >>= fun m => bindingStep c >>= fun w =>
      RingSwitch.absorb (fieldBytes (A p)) >>= fun _ =>
        RingSwitch.absorb (fieldBytes (tgt m w)) >>= fun _ => Z m).result O e)
    (hX : Plays nX cX X) (hZ : ∀ m, Plays nZ cZ (Z m))
    {O : blake3.Tables} {p : π} {first e : Bitz.Exchange} {d : δ}
    (h : (lead p).result O first = .ok (d, e)) :
    ∃ m e₁ w e₂ ex eb ez, X.result O first = .ok (m, e₁)
      ∧ (bindingStep c).result O e₁ = .ok (w, e₂)
      ∧ (Z m).result O { e₂ with transcript :=
          (e₂.transcript.absorb (fieldBytes (A p))).absorb (fieldBytes (tgt m w)) }
        = .ok (d, e)
      ∧ ex.length = nX ∧ eb.length = bindingEntries c ∧ ez.length = nZ
      ∧ Added first e₁ ex ∧ Added e₁ e₂ eb
      ∧ Added { e₂ with transcript :=
          (e₂.transcript.absorb (fieldBytes (A p))).absorb (fieldBytes (tgt m w)) } e ez
      ∧ e₁.compactWork = first.compactWork ∧ e₂.compactWork = e₁.compactWork
      ∧ e.compactWork = e₂.compactWork
      ∧ first.bytes = cX first.compactWork ex ++ e₁.bytes ∧ e₂.bytes = e₁.bytes
      ∧ e₂.bytes = cZ e₂.compactWork ez ++ e.bytes := by
  obtain ⟨m, e₁, w, e₂, hx, hb, hz⟩ := of_bindingLead hlead h
  obtain ⟨ex, hlx, hax, hwx, hbx, -⟩ := hX O first m e₁ hx
  obtain ⟨eb, hlb, hab⟩ := adds_bindingStep c O e₁ w e₂ hb
  obtain ⟨ez, hlz, haz, hwz, hbz, -⟩ := hZ m O _ d e hz
  have hkeep : e₂.bytes = e₁.bytes ∧ e₂.compactWork = e₁.compactWork := by
    rcases of_bindingStep hb with ⟨-, -, rfl⟩ | ⟨bindings, -, hex, -⟩
    · exact ⟨rfl, rfl⟩
    · rw [result_bindingExchange, Except.ok.injEq, Prod.mk.injEq] at hex
      rw [← hex.2]
      exact ⟨rfl, rfl⟩
  exact ⟨m, e₁, w, e₂, ex, eb, ez, hx, hb, hz, hlx, hlb, hlz, hax, hab, haz, hwx, hkeep.2, hwz,
    hbx, hkeep.1, hbz⟩

/-- **A lead through the weights has the replay that the tests take**, against the oracles of
the history with the solved weights, for the parameter that the entries spell. -/
theorem bindingLeadReplay {spell : List Transcript.Entry → δ}
    (hlead : ∀ p O e, (lead p).result O e = (X >>= fun m => bindingStep c >>= fun w =>
      RingSwitch.absorb (fieldBytes (A p)) >>= fun _ =>
        RingSwitch.absorb (fieldBytes (tgt m w)) >>= fun _ => Z m).result O e)
    (hX : Plays nX cX X) (hsX : Spells nX sX fun _ : Unit => X) (hZ : ∀ m, Plays nZ cZ (Z m))
    (hmk : ∀ x, A (mk x) = x) (htgt : ∀ m w, tgt m w = tgt m #[] + c.boundConstant w)
    (hspells : Spells (bindingLeadEntries c nX nZ) spell lead) :
    LeadReplay lead (bindingLeadEntries c nX nZ) (bindingLeadConsume c nX cX cZ) spell
      (bindingTables c nX nZ sX tgt) (bindingParam c nX nZ mk) := by
  -- The entries and the bytes of a run, in one list.
  have hall : ∀ (p : π) (O : blake3.Tables) (first e : Bitz.Exchange) (d : δ),
      (lead p).result O first = .ok (d, e) →
      ∃ m e₁ w e₂ ex eb ez, X.result O first = .ok (m, e₁)
        ∧ (bindingStep c).result O e₁ = .ok (w, e₂)
        ∧ (Z m).result O { e₂ with transcript :=
            (e₂.transcript.absorb (fieldBytes (A p))).absorb (fieldBytes (tgt m w)) }
          = .ok (d, e)
        ∧ ex.length = nX ∧ eb.length = bindingEntries c ∧ ez.length = nZ
        ∧ Added first e₁ ex ∧ Added e₁ e₂ eb
        ∧ Added { e₂ with transcript :=
            (e₂.transcript.absorb (fieldBytes (A p))).absorb (fieldBytes (tgt m w)) } e ez
        ∧ e₁.compactWork = first.compactWork ∧ e₂.compactWork = e₁.compactWork
        ∧ e.compactWork = e₂.compactWork
        ∧ first.bytes = cX first.compactWork ex ++ e₁.bytes ∧ e₂.bytes = e₁.bytes
        ∧ e₂.bytes = cZ e₂.compactWork ez ++ e.bytes
        ∧ Added first e (ex ++ (eb ++ ([Transcript.Entry.absorbed (fieldBytes (A p))]
            ++ ([Transcript.Entry.absorbed (fieldBytes (tgt m w))] ++ ez))))
        ∧ (ex ++ (eb ++ ([Transcript.Entry.absorbed (fieldBytes (A p))]
            ++ ([Transcript.Entry.absorbed (fieldBytes (tgt m w))] ++ ez)))).length
          = bindingLeadEntries c nX nZ
        ∧ bindingLeadConsume c nX cX cZ first.compactWork (ex ++ (eb ++
            ([Transcript.Entry.absorbed (fieldBytes (A p))] ++ ([Transcript.Entry.absorbed (fieldBytes (tgt m w))] ++ ez))))
          = cX first.compactWork ex ++ cZ first.compactWork ez := by
    intro p O first e d h
    obtain ⟨m, e₁, w, e₂, ex, eb, ez, hx, hb, hz, hlx, hlb, hlz, hax, hab, haz, hwx, hwb, hwz,
      hbx, hbb, hbz⟩ := bindingLead_parts hlead hX hZ h
    refine ⟨m, e₁, w, e₂, ex, eb, ez, hx, hb, hz, hlx, hlb, hlz, hax, hab, haz, hwx, hwb, hwz,
      hbx, hbb, hbz, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [haz.context]
      exact hab.context.trans hax.context
    · rw [haz.history]
      show ((e₂.transcript.history ++ _) ++ _) ++ ez = _
      rw [hab.history, hax.history]
      simp
    · simp [bindingLeadEntries, hlx, hlb, hlz]
      omega
    · simp only [bindingLeadConsume, Consume.bind, Consume.none, List.take_left' hlx,
        List.drop_left' hlx, List.drop_left' hlb, List.nil_append,
        List.singleton_append, List.drop_succ_cons, List.drop_zero]
  refine ⟨hspells, ?_, fun _ => rfl, ?_⟩
  · intro p O first d e h
    obtain ⟨m, e₁, w, e₂, ex, eb, ez, -, -, -, -, -, -, -, -, -, hwx, hwb, hwz, hbx, hbb, hbz,
      hadded, hlength, hconsume⟩ := hall p O first e d h
    refine ⟨_, hlength, hadded, by rw [hwz, hwb, hwx], ?_⟩
    rw [hconsume, hbx, ← hbb, hbz, hwb, hwx, List.append_assoc]
  · intro O p first e d hctx h rest
    obtain ⟨m, e₁, w, e₂, ex, eb, ez, hx, hb, hz, hlx, hlb, hlz, hax, hab, haz, hwx, hwb, hwz,
      hbx, hbb, hbz, hadded, hlength, hconsume⟩ := hall p O first e d h
    set entries := ex ++ (eb ++ ([Transcript.Entry.absorbed (fieldBytes (A p))]
      ++ ([Transcript.Entry.absorbed (fieldBytes (tgt m w))] ++ ez))) with hentries
    have hlast : lastEntries (bindingLeadEntries c nX nZ) e.transcript = entries := by
      rw [← hlength]
      exact lastEntries_of_append hadded.history
    have htake : e.transcript.history.take
        (e.transcript.history.length - bindingLeadEntries c nX nZ) = first.transcript.history := by
      rw [← hlength]
      exact take_of_append hadded.history
    -- Contexts along the run.
    have hctx₂ : OrdinaryContext e₂.transcript.context := by
      have h4 : e.transcript.context = e₂.transcript.context := haz.context
      rw [← h4]; exact hctx
    have hctx₁ : OrdinaryContext e₁.transcript.context := by
      rw [← hab.context]; exact hctx₂
    have hctx₀ : OrdinaryContext first.transcript.context := by
      rw [← hax.context]; exact hctx₁
    -- The prefixes of the history at the end.
    have hpre₂ : e₂.transcript.history <+: e.transcript.history := by
      rw [haz.history]
      show e₂.transcript.history <+: ((e₂.transcript.history ++ _) ++ _) ++ ez
      rw [List.append_assoc, List.append_assoc]
      exact List.prefix_append _ _
    have hpre₁ : e₁.transcript.history <+: e.transcript.history := by
      refine List.IsPrefix.trans ?_ hpre₂
      rw [hab.history]
      exact List.prefix_append _ _
    -- The messages, the parameter and the weights that the entries give.
    have hm : sX ((lastEntries (bindingLeadEntries c nX nZ) e.transcript).take nX) = m := by
      rw [hlast, hentries, List.take_left' hlx]
      obtain ⟨ex', hlx', hax', hm'⟩ := hsX () O first m e₁ hx
      have hsame : ex' = ex := by
        have h1 := hax'.history
        rw [hax.history] at h1
        exact (List.append_cancel_left h1).symm
      rw [hm', hsame]
    have hreord : entries = (ex ++ eb) ++ (Transcript.Entry.absorbed (fieldBytes (A p))
        :: Transcript.Entry.absorbed (fieldBytes (tgt m w)) :: ez) := by
      rw [hentries]; simp
    have hreord' : entries = (ex ++ eb ++ [Transcript.Entry.absorbed (fieldBytes (A p))])
        ++ (Transcript.Entry.absorbed (fieldBytes (tgt m w)) :: ez) := by
      rw [hentries]; simp
    have hxa : Bitz.fieldOfBytes
        (entryBytes (bindingLeadEntries c nX nZ) (nX + bindingEntries c) e.transcript) = A p := by
      rw [entryBytes, hlast, hreord, show nX + bindingEntries c = (ex ++ eb).length by
        simp [hlx, hlb], getD_append_cons]
      exact Bitz.fieldOfBytes_fieldBytes _
    have hxt : Bitz.fieldOfBytes
        (entryBytes (bindingLeadEntries c nX nZ) (nX + bindingEntries c + 1) e.transcript)
          = tgt m w := by
      rw [entryBytes, hlast, hreord', show nX + bindingEntries c + 1
        = (ex ++ eb ++ [Transcript.Entry.absorbed (fieldBytes (A p))]).length by
        simp [hlx, hlb]; omega, getD_append_cons]
      exact Bitz.fieldOfBytes_fieldBytes _
    have hf : bindingTables c nX nZ sX tgt e.transcript
        = weightTables e.transcript.history (solveWeights c (c.boundConstant w)) := by
      unfold bindingTables
      dsimp only
      rw [hm, hxt, htgt m w, add_sub_cancel_left]
    have hparam : A (bindingParam c nX nZ mk e.transcript) = A p := by
      rw [bindingParam, hmk, hxa]
    have hstart : startOf (bindingLeadEntries c nX nZ) (bindingLeadConsume c nX cX cZ)
        first.compactWork e.transcript rest
          = { first with bytes := cX first.compactWork ex
              ++ (cZ first.compactWork ez ++ rest) } := by
      unfold startOf
      rw [hlast, htake, hconsume, hadded.context, List.append_assoc]
    have habs : ∀ (O' : blake3.Tables) (msg : List UInt8) (E : Bitz.Exchange),
        (RingSwitch.absorb msg).result O' E
          = .ok ((), { E with transcript := E.transcript.absorb msg }) := fun _ _ _ => rfl
    obtain ⟨ex', -, hax', -, -, hreplayX⟩ := hX O first m e₁ hx
    have hex : ex' = ex := by
      have h1 := hax'.history
      rw [hax.history] at h1
      exact (List.append_cancel_left h1).symm
    subst hex
    obtain ⟨ez', -, haz', -, -, hreplayZ⟩ := hZ m O _ d e hz
    have hez : ez' = ez := by
      have h1 := haz'.history
      rw [haz.history] at h1
      exact (List.append_cancel_left h1).symm
    subst hez
    rw [hf, hstart, hlead, Step.result_bind,
      hreplayX hctx₀ _ hpre₁ _ (weightTables_transcript _ _) _]
    dsimp only
    rw [Step.result_bind, (bindingStep_weightTables hb hctx₁ hpre₂ _ _).2.2]
    dsimp only
    rw [Step.result_bind, habs]
    dsimp only
    rw [Step.result_bind, habs]
    dsimp only
    rw [hparam, htgt m (boundWeights _ _), boundConstant_boundWeights hb, ← htgt m w,
      show first.compactWork = e₂.compactWork from (hwb.trans hwx).symm]
    exact hreplayZ hctx₂ _ (List.prefix_refl _) _ (weightTables_transcript _ _) rest

end

end PQZcash.Hinoki.Composition.RingSwitchTie
