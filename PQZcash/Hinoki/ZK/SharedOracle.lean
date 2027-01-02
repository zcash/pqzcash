module
public import PQZcash.Hinoki.ZK.Release
public import PQZcash.Hinoki.ZK.FiatShamirPlainForget

@[expose] public section

/-!
# Coupling two programs on the same random oracle

An oracle log is private. Asking a question early and caching its answer
does not change a later program's result distribution. By induction the
entire first program can run before the second. This gives a joint run
whose marginals are the individual runs, even if their query orders differ.

Every outcome in the joint support comes from one table of answers. Thus a
fixed-table proof of agreement on checked publications suffices. We never
sample a uniform function on the infinite domain of byte strings.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {α β : Type}

private theorem answers (A : Blake2sComp α) {l r : blake2s.Log}
    (h : ∀ x, l.dlookup x = r.dlookup x) :
    (A.runRandom l).map Prod.fst = (A.runRandom r).map Prod.fst := by
  induction A generalizing l r with
  | pure => simp only [runRandom, PMF.pure_map]
  | query i t k ih =>
    rw [runRandom, runRandom, h ⟨i, t⟩]
    cases r.dlookup (⟨i,t⟩ : blake2s.Query) with
    | some u => exact ih u h
    | none =>
      dsimp only
      rw [PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun u => ih u (dlookup_cons_congr h _))

private theorem prefetch (A : Blake2sComp α) (L : blake2s.Log)
    (i : Blake2sOracle) (t : blake2s.domain i)
    (fresh : L.dlookup (⟨i,t⟩ : blake2s.Query) = none) :
    ((uniform (blake2s.range i)).bind fun a =>
      (A.runRandom (⟨⟨i,t⟩,a⟩ :: L)).map Prod.fst) = (A.runRandom L).map Prod.fst := by
  induction A generalizing L with
  | pure => simp only [runRandom, PMF.pure_map, PMF.bind_const]
  | query j u k ih =>
    by_cases e : (⟨j,u⟩ : blake2s.Query) = ⟨i,t⟩
    · cases e
      simp only [runRandom, List.dlookup_cons_eq, fresh, PMF.map_bind]
    have skip (a : blake2s.range i) :
        (⟨⟨i,t⟩,a⟩ :: L).dlookup (⟨j,u⟩ : blake2s.Query) = L.dlookup ⟨j,u⟩ :=
      List.dlookup_cons_ne _ _ e
    simp only [runRandom, skip]
    cases h : L.dlookup (⟨j,u⟩ : blake2s.Query) with
    | some b => exact ih b L fresh
    | none =>
      simp only [PMF.map_bind]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun b => ?_)
      have f : (⟨⟨j,u⟩,b⟩ :: L).dlookup (⟨i,t⟩ : blake2s.Query) = none := by
        rw [List.dlookup_cons_ne _ _ (Ne.symm e), fresh]
      refine Eq.trans ?_ (ih b _ f)
      refine congrArg _ (funext fun a => answers (k b) ?_)
      intro x
      rcases eq_or_ne x (⟨j,u⟩ : blake2s.Query) with rfl | hx
      · rw [List.dlookup_cons_eq, List.dlookup_cons_ne _ _ e, List.dlookup_cons_eq]
      rcases eq_or_ne x (⟨i,t⟩ : blake2s.Query) with rfl | hy
      · rw [List.dlookup_cons_ne _ _ hx, List.dlookup_cons_eq, List.dlookup_cons_eq]
      rw [List.dlookup_cons_ne _ _ hx, List.dlookup_cons_ne _ _ hy,
        List.dlookup_cons_ne _ _ hy, List.dlookup_cons_ne _ _ hx]

private theorem ignorePrefix (A : Blake2sComp α) (B : Blake2sComp β) (L : blake2s.Log) :
    ((A.runRandom L).bind fun y => (B.runRandom y.2).map Prod.fst) =
      (B.runRandom L).map Prod.fst := by
  induction A generalizing L with
  | pure => rw [runRandom, PMF.pure_bind]
  | query i t k ih =>
    rw [runRandom]
    cases h : L.dlookup (⟨i,t⟩ : blake2s.Query) with
    | some a => exact ih a L
    | none =>
      simp only [PMF.bind_bind, ih]
      exact prefetch B L i t h

/-- Run the checked and proposed observers with the same coins and cached
answers. Only the proposed observer's answer on a checked failure is free. -/
theorem agrees_of_tables {Ω : Type} (μ : PMF Ω) (checked : Ω → Blake2sComp (Bool × α))
    (actual : Ω → Blake2sComp α)
    (agree : ∀ r ∈ μ.support, ∀ O : blake2s.Tables,
      ((checked r).runTables O).1 = true →
      (actual r).runTables O = ((checked r).runTables O).2) :
    Agrees (μ.bind fun r => ((actual r).runRandom []).map fun y => some y.1)
      (μ.bind fun r => ((checked r).runRandom []).map fun y => some y.1) := by
  let both (r : Ω) : Blake2sComp ((Bool × α) × α) := do
    let c ← checked r
    let a ← actual r
    MultiOracleComp.pure (c, a)
  let law := μ.bind fun r => (both r).runRandom []
  have left : law.map (fun y => some y.1.1) =
      μ.bind fun r => ((checked r).runRandom []).map fun y => some y.1 := by
    simp only [law, both, runRandom_bind, PMF.map_bind, runRandom, PMF.pure_map,
      PMF.bind_const]
    rfl
  have right : law.map (fun y => some y.1.2) =
      μ.bind fun r => ((actual r).runRandom []).map fun y => some y.1 := by
    simp only [law, both, runRandom_bind, PMF.map_bind, runRandom, PMF.pure_map]
    refine congrArg _ (funext fun r => ?_)
    have eq := congrArg (PMF.map some) (ignorePrefix (checked r) (actual r) [])
    rw [PMF.map_bind, PMF.map_comp] at eq
    simpa only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind] using eq
  rw [← left, ← right]
  apply agrees_of_shared_draw
  intro y hy h
  obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  obtain ⟨O, he, _⟩ := exists_tables_of_mem_support hy
  simp only [both, runTables_bind, runTables] at he
  have hb : ((checked r).runTables O).1 = true := by
    rw [← he] at h
    simpa using h
  exact congrArg some (by rw [← he]; exact agree r hr O hb)

end PQZcash.Hinoki.ZK.Release
