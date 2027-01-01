module

public import PQZcash.Hinoki.Soundness.Beep.Rounds
public import PQZcash.Hinoki.Soundness.Join.Opening

@[expose] public section

/-!
# The numbers of a key's policy that the opening's ties ask for

The opening's ties ask three things of a policy's numbers: that the proof of work in front of
each round has 64 bits at most, which the product of a proof of work with the block behind it
needs, that there is one point that binds the second level at least, and that the number of
positions of each level divides `2 ^ 128`, so that the low bits of a sampled field element are
a uniform position. This file proves the three for every policy of a key.

`Policy.new?` takes its parameters from small ranges: the committed message has `2 ^ 10` to
`2 ^ 18` words, the two rates are `2 ^ -4` to `2 ^ -7` and `2 ^ -5` to `2 ^ -8`, the second
level has 3 or 4 folds, an explicit slack is `2 ^ -8` to `2 ^ -14`, and the work of a query is
24 bits at most. The work of a fold challenge and of a batching challenge are computed from the
level's threshold, which depends only on these. So the kernel computes them at every
combination of the parameters (`works_first_le`, `works_second_le`: 288 and 576 of them).

* `work_le_of_policy?`: for a key's policy, every round's proof of work has 64 bits at most.
* `pin_pos_of_policy?`: for a key's policy, there is a point that binds the second level.
* `positions_dvd_of_policy?`: for a key's policy, the number of positions of each level is a
  power of two that divides `2 ^ 128`.

## What is proved, and what is not

The three, for every policy that `Key.policy?` gives. Nothing here bounds the work from below.
-/

namespace PQZcash.Hinoki.Composition.Opening

open Beep (Policy Round Tier Part Slacks)

/-- The bits of work of a level's fold challenge and of its batching challenge, by the
logarithms of its code and its slack. -/
def worksOf (messageLog lanesLog rate : ℕ) (slack : Option ℕ) : ℕ × ℕ :=
  (arity ((Beep.Johnson.threshold ⟨messageLog, lanesLog, rate⟩ slack).outside + 1
      + 2 * (Beep.Johnson.threshold ⟨messageLog, lanesLog, rate⟩ slack).list),
    arity (Beep.Johnson.threshold ⟨messageLog, lanesLog, rate⟩ slack).list)

/-- The slacks that key generation takes: none, or `2 ^ -8` to `2 ^ -14`. -/
def slackRange : List (Option ℕ) := none :: (List.range' 8 7).map some

/-- **The work of the first level's challenges is 64 bits at most**, at every message, rate and
slack that key generation takes. -/
theorem works_first_le : ∀ packedLog ∈ List.range' 10 9, ∀ rate ∈ List.range' 4 4,
    ∀ slack ∈ slackRange,
      (worksOf packedLog 4 rate slack).1 ≤ 64 ∧ (worksOf packedLog 4 rate slack).2 ≤ 64 := by
  decide +kernel

/-- **The work of the second level's challenges is 64 bits at most**, at every message, number
of folds, rate and slack that key generation takes. -/
theorem works_second_le : ∀ secondLog ∈ List.range' 6 9, ∀ lanes ∈ [3, 4],
    ∀ rate ∈ List.range' 5 4, ∀ slack ∈ slackRange,
      (worksOf secondLog lanes rate slack).1 ≤ 64
        ∧ (worksOf secondLog lanes rate slack).2 ≤ 64 := by
  decide +kernel

/-- **What key generation's checks give of a policy's numbers**: the logarithms of its message
and of its two rates, the folds of its two levels, its slacks and the work of a query are in the
ranges above. -/
theorem ranges_of_new? {logWords firstRate secondRate queryWork secondFoldLog dataWords : ℕ}
    {slackLogs : Option Slacks} {p : Policy}
    (h : Policy.new? logWords firstRate secondRate queryWork secondFoldLog dataWords slackLogs
      = some p) :
    p.packedLog ∈ List.range' 10 9 ∧ p.first.lanesLog = 4
      ∧ p.first.inverseRateLog ∈ List.range' 4 4 ∧ p.second.lanesLog ∈ [3, 4]
      ∧ p.second.inverseRateLog ∈ List.range' 5 4 ∧ p.queryWork ≤ 24
      ∧ p.slackLogs.map (·.first) ∈ slackRange ∧ p.slackLogs.map (·.second) ∈ slackRange := by
  unfold Policy.new? at h
  dsimp only at h
  split at h
  · next hcheck =>
    rw [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpacked, hpacked'⟩, hfirst, hfirst'⟩, hsecond, hsecond'⟩, hfold, hfold'⟩,
      hquery⟩, hslack⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcheck
    have hslacks : slackLogs.map (·.first) ∈ slackRange
        ∧ slackLogs.map (·.second) ∈ slackRange := by
      cases slackLogs with
      | none => exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      | some logs =>
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
          at hslack
        exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨logs.first,
            List.mem_range'_1.mpr (by omega), rfl⟩),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨logs.second,
            List.mem_range'_1.mpr (by omega), rfl⟩)⟩
    refine ⟨?_, rfl, ?_, ?_, ?_, hquery, hslacks.1, hslacks.2⟩
    · show max logWords (arity (dataWords + 2048)) ∈ List.range' 10 9
      exact List.mem_range'_1.mpr (by omega)
    · show firstRate ∈ List.range' 4 4
      exact List.mem_range'_1.mpr (by omega)
    · show secondFoldLog ∈ [3, 4]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · show secondRate ∈ List.range' 5 4
      exact List.mem_range'_1.mpr (by omega)
  · exact absurd h (by simp)

/-- The policy of a key is one that key generation builds. -/
theorem new?_of_policy? {key : Key} {p : Policy} (h : key.policy? = some p) :
    ∃ logWords firstRate secondRate queryWork secondFoldLog dataWords slackLogs,
      Policy.new? logWords firstRate secondRate queryWork secondFoldLog dataWords slackLogs
        = some p := by
  obtain ⟨logWords, dataWords, hframe⟩ := Beep.Join.ofFrame?_of_policy? h
  unfold Policy.ofFrame? at hframe
  dsimp only at hframe
  rw [Option.filter_eq_some_iff] at hframe
  exact ⟨_, _, _, _, _, _, _, hframe.1⟩

/-- **Every round's proof of work has 64 bits at most**, for a key's policy. -/
theorem work_le_of_policy? {key : Key} {p : Policy} (h : key.policy? = some p)
    (round : Round) : round.work p ≤ 64 := by
  obtain ⟨_, _, _, _, _, _, _, hnew⟩ := new?_of_policy? h
  obtain ⟨hpacked, hlanes, hrate, hlanes', hrate', hquery, hslack, hslack'⟩ :=
    ranges_of_new? hnew
  have hfirst := works_first_le p.packedLog hpacked p.first.inverseRateLog hrate _ hslack
  have hsecondLog : p.secondLog ∈ List.range' 6 9 := by
    have hbounds := List.mem_range'_1.mp hpacked
    unfold Policy.secondLog
    rw [hlanes]
    exact List.mem_range'_1.mpr (by omega)
  have hsecond := works_second_le p.secondLog hsecondLog p.second.lanesLog hlanes'
    p.second.inverseRateLog hrate' _ hslack'
  rw [← hlanes] at hfirst
  cases round with
  | binding => exact Nat.zero_le _
  | pin => exact Nat.zero_le _
  | batch => exact hfirst.2
  | join => exact hsecond.2
  | queries tier => exact hquery.trans (by norm_num)
  | fold tier index part =>
    cases part with
    | points => exact Nat.zero_le _
    | challenge =>
      cases tier with
      | first => exact hfirst.1
      | second => exact hsecond.1
    | batch =>
      cases tier with
      | first => exact hfirst.2
      | second => exact hsecond.2

/-- **There is a point that binds the second level**, for a key's policy. -/
theorem pin_pos_of_policy? {key : Key} {p : Policy} (h : key.policy? = some p) :
    0 < Round.length p .pin := by
  obtain ⟨_, _, _, _, _, _, _, hnew⟩ := new?_of_policy? h
  obtain ⟨hpacked, hlanes, -⟩ := ranges_of_new? hnew
  have hbounds := List.mem_range'_1.mp hpacked
  have hsecondLog : p.secondLog ≤ 14 := by
    unfold Policy.secondLog
    omega
  change 0 < divCeil (128 + 2 * arity p.secondSecurity.list) (128 - p.secondLog)
  unfold divCeil
  exact Nat.div_pos (by omega) (by omega)

/-- **The number of positions of each level divides `2 ^ 128`**, for a key's policy: it is a
power of two, of 26 bits at most. -/
theorem positions_dvd_of_policy? {key : Key} {p : Policy} (h : key.policy? = some p)
    (tier : Tier) : tier.positions p ∣ 2 ^ 128 := by
  obtain ⟨_, _, _, _, _, _, _, hnew⟩ := new?_of_policy? h
  obtain ⟨hpacked, -, hrate, -, hrate', -⟩ := ranges_of_new? hnew
  have hbounds := List.mem_range'_1.mp hpacked
  have hfirst := List.mem_range'_1.mp hrate
  have hsecond := List.mem_range'_1.mp hrate'
  cases tier with
  | first =>
    change 2 ^ (p.packedLog - p.first.lanesLog + p.first.inverseRateLog) ∣ 2 ^ 128
    exact pow_dvd_pow 2 (by omega)
  | second =>
    change 2 ^ (p.packedLog - p.first.lanesLog - p.second.lanesLog + p.second.inverseRateLog)
      ∣ 2 ^ 128
    exact pow_dvd_pow 2 (by omega)

end PQZcash.Hinoki.Composition.Opening
