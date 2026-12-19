---
name: fv-preflight
description: Explicitly invoked only. Pre-PR audit of a formal-verification branch against the violations reviewers flag most — census inclusion and reachability, unnecessary trust-base growth (trusted definitions, `native_decide`, axioms), `noncomputable` on reductions, break-event fabricability, vacuous `Assumptions` / `Spec` in Clean circuits, overclaiming prose, and merge-artifact churn. Use before opening or updating a PR, when self-reviewing a branch, after a rebase or merge, when adding endpoints / `native_decide` / `noncomputable` / break structures / Clean `Assumptions` clauses, or when asked to "preflight", "pre-PR check", or "audit the branch". Do NOT auto-trigger on general FV or Lean questions; only invoke when the user explicitly types `/fv-preflight` or asks by name.
---

# FV preflight (compiled from review feedback)

Every rule here is a violation reviewers have flagged more than once. The skill is an audit
procedure, not a style essay: run the checks against `git diff main...HEAD`, answer each
question, and fix or justify before handing over. Prose register and docstring structure are
owned by the `proof-comment-style` skill — this skill owns what the prose *claims* and what the
Lean *trusts*.

## 1. Census — every new trust-bearing declaration gets a direct pin that actually runs

A pin that exists but never elaborates is the worst outcome: CI stays green over a `sorry`.
Check all six failure modes.

1. **Direct pin exists.** Every new endpoint (a capstone, a soundness or knowledge-soundness
   theorem, an error, security, or probability bound, and any theorem that the book or a
   docstring cites as a result) has its own `assert_axioms` / `assert_computable` entry in
   `PQZcash/TrustBoundary.lean` or another census file (a `TrustBoundary.lean` under `PQZcash/`,
   which `PQZcash/CensusCheck.lean` must import). Transitive coverage through a dependent's pin
   is not coverage — it vanishes when the dependent is refactored.
2. **The pinned module is reachable from some default target.** A census entry in a module
   nothing builds never runs. For each new `.lean` file, confirm it is reachable from one of
   the lakefile's `defaultTargets` — either in an import cone or matched directly by a lakefile
   glob (`PQZcash.Meta.Tests.+`), which covers a module no import reaches. Run
   `scripts/check_build_coverage.sh`, which asserts exactly this for every module in the
   package. A file with no consumer and no target membership is checked by nothing, however
   many assertions it contains.
3. **Fully qualified names.** `open A` does not bring `A.B.foo` into scope as bare `foo`, so an
   entry written `foo` can resolve to a same-named declaration in an opened namespace and pin
   the wrong theorem. The census commands reject an entry or a `+native(...)` owner that is not
   written fully qualified, so the build settles this one: write the full path.
4. **Endpoint names fit the census regex.** `scripts/check_endpoint_census.sh` only sees the
   semantic markers (`_prob_le`, `_error_bound`, `_finite_security`, `_capstone`, and the other
   two probability spellings `_measure_le` and `_probability_bound`), matched in any position —
   a qualified name such as `_prob_le_of_<premise>` or `_prob_le_at_<instance>` is demanded,
   not exempt. A new endpoint is renamed to fit the pattern — the regex is not widened ad hoc.
   Refine the regex only when genuinely needed.
5. **Rebases drop entries silently.** After any rebase or merge, read
   `git diff main...HEAD -- '*TrustBoundary.lean'` and account for every *deleted* line by name.
   A consolidation that loses another PR's pins passes CI and loses the guarantee.
6. **The flags are automatic; the tier claim is not.** Don't audit flag minimality by hand — a
   missing `+choice` / `+native` fails, and so does a redundant one, so the build settles the
   flag set either way. A narrowing elsewhere in the PR that makes a flag unnecessary surfaces
   as a census error rather than as silent over-permission. What does need judgment: never
   `assert_no_sorry` — both census commands imply it and we always want an axiom assertion.
   `#guard_msgs`-pinned `#print axioms` is weaker than `assert_axioms +native(...)`, not
   stricter; don't describe or use it as the stronger check except where the exact axiom set
   is the claim.

Run `scripts/check_endpoint_census.sh` and `scripts/check_csimp_census.sh` before handing over.

## 2. Trust surface — every extension of the trusted base is argued for

The governing rule is general, not a per-feature quota: **we shouldn't be unnecessarily
increasing the trust base.** CompElliptic's
[Trust discipline](https://github.com/daira/CompElliptic#trust-discipline) is the standard this
development follows, and
[lean-native-trust-research.md](https://github.com/daira/CompElliptic/blob/main/design/lean-native-trust-research.md)
records what `native_decide` and `@[csimp]` actually depend on.

Both extend the trusted base and neither is free. `@[csimp]` extends it further — its
equivalence proof rules out only a limited class of mistakes, not the expansion itself — so
`@[csimp]` is not used at all. But `native_decide` is held to the same direction of travel, not
a lower bar: ideally it does not appear either. Audit every use stringently against the ladder
below instead of waving it through, and treat the last rung as where a survivor may live, not as
a standing licence.

For each `native_decide` the diff adds, in order:

1. Does `decide` or `norm_num` close it? Then use that. (A reviewer caught `(-1 : F p) ≠ 1`
   proved by `native_decide`.)
2. Does a compositional proof from existing lemmas exist? Then prove it. Prefer certifying one
   general fact (an element's order, a generic congruence) over native-deciding an
   instance-specific table.
3. Is the statement minimal — one fact, no fused conjunctions, no re-running a computation for a
   second claim that is cheap or already checked elsewhere?
4. Is it a concrete, closed fact about a fixed parameter (a field or curve constant, a hash test
   vector) with no other source, stated in a form an independent tool could re-check? That is the
   only category where a new native axiom is legitimate. Correctness properties of objects the
   repo derives itself are proved by construction or generically, not natively.

A survivor has to earn the trust it adds. It needs its census pin with the `+native(decl)`
origin, plus a justification in the PR that says which rungs above were tried and why each
failed — "it was easier" and "it is only a constant" are not that.

The same tier logic bans bespoke axioms outright: when the fact is proven upstream, remove the
axiom rather than pin it, and anything else is a theorem or a named hypothesis.

There should be no uses of `@[extern]`, `@[implemented_by]`, `@[csimp]`, `unsafe`, `partial`, or
`opaque` (outside the deliberately forged declarations under `PQZcash/Meta/Tests/`, which check
that the census commands detect them), so any other appearance is a review item by itself.
`@[csimp]` pulls in a
[large trust surface](https://github.com/daira/CompElliptic/blob/main/design/lean-native-trust-research.md#appendix-a-extern-vs-implemented_by-vs-csimp),
which is not worth the potential performance improvement. The equivalence proof it requires
prevents only a limited class of mistakes; it does not address this expansion of the trusted
base.

Trusted, and manually inspected: the definitions that statements are made in — a break-event
structure, a statement's specification, and, for a circuit formalized in Clean, the `Inputs` /
`Outputs` struct definitions, `Spec`, `Assumptions`, and their prover-side variants. Untrusted:
proofs. A diff that touches a trusted definition is a trust change even when every proof still
closes — name it in the PR and justify it.

## 3. `noncomputable` — props for specs, defs for reductions

The discipline applies to *reduction producers*: anything that computes break data or feeds a
`def`. Proof-side machinery (measure-valued, polynomial-valued, choice-selectors that appear
only inside theorems) may be `noncomputable` freely.

For each `noncomputable` the diff adds, and for each new reduction:

- A reduction producer is a plain `def` pinned `assert_computable`. `Classical.choice` entering
  only through erased `Prop` certificate fields is the `+choice` flag, not a reason to mark the
  def noncomputable.
- A `noncomputable` marker is acceptable only when inert — the declaration appears inside
  theorems and never feeds a def. If in doubt, drop the marker and let the compiler object.
- Don't forget computed witnesses to `∃` or `Nonempty`: a reduction that computes an opening
  and then existentially closes it cannot be consumed as data by the next reduction, and
  retrofitting extraction-friendly statements is expensive. If a downstream layer consumes the
  witness, return the data. `Nonempty` is basically equivalent to `∃` in introducing
  non-extractability.
- Each surviving exception is documented in the book, and un-marking one later obliges the
  census-tier upgrade and the book-paragraph deletion in the same PR.

Enforcement is the build, not a grep: the census is the guarantee.

## 4. Break events — can you fabricate an inhabitant standalone?

`book/src/formal-verification/verification-plan.md` adopts
[breaks as computed data](https://zcash.github.io/ironwood/formal-verification.html#breaks-as-computed-data):
a reduction returns its break — a collision, a preimage hit — as data, rather than assuming that
none exists. A break structure that a degenerate witness inhabits certifies nothing, which makes
this the highest-value audit.

For each new break/violation structure and each new hypothesis on an endpoint:

- **Fabrication test.** Try to inhabit the structure with a degenerate witness — zero, the
  identity, an affine cancellation, `v + 2^64`. If you can, the structure certifies nothing; the
  missing bound travels *in the structure*, not at the call site.
- **Terminal vs intermediate.** A terminal break event must, where it is instantiated, name the
  assumption or model under which producing an inhabitant is infeasible (for a collision or a
  preimage hit, the ROM or QROM at a stated query bound). An intermediate certificate only has
  to be computed data, is consumed by a further reduction, and is never presented as a break by
  itself.
- **Satisfiability.** Exhibit an instantiation satisfying each new hypothesis — an unsatisfiable
  hypothesis makes the theorem vacuous, and knowingly unsatisfiable hypotheses don't merge even
  with a caveat note. `getD`-style defaults must fail safe (default ≠ the demanded value, so
  short inputs unsatisfy rather than silently satisfy).
- **Adversary completeness.** The modeled adversary receives everything the deployed adversary
  knows (all oracles, all public inputs); a silently narrower class (an oracle the model
  withholds, a public input fixed where the adversary chooses it, queries the bound does not
  count) narrows the theorem. State strictly-stronger-adversary framings as such.

### `Assumptions` and `Spec` in Clean circuits — can the theorem hold for nothing?

This subsection is Clean-specific: it audits the `Assumptions` and `Spec` of a circuit
formalized in Clean. Formalizing is an under-constraint audit, and the place a missing
constraint hides is a hypothesis that was added to make a proof close.

For each new `Assumptions` / `ProverAssumptions` clause and each new or changed `Spec`:

- **Vacuity test.** Exhibit a concrete input satisfying every hypothesis. If none exists,
  soundness certifies nothing. Then try to satisfy `Spec` with a degenerate output — zero, the
  identity, a wire the constraints never touch: if `Spec` accepts an output the Rust gadget
  would reject, the spec is too weak and an under-constrained wire can hide behind it.
- **Caller obligation vs missing constraint.** An `Assumptions` clause is a precondition the
  caller can guarantee without the gadget (`IsBool x`, an on-curve input, a no-collision
  condition), named as such in the docstring with who guarantees it. A hypothesis discovered
  *while* proving soundness is classified before it is kept: a legitimate obligation goes to
  `Assumptions` and the caller is checked to actually guarantee it; anything else is a missing
  constraint in the Rust gadget, and the fix is there. Never bury a discovered precondition.
- **Empty and short inputs.** Empty-length and `Fin 0` cases must fail safe, as above: a short
  input unsatisfies the spec rather than silently satisfying it.
- **Interface completeness.** The Lean `Inputs` / `Outputs` and hint types mirror the Rust
  interface. A silently narrower Lean interface (a fixed length where Rust is polymorphic, a
  hint exposing a sub-gadget's internals, an input the Rust gadget takes but Lean fixes)
  narrows the theorem; state a strictly-weaker framing as such. `Inputs := { y, x }` plus a
  proof of `x < y` shadows a Rust gadget that checks the wrong direction, so field names are
  checked against the Rust struct by hand.

## 5. Claims — the prose may not outrun the proof term

For every touched docstring, module doc, book sentence, and the PR body:

- Does the proof term actually contain the asserted connection? "The deployed instantiation of
  X" claims a wiring; if the wiring is planned, write "to be discharged by X". State a discharge
  as intended rather than done; qualify with the hypotheses and modelling gaps.
- Conditional results stay conditional. A theorem under non-trivial hypotheses is presented as
  such everywhere it is cited — docstrings, the book, the PR — never as an unconditional
  property.
- Security figures distinguish design target from achieved bound — never present a target
  security level as a proven end-to-end bound.
- Don't describe or draw composition that isn't formalized: a list or diagram of the proof route
  marks which steps are done, and an edge says what the reduction *uses*.
- No dev-history narration, no stale identifiers, no references to closed issues (open-issue
  references for tracked gaps stay — removing them is blocking). Constants cite the spec section
  and the upstream Rust identifier, and a bound cites the paper it comes from.
- **Every new theorem carries a description** — no exceptions for trivial or private lemmas, and
  none for a name that looks self-explanatory. The doc comment says what the statement means and
  why the declaration exists (what it is for downstream, what it assumes, where its hypotheses
  come from); it does not transliterate the name or restate the type in words. A statement whose
  purpose cannot be written down in a sentence is usually the wrong statement. Register and
  structure are owned by the `proof-comment-style` skill; the requirement itself is audited here,
  because an undocumented lemma is where an unexamined claim survives review.
- Cite papers that claims rely on, or that provide important context. Check that it's the right
  paper and covers what is claimed. Ask the user to download it if you can't. Use this citation
  format: `(Author(s), linked title[, section/theorem][, venue year])`. For example:
  ```
  (Bowe–Grigg–Hopwood, <a href="https://eprint.iacr.org/2019/1021">Recursive Proof Composition without a Trusted Setup</a>, Appendix C)
  ```
  Link to full text if at all possible. Include the venue and year only if it is not an eprint
  and the version referenced is the one we want readers to look at; don't link to one version
  and then give the venue and year for another substantially different conference or journal
  version. Publication precedent doesn't matter for our purposes, pointing readers to a full,
  preferably open-access copy with all corrections does.

## 6. Diff hygiene — the diff contains only its own changes

- Read `git diff main...HEAD` hunk by hunk. Unrelated comment rewording, blank-line churn, and
  spelling regressions get reverted — prefer main on any comment the PR isn't about. An
  incidental formatting change needs a stated reason.
- After a rebase, check for resurrections (a declaration deleted on main reappearing) and merge
  zombies (a file restored into no build target, never elaborated). Self-review `PQZcash.lean`,
  generated files, and the trusted definitions in particular.
- New public declarations with zero consumers are wired, deleted, or explicitly kept as a named
  result with a comment saying so.

## 7. Interface and proof hygiene (quick checklist)

- Abstract in the middle, concrete at both ends. Interfaces and lemmas are generic over the
  field and parameters (`q`, not `2 ^ 64 - 59`), so they say something beyond the deployed
  instance. Final capstone statements, which are not generic, state the deployed literals
  instead: `2 ^ 64 - 59` is the actual number that is trusted, where a parameter `q` could a
  priori be anything, and a reviewer should not have to chase another definition to check a
  capstone. Tie the two ends together with one explicit censused bridge equation
  (`q = 2 ^ 64 - 59`), so the literal cannot drift from the model and the correspondence has a
  single place to check. No raised `maxHeartbeats` — seal the concrete def (`@[irreducible]`)
  instead.
- Never suppress a linter file-wide (`set_option linter.* false` at top level, such as
  `linter.unusedSectionVars`); `omit` the unused instances instead. The reason is
  census-relevant rather than cosmetic: an unused instance argument is still a subterm that
  axiom collection traverses, so a concrete consumer passing an axiom-carrying instance
  propagates that axiom into its census footprint. `omit` removes the argument outright.
- `@[simp]` only where the RHS is a genuine normal form wanted everywhere; otherwise consumers
  invoke the lemma explicitly.
- No unearned wrappers or generality; check Mathlib before deriving anything that smells
  standard. A superseded route is removed in the same PR that supersedes it, or kept only with a
  stated reason and a tracking issue for its removal — naming one "legacy" is how redundant
  routes outlive their pruning deadline. Durable comments must not describe the new route by
  comparison against the superseded one ("unlike the legacy X …"): that inverts the
  present-state rule in §5, and goes stale exactly when the pruning happens.
- Hypotheses that are general facts get proved, not assumed; write the result type on any def or
  theorem whose body is a partial application (Lean silently appends hypotheses otherwise).
- Named structure fields over tuples and numeric accessors; no field defaults (an inherited
  default has produced a real modeling bug).
- No Mathlib glob imports — import surgically. Neither `import Mathlib` nor
  `import Mathlib.Tactic` may appear (both CI-gated by `scripts/check_no_umbrella_imports.sh`);
  name the specific modules a file actually uses. The cost is build-wide rather than local: the
  full umbrella peaks around 6.5 GB RSS per Lean process, and even `Mathlib.Tactic` costs roughly
  +1.6 s of import-load and +1.3 GB RSS per process over the narrow modules. Nothing fails when
  one creeps back in — builds just quietly get slow again, which is why it is gated rather than
  left to review.
- When narrowing an import, expect breakage beyond name resolution. The umbrella supplies
  definitions *and* simp/`norm_num`/`deriving` extensions transitively, so narrowing can break a
  file the change never touched: a lost extension turns a passing proof into a `sorryAx` that
  surfaces as a failure several modules away. Re-run the default-target build after any import
  trim and read failures for a dropped extension, not just a dropped name.
- Respect any layering conventions. No dead imports; generic lemmas live beside their
  definitions, not where first used.
- No unused parameters.

## 8. Generated files, dependencies, and process

- Generated files are never hand-edited, including comments. `book/src/proof-systems/regenerating.md`
  must be kept up-to-date and document how any generated files were produced. If they are checked in,
  add CI checks that will fail if they cannot be reproduced exactly.
- Dependencies are pinned by `lake-manifest.json`. Any dependency bump is its own commit naming the
  upstream change that motivates it, and `require` never points at a personal fork. The
  manifest diff is the reviewed artifact.
- The PR description is part of the reviewed artifact: refresh it after force-pushes, and
  "Closes #N" only with per-task accounting. Follow-up work gets a tracking issue, not only a
  docstring. Confirm CI ran on the exact head that merges — the Lean workflow runs on pull
  requests and on `main`, not on branch pushes, so a pushed branch without a PR has been checked
  by nothing.

## Final sweep

Before handing over: `scripts/check_endpoint_census.sh`, `scripts/check_csimp_census.sh`,
`scripts/check_no_umbrella_imports.sh`, `scripts/check_build_coverage.sh`, and
`lake build --wfail` — the default-target build, the one CI runs, not `lake build PQZcash`,
which touches neither the `MetaCheck` nor the `CensusCheck` cone and so elaborates less than the
coverage property in §1 item 2 demands — plus `scripts/build-book.sh` when a book page changed.
Then one pass over the full diff with the census, trust-surface, `noncomputable`, break-event,
and claims questions above, reporting per file what was fixed, what is compliant, and what needs
author judgment.
