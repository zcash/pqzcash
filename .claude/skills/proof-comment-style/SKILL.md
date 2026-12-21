---
name: proof-comment-style
description: Writing, tightening, and auditing Lean doc comments in the PQZcash formalization. Use when writing, editing, or reviewing doc comments in PQZcash/**, when asked to "tighten"/"clean up" proof comments, when asked to audit/check/verify docstring consistency or adherence, or when a docs-only pass must review as a pure prose diff.
---

# Proof comment style

The docstrings are the durable record of the proof structure: the argument must stay
reproducible from the comments alone. Tightening is **restructuring, not weakening** — never
drop an honest caveat or soften a claim's scope; move it to where it belongs and say it once.

Plain narrative docstrings work at small scale but do not survive a long composition: a
several-thousand-line soundness file written that way degrades into walls of text. The
structural conventions below — ledgers, route maps, one home per story — are what let short,
plain docstrings scale.

## The convention

1. **Lead with the plain claim, self-contained.** The first sentence says *what* the lemma
   establishes, in words, before the how, the caveats, or the history — and restates the fact in
   symbols or plain words ("the round polynomial's values at `0` and `1` sum to the previous
   claim") so the docstring reads without chasing references. Assumed definitions say so up
   front: `Assumption: if the proof is accepted, there exist …`.
2. **Define jargon on first use** (per module), or point at the book page that defines it.
   Coined terms that always need this: *capstone, break data, knowledge contract,
   round-by-round error, compiler bridge, binary binding*.
3. **One caveat, not a paragraph.** A nuance needing three sentences becomes its own note — a
   `/-! ## … -/` section comment or a `--` note above the declaration — and the docstring points
   at it in one clause.
4. **Concrete over abstract** where a name or number will do (`g(0) + g(1) = c`, `≤ d / |F|`,
   `verify = true` — not "the sumcheck relation", "a small probability", "the check").
5. **Bold role labels on milestones, and only there.** Load-bearing theorems open with a bolded
   role — e.g. `**Sumcheck soundness.**`, `**Merkle binding, collision derived.**` — so a file
   skims by its milestones. Definitions and supporting lemmas stay plain. Don't bold
   mechanically: a label on everything is a label on nothing.
6. **Italicised *either*/*or*** when a docstring states a reduction dichotomy — "*either* the
   extractor returns a witness that satisfies the statement *or* it exhibits an explicit
   collision or preimage hit" — the contrapositive reading of a reduction that returns breaks as
   computed data.
7. **Statement-shape rationale, once.** When a statement's *form* would surprise a reader — a
   reduction where an assumption was expected, a free `Prop` where a concrete relation was
   expected — write the why as a named module-docstring section and point at it. For the
   reduction form itself, Ironwood's
   [breaks as computed data](https://zcash.github.io/ironwood/formal-verification.html#breaks-as-computed-data)
   gives the rationale, and a module can point there rather than retell it. Cite external results
   for nontrivial side-claims in the citation format of `fv-preflight` §5.
8. **`§` is for named or public sections only** — an in-file section by its title
   (`` `§ Merkle binding` below ``), or a public specification's numbered section. Never bare
   private plan numbers (§1/§2, "Step 4"): spell out what they name.
9. **Record proof-engineering rationale where it's used, the day it's written.** Non-obvious
   proof-term and modeling moves get a sentence at the declaration — this is exactly the
   knowledge that evaporates between sessions. Typical examples: why a grouping keys on slot
   identity rather than value (two equal-valued slots must not merge), why an induction is set
   up the way it is (indices are `Fin (n + 1)` with `Fin.induction` so the `succ` case's
   hypothesis is exactly the predecessor row), why a statement quantifies over ℤ rather than ℕ
   (the Mathlib lemma it feeds is stated over ℤ). The test: if a future session would have to
   re-derive the trick before it could safely modify the proof, it is not written down enough.
   Proof sketches have exactly one home: as `--` step comments in the body (preferred — they sit
   next to the tactics they explain), or in the docstring only when the body has none. If the
   body already steps through the proof, the docstring says "stepped through in the body" in one
   clause and does not retell it.
10. **Short by default.** The norm is one to three plain sentences: the fact, at most one short
    formula, at most one sentence of role — "No-overflow: an integer reducing to `0` mod `r`
    whose magnitude is `< r` is `0`. This turns balance mod `r` into integer balance." No
    clause-stacking, no symbol runs, no parenthetical doing a sentence's job. But keep the
    load-bearing Lean anchors: the predicates and lemmas the statement is about stay named — the
    budget is on symbol *density*, not presence. Supporting lemmas: 1–4 lines. Milestones:
    ≤ ~7 lines, overflow going to the module docstring or a section note. Specialisation
    wrappers do not retell the abstract theorem's story — "`foo` specialised to the Pallas base
    field; same hypotheses" is enough. Drop role commentary the module docstring already
    carries, and drop a "Named assumptions:" ledger when the text already names every hypothesis
    binder once — ledgers are for hypothesis-heavy capstones, not three-hypothesis theorems.
11. **Introduce before use, in reading order.** No symbol or coined term appears in a formula
    before a plain-words sentence has said what it is. Module docstrings run: the claim → the
    objects/setting → what the verifier's check gives → what this file proves → what it relies
    on / what is missing. Red flags that prose is *structured but not intuitive* — being
    well-organised does not exempt it:
    - coined terms chained into a compound ("the grand-product → multiset-of-pairs kernel");
    - one parenthetical carrying a file, a lemma, and a formula at once;
    - an apposition equating three noun phrases ("binding — root agreement on the opened rows —
      is exactly injectivity of the leaf hash").
    Unpack these: one idea per sentence, and every formula only after its symbols are named.
12. **Motivate, don't paraphrase.** For transcription definitions the code *is* the formula: the
    docstring gives the role, the intuition (what the step does, what it feeds or telescopes
    into, who consumes it), and the Rust anchor it mirrors. Keep at most one or two anchoring
    formulas — the ones that make the intuition concrete — and leave the rest to the code: never
    a clause-by-clause prose rendering of the folds below ("`left` folds …, starting from …,
    multiplied by … each column"). Obligations read as plain words ("each round polynomial has
    degree at most `d`, and its values at `0` and `1` sum to the previous round's claim");
    mechanisms in plain terms ("each round fixes one variable to the verifier's challenge and
    hands the next round a claim about one fewer variable"). A closed-form theorem's docstring
    names the terms by role and lets the displayed statement carry the exact list.
13. **Complexity compounds with length.** The longer a doc comment, the simpler each sentence
    must be — verbosity, jargon, and equations are each tolerable alone but overwhelm together.
    Per docstring or module-docstring section: at most one displayed identity, jargon countable
    on one hand, and prefer a plain-words description over symbols ("every opened leaf hashes up
    to the committed root" — not the displayed path equation; the statements below carry the
    symbols). A module docstring longer than ~10 lines needs `##` sections, each obeying the same
    budget; if a section still wants more, the detail belongs on a declaration or in the book.

## Learnings from applying it

- **One home per recurring story.** Explanations that recur across theorems (why the reduction
  form is not vacuous, what the Fiat–Shamir step bundles, how the bad events are priced) get
  exactly one canonical home — module docstring or the owning declaration — and every other
  docstring references it in one sentence ("reduction form (see the module docstring)").
  Duplicated recaps drift; pointers don't.
- **No private shorthand, no issue numbers.** Spell out repo-internal section numbers ("§1" →
  the section's name and its Lean anchors). Doc comments don't cite issue or PR numbers: state
  the fact ("binding the decoded columns to the witness is still open") and let the tracker own
  the numbering — issue refs rot and mean nothing to a reader outside the repo's process. A
  reference that tracks a genuinely open gap is flagged for the author rather than deleted
  (`fv-preflight` §5).
- **Module docstrings are maps, not walls.** Convert narrative paragraphs into: the families/
  endpoints as bullets, the proof route as a numbered chain (each step marked *proven* /
  *residual* / *proven up to X* with its Lean anchor), then an assumptions section.
- **Keep the honesty formula**: claim → mechanism (with anchors) → one caveat → hypotheses named.
  On hypothesis-heavy capstones, close with a "Named assumptions: …" ledger mapping prose to the
  hypothesis binders; on smaller theorems, naming each binder once in the text is enough (short
  by default).
- **The last-notch polish — every pass ends with it.** After the rules are satisfied and before
  the verification gates, one dedicated sweep re-reads every touched docstring with a single
  goal: simpler prose — shorter sentences, fewer clauses, plainer words. Applying it inline
  while restructuring does not count; the sweep is its own final step. It removes what the rules
  don't name: scaffolding openers ("This is the structural fact that…", "Note that…"), tails
  that restate the lead, double statements of one fact ("injective — vectors with equal
  commitments are equal, i.e. linearly independent" → pick one), formula parentheticals that
  restate the displayed Lean statement, and arrow glyphs between prose nouns ("the
  grand-product ⟹ multiset step" → words). Provenance survives as a trailing clause, not its
  own sentence; fully-qualified `PQZcash.…` paths shorten to the unambiguous tail in declaration
  docstrings (module docstrings may keep full paths as cross-module links).
- **Don't churn clean docstrings.** If it already leads with the claim and is concise, leave it.
  The diff should only touch what the convention improves.
- **Reference Lean code, not Lean mechanism.** Name the definitions and lemmas a claim is about,
  but not the tactic or kernel machinery that discharges it (`native_decide`, `decide`, `simp`,
  `Classical.choice`): the reader wants the established fact and its scope, not how Lean checked
  it — surface a mechanism only when it *is* the claim's content. Verbose mechanism-laden caveats
  then collapse to one reader-facing clause: "equal to the Rust implementation's output on the
  pinned test vector", not "a `native_decide` match on one selected vector, an empirical anchor
  rather than a universal equivalence".
- Match the repository's prose style: 100-column wrap (the width `scripts/wrap-prose.py` holds
  the book to), en dashes in names (`Fiat–Shamir`, `Schwartz–Zippel`), backticked Lean anchors.

## Docs-only discipline and the adherence audit

Every pass is comments/prose only — zero proof-term changes. The last-notch polish sweep (above)
is the pass's final editing step; only then verify before handing over:

1. **Prose-only diff** — strip comments (`--` lines and nested `/- … -/` blocks) from `HEAD` and
   working versions; the code must be byte-identical. An unbalanced docstring terminator swallows
   code and fails the check, so this also catches splice errors.

   ```sh
   strip() { python3 -c '
   import sys
   s = sys.stdin.read(); out = []; i = 0; d = 0
   while i < len(s):
       if d == 0 and s.startswith("--", i): j = s.find("\n", i); i = len(s) if j < 0 else j
       elif s.startswith("/-", i): d += 1; i += 2
       elif d > 0 and s.startswith("-/", i): d -= 1; i += 2
       elif d > 0: i += 1
       else: out.append(s[i]); i += 1
   print("\n".join(l.rstrip() for l in "".join(out).split("\n") if l.strip()))'; }
   git diff --name-only -- '*.lean' | while IFS= read -r f; do
     diff <(git show "HEAD:$f" | strip) <(strip < "$f") > /dev/null || echo "FAIL: $f"
   done
   ```
2. `lake build --wfail` — docstrings are syntax; the default-target build is the parse gate, and
   it parses only modules reachable from `PQZcash.lean`.

To audit the whole tree for adherence (after a pass, before a docs PR, when new proof files
land), sweep every `.lean` file under `PQZcash/`, skipping generated files (those
`book/src/proof-systems/regenerating.md` documents):

- **No blanket passes.** The verdict for an unmodified file is a per-docstring justification
  ("all ≤ 4 lines, formula-led, anchors present"), never "looks fine". Well-organised prose is
  not exempt from the rule to introduce before use.
- **Verdicts expire when rules change.** A docstring that passed under an earlier rule set has
  not passed now: every rule added or recalibrated re-opens all previous "compliant" and "keep"
  verdicts, and the next sweep re-judges them against the current rules — an early keep is the
  easiest place for a violation to hide through later sweeps.
- **Close the loop on planned fixes.** A drafted fix is not an applied fix: after each batch,
  re-grep the targets and confirm every planned edit actually landed. Batches get interrupted
  and edits fail on stale text; an unapplied fix silently inherits its old verdict.
- **No author exemption.** Every file and every contributor's prose gets the same per-docstring
  judgment — "written by the style's author" is not a verdict, and deference is a named bias, not
  a reason to skip.
- **Module narrative vs declaration docstrings.** Check each module docstring against the
  declarations below it: the module narrates the shape; the declarations own the detail. A
  module sentence that retells a declaration's docstring — its caveat, its citation, its
  mechanism — becomes a pointer.
- **Mechanical red-flag greps** over `PQZcash/` — fix every hit or record why it stands:
  - private numbering: `grep -rn '§[0-9]\|Step [0-9]'` (allowed: `§` + a section title, and a
    public specification's numbered sections);
  - stale process-prose: `grep -rn 'will follow\|next phase\|the next step\|is the remaining\|filled in incrementally'`
    — for each hit, check whether the "pending" thing now exists in the tree;
  - dash style: `grep -rn -- '—[a-zA-Z\`]\|[a-zA-Z\`]—'` (unspaced em-dashes) and
    `grep -rn 'Fiat-Shamir'` (hyphen; house style is the en dash, `Fiat–Shamir`);
  - coined-term chains in prose: `grep -rn ' → .*kernel\| → .*bridge'`.
- **Per-docstring checklist**, reading each file top to bottom: the rules above, with staleness
  checked against the current tree rather than the docstring's own claims.
- **Fix or flag.** Violations with an obvious fix are fixed; anything needing author judgment is
  flagged, not guessed.
- **Report** per file: `fixed (what)` / `compliant (why, per docstring group)` /
  `flagged (needs author input)`.
