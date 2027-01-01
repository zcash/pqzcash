#!/usr/bin/env python3
"""Compare the Lean layouts of a Hinoki key with halo2's own functions.

    python3 scripts/check-layouts-against-halo2.py [--halo2 DIR]

PQZcash/Hinoki/Layout.lean and PQZcash/Hinoki/Beep/Policy.lean follow halo2's key generation
by reading it: the layouts of the reductions, and the parameters of the BEEP opening. The
specification has no formula to check them against. This script checks them against halo2
itself, on a grid of parameters.

It takes halo2's functions unchanged. Each is cut by name from the source at the commit that
scripts/regenerate-fingerprint-fixtures.sh pins, with its visibility widened and nothing else
edited, and is compiled in a small crate with the types and the constants that it uses. A driver
in that crate reads the cases that `lake env lean --run PQZcash/Hinoki/Fixtures/LayoutCases.lean`
prints, recomputes each with halo2's functions, and compares. The lengths of the opening that a
policy takes are compared at their ends: the driver asks halo2's `accepts_proof_len` about the
least and the greatest length that Lean gives, and about the lengths next to them.

Without --halo2 the pinned commit is fetched from the canonical repository. With it, DIR is a
checkout of halo2, which has to be at the pinned commit. The script needs `git` and `cargo`, and
the modules that PQZcash/Hinoki/Fixtures/LayoutCases.lean imports have to be built.

It exits 1 on a case that differs, on a function that it cannot cut, or if a grid has no case
with a layout or with a policy, so that an empty comparison does not pass.
"""

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
REGENERATE = ROOT / "scripts" / "regenerate-fingerprint-fixtures.sh"
CASES = "PQZcash/Hinoki/Fixtures/LayoutCases.lean"
HINOKI = "halo2_proofs/src/plonk/hinoki/"


def pin(name):
    """A pin of the regeneration script, which is the one place that names them."""
    match = re.search(rf"^{name}=(\S+)", REGENERATE.read_text(), re.M)
    if not match:
        sys.exit(f"{REGENERATE} does not pin {name}")
    return match.group(1)


def cut(text, head, after=0):
    """The function whose signature starts with `head`, with the comments above it."""
    start = text.index(head, after)
    close = text.index("{", start)
    depth = 0
    while True:
        if text[close] == "{":
            depth += 1
        elif text[close] == "}":
            depth -= 1
            if depth == 0:
                break
        close += 1
    start = text.rfind("\n", 0, start) + 1
    while True:
        above = text.rfind("\n", 0, start - 1) + 1
        if text[above : start - 1].strip().startswith(("//", "#[")):
            start = above
        else:
            break
    return text[start : close + 1]


def widen(text):
    """Make every item of a cut public. Nothing else of it is changed."""
    text = re.sub(r"pub\((?:super|in [a-z_:]+)\) ", "pub ", text)
    return re.sub(r"^(\s*)fn ", r"\1pub fn ", text, flags=re.M)


def constant(text, name):
    """The definition of a constant, made public."""
    match = re.search(rf"^(?:pub(?:\([a-z_: ]+\))? )?(const {name}\b[^;]*;)", text, re.M)
    return "pub " + match.group(1)


def functions(text, names, after=0):
    return "\n\n".join(widen(cut(text, f"fn {name}(", after)) for name in names)


def crate(halo2):
    """The source of the crate: halo2's functions, and the driver."""
    read = lambda path: (halo2 / HINOKI / path).read_text()
    pcs = read("pcs/mod.rs")
    bitz = read("pcs/bitz/mod.rs")
    primes = read("pcs/bitz/prime_fingerprints.rs")
    masks = read("pcs/gkr/transcript_masks.rs")
    ring = read("pcs/ring_switch/mod.rs")
    trace = read("pcs/ring_switch/trace_packing.rs")
    commitment = read("pcs/commitment.rs")
    beep = read("pcs/beep/mod.rs")
    compact = read("pcs/beep/compact_mask.rs")
    pallas = read("proof/reductions/masked_pallas.rs")
    sumcheck = read("proof/reductions/sumcheck.rs")
    policy = beep.index("impl Policy {")
    security = beep.index("impl Security {")
    beep_constants = "\n".join(
        constant(beep, name)
        for name in [
            "FIELD_BITS", "TARGET", "JOHNSON_SLACK_LOG", "MIN_SLACK_LOG", "MAX_SLACK_LOG",
            "FIRST_FOLD_LOG", "COMPACT_MASK_FLAGS", "BINDING_SAMPLES",
        ]
    )
    bitz_constants = "\n".join(
        constant(bitz, name)
        for name in [
            "LIMB_BITS", "LIMBS", "COLUMNS", "WORD_BITS", "COORDINATES", "CONGRUENCES",
            "QUOTIENT_BITS", "QUOTIENT_LIMIT", "QUOTIENT_BYTES",
        ]
    )
    return f"""// Functions of halo2's {HINOKI} at the pinned commit, each cut by name
// and unchanged but for its visibility. Around them are the types and the constants that they
// use, and at the end the driver. Written by scripts/check-layouts-against-halo2.py.
#![allow(dead_code)]
type F = u128;
type Hash = [u8; 32];

mod sumcheck {{
{widen(cut(sumcheck, "fn arity("))}
}}

mod masked_pallas {{
    use super::sumcheck::arity;
    {constant(pallas, "TRIPLE_WORDS")}
    {constant(pallas, "SACRIFICE_WORDS")}
    type Fp = [u8; 32];
    trait PrimeField {{ type Repr; }}
    impl PrimeField for Fp {{ type Repr = [u8; 32]; }}
    #[derive(Clone, Copy)]
    pub struct Layout {{ pub messages: usize, pub products: usize, pub gate_rounds: usize }}
    impl Layout {{
{functions(pallas, ["batch_products", "product_stride", "product_start", "proof_len", "words"],
           pallas.index("impl Layout {"))}
    }}
}}

mod pcs {{
    use super::F;
    {constant(pcs, "ARITHMETIC_FOLDS")}
    {constant(pcs, "FOLD_LOG")}
    {constant(pcs, "PACKING_LOG")}
    {constant(pcs, "MAX_WITNESS_LOG")}
    #[derive(Clone, Copy)]
    pub struct Shape {{ rows_log: usize, columns_log: usize }}
    impl Shape {{
{functions(pcs, ["new", "log_rows", "log_bits", "log_packed_len", "rows", "columns"],
           pcs.index("impl Shape {"))}
    }}
    pub mod gkr {{
        pub mod transcript_masks {{
            use super::super::{{Shape, F, FOLD_LOG}};
            {constant(masks, "TRIPLE_WORDS")}
            #[derive(Clone, Copy)]
            pub struct Layout {{ round_words: usize, layers: usize }}
            impl Layout {{
{functions(masks, ["new", "with_tree", "words", "proof_len", "for_circuit"],
           masks.index("impl Layout {"))}
            }}
        }}
        pub use transcript_masks::Layout as MaskLayout;
    }}
    pub mod ring_switch {{
        use super::{{F, PACKING_LOG}};
        {constant(trace, "LANES")}
        {constant(trace, "MASK_WORDS")}
{widen(cut(ring, "fn proof_len("))}
    }}
    pub mod bitz {{
        use super::{{gkr, Shape, ARITHMETIC_FOLDS, FOLD_LOG}};
        use crate::masked_pallas;
        mod prime_fingerprints {{ {constant(primes, "COUNT")} }}
        {bitz_constants}
        #[derive(Clone, Copy)]
        pub struct Layout {{
            pub shape: Shape,
            first_bit: usize,
            pallas: masked_pallas::Layout,
            active_columns: usize,
            pub column_bits: usize,
        }}
        impl Layout {{
{functions(bitz, ["new", "folds", "active_columns", "fold_bits", "integer_bytes", "column_start",
                  "round_start", "pallas_start", "quotient_start", "end_word", "gkr_layout"],
           bitz.index("impl Layout {"))}
        }}
    }}
    use gkr::transcript_masks::Layout as CircuitMasks;
    #[derive(Clone, Copy)]
    pub struct BinaryMasks {{
        witness_words: usize,
        rounds: usize,
        gkr: gkr::MaskLayout,
        circuit: Option<CircuitMasks>,
    }}
    impl BinaryMasks {{
{functions(pcs, ["new", "committed_words", "proof_lengths", "gkr_words", "affine_words"],
           pcs.index("impl BinaryMasks {"))}
    }}
}}

mod compact_mask {{
    {constant(compact, "PAD_WORDS")}
    pub struct Layout {{ pub active: usize, pub words: usize, pub final_lanes: usize }}
}}

mod commitment {{
    #[derive(Clone, Copy)]
    pub struct Code {{ pub message_log: usize, pub lanes_log: usize, pub log_inv_rate: usize }}
    impl Code {{
{functions(commitment, ["positions", "lanes"], commitment.index("impl Code {"))}
    }}
{widen(cut(commitment, "fn sibling_bounds("))}
}}
use commitment::Code;

{beep_constants}
#[derive(Clone, Copy, Debug)]
pub struct Level {{ lanes_log: usize, inverse_rate_log: usize }}
#[derive(Clone, Copy, Debug)]
pub struct Policy {{
    packed_log: usize,
    levels: [Level; 2],
    query_work: usize,
    slack_logs: Option<[u8; 2]>,
    data_words: usize,
}}
pub struct Security {{
    positions: usize,
    list: usize,
    fold_work: usize,
    batch_work: usize,
    queries: usize,
    fold_sample_bits: usize,
}}
{widen(cut(beep, "fn ceil_log2("))}
impl Policy {{
{functions(beep, ["new", "view_count", "accepts_proof_len", "mask_layout", "initial_params",
                  "final_log", "frame", "params", "security"], policy)}
}}
{functions(beep, ["default_johnson", "independent_queries", "johnson", "distinct_queries"])}
impl Security {{
{functions(beep, ["minimum_fold_sample_bits", "fold_samples", "binding_samples"], security)}
}}
{DRIVER}"""


DRIVER = r"""
// The driver: recompute each case of standard input, and compare.
use std::io::BufRead;

fn layout_case(p: &[i64]) -> String {
    let number = |i: usize| p[i] as usize;
    let option = |i: usize| (p[i] >= 0).then_some(p[i] as usize);
    let pallas = masked_pallas::Layout {
        messages: number(3),
        products: number(4),
        gate_rounds: number(5),
    };
    let layout = pcs::Shape::new(number(0), number(1))
        .and_then(|shape| pcs::bitz::Layout::new(shape, number(2), pallas, number(6), option(7)));
    let Some(layout) = layout else {
        return "none".into();
    };
    let masks = pcs::BinaryMasks::new(layout, option(8));
    let (reduction, prefix) = masks.proof_lengths(layout, number(9), p[10] != 0);
    format!(
        "{} {} {} {} {} {} {} {}",
        layout.shape.log_bits() - layout.shape.log_rows(),
        layout.active_columns(),
        layout.end_word(),
        masks.committed_words(),
        reduction,
        prefix,
        pallas.proof_len(),
        pallas.words()
    )
}

fn policy_case(p: &[i64], expected: &str) -> String {
    let number = |i: usize| p[i] as usize;
    let slacks = (p[5] != 0 || p[6] != 0).then_some([p[5] as u8, p[6] as u8]);
    let rates = [number(1), number(2)];
    let policy = Policy::new(number(0), rates, number(4), number(3), number(7), slacks);
    let Some(policy) = policy else {
        return "none".into();
    };
    let first = policy.security(&policy.initial_params(), 0);
    let second = policy.security(&policy.params(1, policy.packed_log - FIRST_FOLD_LOG), 1);
    let frame = policy.frame();
    let mut got = format!(
        "{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
        policy.packed_log, frame[0], frame[1], frame[2], frame[3], frame[4], frame[5],
        policy.view_count(), first.queries, second.queries, first.list, second.list,
        first.fold_work, second.fold_work, first.batch_work, second.batch_work
    );
    // The lengths that the policy takes are every 32 bytes from a least to a greatest one. Ask
    // halo2 about the two that the case gives, and about the lengths next to them.
    let lengths: Vec<usize> =
        expected.split_whitespace().skip(16).map(|x| x.parse().unwrap()).collect();
    if let [least, greatest] = lengths[..] {
        let takes = |len: usize| policy.accepts_proof_len(len);
        if takes(least) && takes(greatest) && !takes(least - 32) && !takes(greatest + 32)
            && !takes(least + 1) && !takes(greatest - 1) && (least == greatest || takes(least + 32))
        {
            got += &format!(" {least} {greatest}");
        } else {
            got += " other-lengths";
        }
    }
    got
}

fn main() {
    let mut counts = std::collections::BTreeMap::<String, [usize; 3]>::new();
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let (head, expected) = line.split_once('|').expect("a case has a bar");
        let expected = expected.trim();
        let mut words = head.split_whitespace();
        let kind = words.next().expect("a case has a kind");
        let p: Vec<i64> = words.map(|x| x.parse().unwrap()).collect();
        let got = match kind {
            "layout" => layout_case(&p),
            "policy" => policy_case(&p, expected),
            other => panic!("unknown kind of case: {other}"),
        };
        let count = counts.entry(kind.to_string()).or_default();
        count[0] += 1;
        count[1] += usize::from(got != "none");
        if got != expected {
            count[2] += 1;
            if count[2] <= 5 {
                println!("DIFFERS: {}\n  Lean:  {expected}\n  halo2: {got}", head.trim());
            }
        }
    }
    let mut failed = false;
    for kind in ["layout", "policy"] {
        let [cases, some, differ] = counts.get(kind).copied().unwrap_or_default();
        println!("{kind}: {cases} cases, {some} that key generation takes, {differ} differ");
        failed |= differ != 0 || some == 0 || some == cases;
    }
    std::process::exit(i32::from(failed));
}
"""


def run(*command, **options):
    return subprocess.run(command, check=True, **options)


def main():
    arguments = sys.argv[1:]
    commit, url = pin("HALO2_COMMIT"), pin("HALO2_URL")
    with tempfile.TemporaryDirectory() as work:
        work = pathlib.Path(work)
        if arguments[:1] == ["--halo2"] and len(arguments) == 2:
            halo2 = pathlib.Path(arguments[1]).resolve()
            head = run("git", "-C", halo2, "rev-parse", "HEAD", capture_output=True, text=True)
            if head.stdout.strip() != commit:
                sys.exit(f"{halo2} is at {head.stdout.strip()}, and the pinned commit is {commit}")
        elif not arguments:
            halo2 = work / "halo2"
            run("git", "init", "--quiet", halo2)
            run("git", "-C", halo2, "fetch", "--quiet", "--depth", "1", url, commit)
            run("git", "-C", halo2, "checkout", "--quiet", "--detach", "FETCH_HEAD")
        else:
            sys.exit(__doc__)
        (work / "crate" / "src").mkdir(parents=True)
        (work / "crate" / "src" / "main.rs").write_text(crate(halo2))
        (work / "crate" / "Cargo.toml").write_text(
            '[package]\nname = "layouts"\nversion = "0.0.0"\nedition = "2021"\n\n'
            "[workspace]\n\n[profile.release]\noverflow-checks = true\n"
        )
        run("cargo", "build", "--release", "--quiet", "--offline", cwd=work / "crate")
        cases = run("lake", "env", "lean", "--run", CASES, cwd=ROOT, capture_output=True)
        print(f"halo2 at {commit}:")
        sys.stdout.flush()
        result = subprocess.run([work / "crate" / "target" / "release" / "layouts"],
                                input=cases.stdout)
        if result.returncode != 0:
            sys.exit(1)
        print("the Lean layouts are halo2's on every case.")


if __name__ == "__main__":
    main()
