#!/usr/bin/env python3
"""Regenerate private Hinoki captures, check transport, then invoke Lean."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import secrets
import struct
import subprocess
import sys
import tempfile

COMMON_REV = "2e9acf38ad5385820af123b284ded865e596f3e2"
CIRCUITS = ("js2", "ks-auth")
# The serialized proof length depends on the Merkle paths drawn from this tape.
CASE_1_TAPE_1_PROOF_BYTES = {"js2": 58_164, "ks-auth": 54_502}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def transport(path, circuit, command, case, tape, compare):
    manifest = json.loads((path / "manifest.json").read_text())
    for key, value in {
        "schema": 2, "advice_layout": "witness-reads-v1", "circuit": circuit, "command": command,
        "features": ["hinoki-trace", "serial"], "oracle": "concrete",
        "case": case, "tape": tape, "sink_compared": compare,
    }.items():
        require(manifest[key] == value, f"{path.name} invalid {key}")
    require(manifest["adapter"] == COMMON_REV, f"{path.name} wrong or dirty adapter")
    require(isinstance(manifest["debug_assertions"], bool), "missing Hinoki assertion mode")
    require(manifest["toolchain"].startswith("rustc "), "missing compiler version")
    files = manifest["files"]
    paths = {p.relative_to(path).as_posix() for p in path.rglob("*") if p.is_file()}
    require(paths == set(files) | {"manifest.json"}, f"{path.name} file inventory")
    for name, meta in files.items():
        file = path / name
        require(file.stat().st_size == meta["bytes"], f"{name} size")
        with file.open("rb") as stream:
            digest = hashlib.file_digest(stream, hashlib.blake2s).hexdigest()
        require(digest == meta["blake2s"], f"{name} transport digest")
    require((path / "key/domain").read_text() == manifest["domain"], "domain metadata")
    require(list((path / "key/frame").read_bytes()) == manifest["frame"], "frame metadata")
    policy = struct.unpack("<23Q", (path / "key/policy").read_bytes())
    require(list(policy) == manifest["policy"], "policy metadata")
    if command != "keygen":
        require((path / "run/tape").read_bytes() == struct.pack("<Q", tape), "tape metadata")
        if case == tape == 1:
            require(files["run/result"]["bytes"] == CASE_1_TAPE_1_PROOF_BYTES[circuit],
                    f"{circuit} pinned proof length")
    return files


def generate(root, generator, fresh):
    for c in CIRCUITS:
        for label, command, case, tape in (
            ("key", "keygen", 1, 1), ("a", "bundle", 1, 1),
            ("b", "prove", fresh, 1), ("c", "prove", 1, fresh),
        ):
            path = root / f"{c}-{label}"
            args = [generator, command, "--circuit", c, "--case", f"synthetic-{case:02}",
                    "--tape", str(tape), "--out", path]
            if label == "a":
                args.append("--compare-sink")
            subprocess.run(args, check=True)


def check(root, checker, fresh, jobs):
    tasks = []
    for c in CIRCUITS:
        key = root / f"{c}-key"
        common = transport(key, c, "keygen", 1, 1, False)
        subprocess.run([checker, "key", "--key", key], check=True)
        # The relation as data: `Spec.checkRelation` on the same key bundle. Trusted reader.
        # The key does not depend on the alternate case, so the pinned step is enough.
        if fresh == 2:
            subprocess.run([checker, "relation", "--key", key], check=True)
        runs = []
        for label, command, case, tape in (
            ("a", "bundle", 1, 1), ("b", "prove", fresh, 1), ("c", "prove", 1, fresh),
        ):
            run = root / f"{c}-{label}"
            files = transport(run, c, command, case, tape, label == "a")
            require(common == {k: v for k, v in files.items() if not k.startswith("run/")},
                    f"{run.name} changed compiled inputs or key")
            runs.append(files)
            tasks.append((key, run))
        a, b, other = runs
        for field in ("run/grid", "run/instance"):
            require(a[field] != b[field] and a[field] == other[field], f"{c} variation of {field}")
        require(a["run/seeds"] == b["run/seeds"] != other["run/seeds"], f"{c} entropy variation")
        require(len({r["run/result"]["blake2s"] for r in runs}) == 3, f"{c} proof variation")
        print(f"{c} transport and independent variations checked", flush=True)
        # The record on the pinned run, next to the satisfaction check of the specification:
        # `Relation.evalBinary` (proved equivalent to `RelationModel.BinaryHolds`) for both
        # circuits, `Relation.evalField` for a record without bit products and selections,
        # which is KS, and `Relation.evalFieldExtra` for JS2. So `RelationModel.Holds` is
        # evaluated at KS only; the JS2 equations are evaluated by an evaluator that decides
        # `RelationModel.PallasHoldsExtra`. The two JS2 `_of_satisfies` bounds
        # (`ComposedSatisfiesJs2.lean`) derive it from `Spec.Satisfies` and use it for `hrel`
        # of the JS2 record at the gate `RelationModel.gateExtra`; this run evaluates it on
        # one capture and is not part of those proofs. The mode first checks that the bundle
        # is the pinned key and that the run names its digest. Skipped with `--fresh`.
        if fresh == 2:
            subprocess.run([checker, "holds", "--key", key, "--run", root / f"{c}-a"], check=True)

    def replay(task):
        key, run = task
        subprocess.run([checker, "bundle", "--key", key, "--run", run], check=True)
        print(f"{run.name} replay passed", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(replay, tasks))
    subprocess.run([sys.executable, Path(__file__).with_name("check_hinoki_mutations.py"),
                    checker, root / "js2-a", root / "ks-auth-a"], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-revision", action="version", version=COMMON_REV,
                        help="print the pinned Common commit and exit")
    parser.add_argument("generator", type=Path)
    parser.add_argument("--checker", type=Path, default=Path(".lake/build/bin/hinoki-check"))
    parser.add_argument("--fresh", action="store_true", help="randomize the second case and tape ID")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent native replays")
    args = parser.parse_args()
    fresh = 2 + secrets.randbelow(2**31) if args.fresh else 2
    print(f"Alternate synthetic case and tape ID {fresh}", flush=True)
    with tempfile.TemporaryDirectory(prefix="hinoki-") as private:
        root = Path(private)
        generate(root, args.generator.resolve(), fresh)
        check(root, args.checker.resolve(), fresh, args.jobs)


if __name__ == "__main__":
    main()
