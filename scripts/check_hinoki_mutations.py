#!/usr/bin/env python3
"""Check semantic rejection of mutations to two private Hinoki captures."""

import argparse
from dataclasses import dataclass
from hashlib import blake2s
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile


EVENT = struct.Struct("<BQ")
U64 = struct.Struct("<Q")
U32 = struct.Struct("<I")
FIELD_BYTES = 16
DIGEST_BYTES = 32
CHUNK_BYTES = 1 << 16
ABSORB, SAMPLE, DOMAIN, CAPTURE, RESUME = range(5)
BINDING_DOMAIN = b"Halo2 BEEP witness binding v2"


@dataclass(frozen=True)
class Event:
    tag: int
    offset: int
    payload: int
    end: int

    @property
    def size(self):
        return self.end - self.payload

    def data(self, raw):
        return raw[self.payload:self.end]


@dataclass(frozen=True)
class Mutation:
    name: str
    phase: str
    expected: str
    changed: dict


def need(condition, message):
    if not condition:
        raise ValueError(message)


def flip(raw, offset):
    need(0 <= offset < len(raw), f"mutation offset {offset} is outside the artifact")
    return raw[:offset] + bytes([raw[offset] ^ 1]) + raw[offset + 1:]


def single(name, phase, path, raw, offset, expected):
    return Mutation(
        f"{name} at {path} byte {offset}", phase, expected, {path: flip(raw, offset)}
    )


def events(raw):
    offset = 0
    while offset < len(raw):
        need(len(raw) - offset >= EVENT.size, f"fixture event header at byte {offset}")
        tag, count = EVENT.unpack_from(raw, offset)
        payload = offset + EVENT.size
        end = payload + count
        need(tag <= RESUME and end <= len(raw), f"fixture event payload at byte {offset}")
        yield Event(tag, offset, payload, end)
        offset = end


def split_events(raw):
    binding_stop = next(event.offset for event in events(raw) if event.tag == DOMAIN and event.offset)
    tail = len(raw) - binding_stop
    need(tail > 0 and tail % 2 == 0, "fixture prover and verifier event lengths")
    midpoint = binding_stop + tail // 2
    body = raw[binding_stop:midpoint]
    need(body == raw[midpoint:], "fixture prover and verifier events differ")
    return raw[:binding_stop], body


def placement_offsets(capture):
    placement = (capture / "compile/placement").read_bytes()
    label = b"separated binary witness v4"
    need(placement.startswith(label), "fixture separated placement label")
    cursor = len(label) + 4 * U64.size
    order = placement[cursor]
    cursor += 1
    if order == 1:
        _, segments = struct.unpack_from("<QQ", placement, cursor)
        cursor += (2 + 4 * segments) * U64.size
    else:
        need(order == 0, "fixture binary slot order")
    blocks = (capture / "compile/address-blocks").read_bytes()
    count = (len(blocks) + CHUNK_BYTES - 1) // CHUNK_BYTES
    digest = blake2s(blocks[:CHUNK_BYTES], person=b"HinokiKC").digest()
    need(count > 0 and placement[cursor:cursor + 1 + DIGEST_BYTES] == b"\x01" + digest,
         "fixture first address-block chunk digest")
    expected_binding_count = cursor + (1 + DIGEST_BYTES) * count + 1 + U64.size
    need(U64.unpack_from(placement, expected_binding_count)[0] > 0, "fixture binary bindings")
    return placement, cursor + 1, expected_binding_count + U64.size


def key_mutations(capture):
    # Keep the relation bytes intact. JS2 must expand the committed shapes,
    # whereas KS must compare the chunk digests for the two exported lists.
    js2 = json.loads((capture / "manifest.json").read_text())["circuit"] == "js2"
    for path in ("compile/gates", "compile/derived"):
        expected = "trailing expanded gates or derived definitions" if js2 else "section bytes differ"
        yield Mutation(f"trailing byte in {path}", "key", expected,
                       {path: (capture / path).read_bytes() + b"\0"})

    fields = (capture / "compile/fields").read_bytes()
    label = b"Pallas relation in short numbers v1"
    header_size = 8 * U64.size
    need(fields.startswith(label, header_size), "fixture field slot label")
    first_slot = header_size + len(label)
    slots = U64.unpack_from(fields, 3 * U64.size)[0]
    need(slots > 0, "fixture field slots")
    coeff_label = b"Pallas coefficients by index v1"
    coeff_section = first_slot + slots * 2 * U32.size
    need(fields.startswith(coeff_label, coeff_section), "fixture coefficient label")
    first_coeff = coeff_section + len(coeff_label) + U64.size
    yield single("coefficient 0", "key", "compile/fields", fields, first_coeff, "relation digest at byte")
    yield single("slot 0 offset", "key", "compile/fields", fields, first_slot, "relation digest at byte")

    placement, chunk, binding = placement_offsets(capture)
    yield single("binary binding 0", "key", "compile/placement", placement, binding, "relation digest at byte")
    yield single("address-block digest chunk 0", "key", "compile/placement", placement, chunk,
                 "relation digest at byte")
    policy = (capture / "key/policy").read_bytes()
    yield single("occupied prefix", "key", "key/policy", policy, 3 * U64.size, "policy at byte 24")
    groups = (capture / "key/groups").read_bytes()
    yield single("pad home 0", "key", "key/groups", groups, 0, "placement at byte 0")


def wire_parts(raw):
    cursor = 0
    result = []
    for _ in range(7):
        size = U64.unpack_from(raw, cursor)[0]
        cursor += U64.size
        need(cursor + size <= len(raw), "fixture wire section length")
        result.append(raw[cursor:cursor + size])
        cursor += size
    need(cursor == len(raw), "fixture wire has trailing bytes")
    return result


def publish(parts):
    root, binding, nonce, pallas, bits, reduction, opening = parts
    return (root + binding + nonce + U32.pack(len(pallas)) + pallas + bits
            + U32.pack(len(reduction)) + reduction + U32.pack(len(opening)) + opening)


def opening_mutations(capture, binding, body, frames):
    # An empty resume marker follows the replay of the initial binding.
    nested = next(frame for frame in frames if frame.tag == DOMAIN and frame.data(body) == BINDING_DOMAIN)
    nested_end = nested.offset + len(binding)
    need(body[nested.offset:nested_end] == binding, "fixture nested witness binding")
    resume, = (frame for frame in frames if frame.tag == RESUME)
    need(resume.offset == nested_end and resume.size == 0, "fixture opening resume")
    opening = [frame for frame in frames if frame.offset >= resume.end]
    key_frame = (capture / "key/frame").read_bytes()
    fold_count = key_frame[4]
    width = 1 << fold_count
    # Each fold absorbs its work nonce, samples one challenge and absorbs
    # its batch nonce. Use the final level's fold challenges.
    folds = [
        int.from_bytes(challenge.data(body), "little")
        for work, challenge, batch in zip(opening, opening[1:], opening[2:])
        if (work.tag, work.size) == (ABSORB, U64.size)
        and (challenge.tag, challenge.size) == (SAMPLE, FIELD_BYTES)
        and (batch.tag, batch.size) == (ABSORB, U64.size)
    ]
    need(fold_count > 0 and len(folds) == key_frame[2] + fold_count, "fixture opening fold challenges")
    # Both Boolean factors are nonzero except at 0 or 1. A challenge of
    # one forces the high bit for the first nonzero basis coefficient.
    lane = sum(1 << i for i, challenge in enumerate(folds[-fold_count:]) if challenge == 1)
    row_start = 1 + max(i for i, frame in enumerate(opening) if frame.tag == SAMPLE)
    policy = (capture / "key/policy").read_bytes()
    final_queries = U64.unpack_from(policy, (7 + 5 + key_frame[2]) * U64.size)[0]
    terminal = opening[row_start:]
    need(len(terminal) == 3 and all(f.tag == CAPTURE for f in terminal),
         "fixture final rows, siblings and salts")
    rows, siblings, salts = terminal
    row_bytes = width * FIELD_BYTES
    need(rows.size == final_queries * row_bytes and salts.size == final_queries * DIGEST_BYTES,
         "fixture final opening dimensions")
    start = lane * FIELD_BYTES
    suffix = bytearray()
    omitted = body[rows.payload + start:rows.payload + start + FIELD_BYTES]
    for offset in range(rows.payload, rows.end, row_bytes):
        suffix.extend(body[offset:offset + start])
        suffix.extend(body[offset + start + FIELD_BYTES:offset + row_bytes])
    suffix.extend(siblings.data(body))
    suffix.extend(salts.data(body))
    parts = wire_parts((capture / "run/wire").read_bytes())
    need(parts[-1].endswith(suffix), "fixture recorded opening suffix")
    need(publish(parts) == (capture / "run/result").read_bytes(), "fixture published wire bytes")
    opening_part = parts[-1]
    offset = len(opening_part) - len(suffix) + start

    def wire_mutation(name, opening_bytes, expected):
        mutated = [*parts[:-1], opening_bytes]
        raw = b"".join(U64.pack(len(part)) + part for part in mutated)
        return Mutation(name, "bundle", expected, {"run/wire": raw, "run/result": publish(mutated)})

    yield wire_mutation(f"restore omitted lane {lane} of final row 0 at opening byte {offset}",
                        opening_part[:offset] + omitted + opening_part[offset:], "ring switch or BEEP messages")

    first_queries = U64.unpack_from(policy, 7 * U64.size)[0]
    first_width = 1 << key_frame[2]
    first_rows, = (f for f in opening if f.tag == ABSORB and f.size == first_queries * first_width * FIELD_BYTES)
    prefix = b"".join(f.data(body) for f in opening if f.tag == ABSORB and f.offset <= first_rows.offset)
    need(opening_part.count(prefix) == 1, "fixture first opening rows")
    path_start = opening_part.index(prefix) + len(prefix)
    yield wire_mutation("first Merkle sibling on the wire", flip(opening_part, path_start),
                        "BEEP first Merkle root mismatch")


def run_mutations(capture):
    yield Mutation("surplus advice cell", "bundle", "unused selected advice",
                   {"run/advice": (capture / "run/advice").read_bytes() + bytes(32)})
    reads = (capture / "run/reads").read_bytes()
    yield single("entropy read count 0", "bundle", "run/reads", reads, 0, "stream reads at byte 0")
    raw = (capture / "run/events").read_bytes()
    binding, body = split_events(raw)
    frames = list(events(body))

    def mirrored(name, changed, expected):
        return Mutation(name, "bundle", expected, {"run/events": binding + changed + changed})

    sample = next(frame for frame in frames if frame.tag == SAMPLE)
    yield mirrored(f"challenge at event byte {len(binding) + sample.offset}", flip(body, sample.payload),
                   f"transcript sample mismatch at byte {len(binding) + sample.offset}")
    pair = next(
        (a, b)
        for a, b in zip(frames, frames[1:])
        if a.offset > sample.offset
        and (a.tag, a.size) == (ABSORB, DIGEST_BYTES)
        and (b.tag, b.size) == (ABSORB, DIGEST_BYTES)
        and a.data(body) != b.data(body)
    )
    first, second = pair
    swapped = (body[:first.offset] + body[second.offset:second.end]
               + body[first.offset:first.end] + body[second.end:])
    yield mirrored(f"message order at event byte {len(binding) + first.offset}", swapped,
                   "transcript sample mismatch at byte")
    resume = next(frame for frame in frames if frame.tag == RESUME)
    yield mirrored("missing opening resume", body[:resume.offset] + body[resume.end:],
                   "expected BEEP opening resume")
    yield mirrored("nonempty opening resume",
                   body[:resume.offset] + EVENT.pack(RESUME, 1) + b"\0" + body[resume.end:],
                   "expected BEEP opening resume")
    yield from opening_mutations(capture, binding, body, frames)

    rows, siblings, salts = frames[-3:]
    need(all(f.tag == CAPTURE for f in (rows, siblings, salts)), "fixture final capture-only frames")
    reclassified = body[:rows.offset] + bytes([ABSORB]) + body[rows.offset + 1:]
    yield mirrored("terminal rows marked as a transcript absorb", reclassified,
                   f"unexpected opening frame at byte {len(binding) + rows.offset}, expected tag {CAPTURE}")
    yield mirrored("terminal Merkle salt", flip(body, salts.payload), "BEEP second Merkle root mismatch")

    result = (capture / "run/result").read_bytes()
    yield single("proof byte", "bundle", "run/result", result, 0, "published proof at byte 0")
    status = (capture / "run/status").read_bytes()
    yield single("final status", "bundle", "run/status", status, 0, "reported verifier status at byte 0")

    last = frames[-1]
    yield mirrored(f"truncated event at byte {len(binding) + last.offset}", body[:-1],
                   "truncated event payload at byte")
    yield mirrored(f"missing final event at byte {len(binding) + last.offset}", body[:last.offset],
                   "truncated opening transcript at frame")
    yield mirrored(f"surplus event at byte {len(binding) + len(body)}", body + body[last.offset:last.end],
                   "surplus opening frames after frame")


def reject(checker, command, expected, description):
    result = subprocess.run([str(checker), *command], capture_output=True, text=True, check=False)
    diagnostic = next((s for s in result.stderr.splitlines() if s.startswith("rejected ")), "")
    need(result.returncode == 1 and expected in diagnostic,
         f"{description}: expected rejection containing {expected!r}, got {result.returncode}\n"
         f"{result.stderr}{result.stdout}")
    print(f"{description}: {diagnostic}", flush=True)


def check_mutation(checker, capture, circuit, mutation):
    with tempfile.TemporaryDirectory(prefix=".hinoki-mutation-", dir=capture.parent) as tmp:
        copy = Path(tmp) / "capture"
        shutil.copytree(capture, copy, copy_function=os.link)
        manifest_path = copy / "manifest.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        for name, raw in mutation.changed.items():
            target = copy / name
            target.unlink()
            target.write_bytes(raw)
            manifest["files"][name] = {"bytes": len(raw), "blake2s": blake2s(raw).hexdigest()}
        # Keep the transport metadata valid so rejection reaches the intended check.
        manifest_path.unlink()
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        command = [mutation.phase, "--key", str(copy)]
        if mutation.phase == "bundle":
            command.extend(["--run", str(copy)])
        reject(checker, command, mutation.expected, f"{circuit} {mutation.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, metavar="CHECKER")
    parser.add_argument("js2", type=Path, metavar="JS2_DIR")
    parser.add_argument("ks", type=Path, metavar="KS_DIR")
    args = parser.parse_args()
    checker = args.checker.resolve()
    js2, ks = args.js2.resolve(), args.ks.resolve()
    try:
        for circuit, capture, other in (("js2", js2, ks), ("ks-auth", ks, js2)):
            for mutations in (key_mutations, run_mutations):
                for mutation in mutations(capture):
                    check_mutation(checker, capture, circuit, mutation)
            reject(checker, ["bundle", "--key", str(capture), "--run", str(other)],
                   "run key at byte", f"{circuit} cross-key splice")
    except (OSError, ValueError, StopIteration, struct.error) as error:
        print(f"Hinoki mutation checks failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
