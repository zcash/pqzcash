#!/usr/bin/env python3
"""Cross-check known answers in PQZcash/Hash/Blake2s.lean and Capture/Blake2s.lean.

`hashlib.blake2s` independently checks the RFC 7693 vectors (`""`, `"abc"`),
the full-block `HinokiN1` and `HinokiA1` Merkle vectors, and the `product_gate`
`key/v2` digest (`zakura-core/common` 901b33cfaafd88405c464aeccec7e9ae6dfbf3a1).

Because Python's `hashlib.blake2s` rejects `max_depth = 0`, the `blake2xs` helper
below is a standalone implementation of the BLAKE2X specification (Sections 2 and
3), cross-checked against the Go `x/crypto/blake2s.NewXOF` vectors pinned in
`crates/hinoki/src/suite.rs` at the same revision.
"""

import hashlib
import pathlib
import re
import struct
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
HASH_LEAN = ROOT / "PQZcash" / "Hash" / "Blake2s.lean"
CAPTURE_LEAN = ROOT / "PQZcash" / "Hinoki" / "Capture" / "Blake2s.lean"

MASK = 0xFFFFFFFF
IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]


def rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & MASK


def g(v: list[int], a: int, b: int, c: int, d: int, x: int, y: int) -> None:
    v[a] = (v[a] + v[b] + x) & MASK
    v[d] = rotr(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & MASK
    v[b] = rotr(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + y) & MASK
    v[d] = rotr(v[d] ^ v[a], 8)
    v[c] = (v[c] + v[d]) & MASK
    v[b] = rotr(v[b] ^ v[c], 7)


def blake2s(
    data: bytes,
    key: bytes = b"",
    fanout: int = 1,
    max_depth: int = 1,
    leaf_length: int = 0,
    node_offset: int = 0,
    node_depth: int = 0,
    inner_len: int = 0,
    personal: bytes = b"",
) -> bytes:
    assert len(key) <= 32
    assert len(personal) <= 8
    pers = personal.ljust(8, b"\x00")
    p = [
        32 | (len(key) << 8) | (fanout << 16) | (max_depth << 24),
        leaf_length & MASK,
        node_offset & MASK,
        ((node_offset >> 32) & 0xFFFF) | (node_depth << 16) | (inner_len << 24),
        0,
        0,
        struct.unpack("<I", pers[:4])[0],
        struct.unpack("<I", pers[4:8])[0],
    ]
    h = [IV[i] ^ p[i] for i in range(8)]
    buf = (key.ljust(64, b"\x00") if key else b"") + data
    if not buf:
        buf = b"\x00"
        real_len = 0
    else:
        real_len = len(buf)
    blocks = max(1, (len(buf) + 63) // 64)
    for bi in range(blocks):
        chunk = buf[bi * 64 : (bi + 1) * 64]
        last = bi == blocks - 1
        t = real_len if last else (bi + 1) * 64
        m = list(struct.unpack("<16I", chunk.ljust(64, b"\x00")))
        v = h + IV[:4] + [
            IV[4] ^ (t & MASK),
            IV[5] ^ ((t >> 32) & MASK),
            IV[6] ^ (MASK if last else 0),
            IV[7],
        ]
        for r in range(10):
            s = SIGMA[r]
            g(v, 0, 4, 8, 12, m[s[0]], m[s[1]])
            g(v, 1, 5, 9, 13, m[s[2]], m[s[3]])
            g(v, 2, 6, 10, 14, m[s[4]], m[s[5]])
            g(v, 3, 7, 11, 15, m[s[6]], m[s[7]])
            g(v, 0, 5, 10, 15, m[s[8]], m[s[9]])
            g(v, 1, 6, 11, 12, m[s[10]], m[s[11]])
            g(v, 2, 7, 8, 13, m[s[12]], m[s[13]])
            g(v, 3, 4, 9, 14, m[s[14]], m[s[15]])
        h = [h[i] ^ v[i] ^ v[i + 8] for i in range(8)]
    return struct.pack("<8I", *h)


def blake2xs(key: bytes, message: bytes, length: int) -> bytes:
    assert length <= (1 << 32) * 32
    unknown = 0xFFFF << 32
    root = blake2s(message, key=key, node_offset=unknown)
    out = bytearray()
    idx = 0
    while len(out) < length:
        out.extend(
            blake2s(
                root,
                fanout=0,
                max_depth=0,
                leaf_length=32,
                node_offset=unknown | idx,
                inner_len=32,
            )
        )
        idx += 1
    return bytes(out[:length])


def parse_hex_bytes(block: str) -> bytes:
    return bytes(int(b, 16) for b in re.findall(r"0x([0-9a-fA-F]{2})", block))


def main() -> int:
    hash_text = HASH_LEAN.read_text()
    capture_text = CAPTURE_LEAN.read_text()
    seed = bytes(range(32))
    merkle_input = bytes(range(64))

    # Cross-check our reference blake2s against Python stdlib hashlib.blake2s.
    std_vectors = [
        ("empty", b"", b""),
        ("abc", b"abc", b""),
        ("merkle_node", merkle_input, b"HinokiN1"),
        ("merkle_salted_leaf", merkle_input, b"HinokiA1"),
    ]
    checks: list[tuple[str, str]] = []
    for name, data, personal in std_vectors:
        ref = blake2s(data, personal=personal)
        std = hashlib.blake2s(data, digest_size=32, person=personal).digest()
        assert ref == std, f"hashlib mismatch on {name}"
        checks.append((name, ref.hex()))

    for name, label in [
        ("salts", b"Hinoki/S1/row-salts"),
        ("masks", b"Hinoki/S1/field-masks"),
        ("weights", b"Hinoki/S1/binary-weights"),
    ]:
        checks.append((name, blake2xs(seed, label, 64).hex()))

    # Parse every example's RHS byte list (`[0x.., ...]`).
    rhs_blocks = re.findall(r"=\s*\[([0-9a-fx,\s]+)\]\s*:=", hash_text)
    found = [parse_hex_bytes(blk).hex() for blk in rhs_blocks]
    expected = [hex_val for _, hex_val in checks]
    if found != expected:
        print("MISMATCH between Hash/Blake2s.lean known answers and Python reference:")
        print(f"  expected {len(expected)} vector(s), found {len(found)}")
        for (name, exp), got in zip(checks, found):
            if exp != got:
                print(f"  {name}: expected {exp}, got {got}")
        return 1

    # Also cross-check keyV2DomainBytes and productGateKeyV2 in Capture/Blake2s.lean.
    ml = re.search(r"def keyV2DomainBytes\s*:.*?=\s*\[([0-9a-fx,\s]+)\]", capture_text, re.DOTALL)
    if not ml:
        print("MISMATCH: could not find keyV2DomainBytes in Capture/Blake2s.lean")
        return 1
    lean_label = parse_hex_bytes(ml.group(1))
    label = b"zcash/halo2-hinoki/key/v2"
    if lean_label != label:
        print(f"MISMATCH on keyV2DomainBytes: expected {label!r}, got {lean_label!r}")
        return 1

    m = re.search(r"expected\s*:=\s*#v\[([0-9a-fx,\s]+)\]", capture_text)
    if not m:
        print("MISMATCH: could not find productGateKeyV2 expected vector in Capture/Blake2s.lean")
        return 1
    lean_key_digest = parse_hex_bytes(m.group(1))
    domain = b"known answers"
    circuit_digest = bytes.fromhex(
        "0efacaa46ba5413f38216b247e62091bf04702837441445ca3a3b01120693cec"
    )
    beep_frame = bytes.fromhex("ed1204760338")
    payload = (
        struct.pack("<Q", len(domain))
        + domain
        + circuit_digest
        + bytes([16, 20])
        + beep_frame
        + struct.pack("<QQQIQ", 857, 128, 128, 8, 2)
        + bytes([14, 10])
        + struct.pack("<I", 10)
    )
    std_key_digest = hashlib.blake2s(
        struct.pack("<Q", len(label)) + label + payload,
        digest_size=32,
        person=b"HinokiS1",
    ).digest()
    if lean_key_digest != std_key_digest:
        print("MISMATCH on productGateKeyV2:")
        print(f"  expected {std_key_digest.hex()}, got {lean_key_digest.hex()}")
        return 1

    print(
        f"OK: verified {len(checks)} Hash/Blake2s.lean vectors and "
        "productGateKeyV2 (Capture/Blake2s.lean)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
