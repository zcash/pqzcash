#!/usr/bin/env python3
"""Compute the known answers of PQZcash/Hash/Blake3.lean again, without Lean.

    python3 scripts/check-blake3-known-answers.py [--official test_vectors.json]

The Lean file checks its definitions against bytes that are written in it: an example of the
specification, test vectors of the reference implementation, and one output of the blake3 crate.
This script is a second source for those bytes. It holds a transcription into Python of the
pseudocode of the Internet-Draft draft-aumasson-blake3-00, Sections 3 and 4, with the tree built
by the two rules of its Section 4.2 and not by the stack that the Lean uses. The last
quarter-round takes the message words 14 and 15, as in the paper: the draft prints 15 twice.

It reads every `example` of the section "Known answers", computes the left-hand side, and
compares the result with the bytes of the right-hand side. It exits 1 on a difference, on an
example that it cannot read, or if the count of examples that it read is not the count of
`decide +kernel` proofs in the section.

--official also checks the transcription against the test vectors of the reference
implementation, test_vectors/test_vectors.json of BLAKE3-team/BLAKE3, in all 131 bytes of each of
the three modes. The file is not in this repository.
"""

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN = ROOT / "PQZcash" / "Hash" / "Blake3.lean"

MASK = 0xFFFFFFFF
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START, CHUNK_END, PARENT, ROOT_FLAG = 0x01, 0x02, 0x04, 0x08
KEYED_HASH, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL = 0x10, 0x20, 0x40


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & MASK


def g(v, a, b, c, d, x, y):
    v[a] = (v[a] + v[b] + x) & MASK
    v[d] = rotr(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & MASK
    v[b] = rotr(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + y) & MASK
    v[d] = rotr(v[d] ^ v[a], 8)
    v[c] = (v[c] + v[d]) & MASK
    v[b] = rotr(v[b] ^ v[c], 7)


def compress(h, m, t, length, flags):
    """BLAKE3_COMPRESS of the draft's Section 3.3: all sixteen words of the result."""
    v = h + IV[:4] + [t & MASK, (t >> 32) & MASK, length, flags]
    m = list(m)
    for _ in range(7):
        g(v, 0, 4, 8, 12, m[0], m[1])
        g(v, 1, 5, 9, 13, m[2], m[3])
        g(v, 2, 6, 10, 14, m[4], m[5])
        g(v, 3, 7, 11, 15, m[6], m[7])
        g(v, 0, 5, 10, 15, m[8], m[9])
        g(v, 1, 6, 11, 12, m[10], m[11])
        g(v, 2, 7, 8, 13, m[12], m[13])
        g(v, 3, 4, 9, 14, m[14], m[15])
        m = [m[i] for i in PERMUTATION]
    return [v[i] ^ v[i + 8] for i in range(8)] + [v[i + 8] ^ h[i] for i in range(8)]


def words(data):
    """Bytes as little-endian words, padded with zeros to whole words."""
    data = data + bytes(-len(data) % 4)
    return [int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4)]


def chunk(key, flags, counter, data, root):
    """The chaining value of a chunk, or the inputs of its last compression if it is the root."""
    blocks = [data[i:i + 64] for i in range(0, len(data), 64)] or [b""]
    h = key
    for i, block in enumerate(blocks):
        last = i == len(blocks) - 1
        block_flags = flags | (CHUNK_START if i == 0 else 0) | (CHUNK_END if last else 0)
        m = words(block + bytes(64 - len(block)))
        if last and root:
            return (h, m, len(block), block_flags)
        h = compress(h, m, counter, len(block), block_flags)[:8]
    return h


def subtree(key, flags, chunks, first, root):
    """A subtree over some chunks, of which the first is chunk `first` of the input. Its left
    subtree is complete and as large as it can be: the largest power of two below the count."""
    if len(chunks) == 1:
        return chunk(key, flags, first, chunks[0], root)
    left = 1 << ((len(chunks) - 1).bit_length() - 1)
    m = (subtree(key, flags, chunks[:left], first, False)
         + subtree(key, flags, chunks[left:], first + left, False))
    if root:
        return (key, m, 64, flags | PARENT)
    return compress(key, m, 0, 64, flags | PARENT)[:8]


def output(key, flags, data, block):
    """Block `block` of the output: 64 bytes."""
    chunks = [data[i:i + 1024] for i in range(0, len(data), 1024)] or [b""]
    h, m, length, node_flags = subtree(key, flags, chunks, 0, True)
    state = compress(h, m, block, length, node_flags | ROOT_FLAG)
    return b"".join(word.to_bytes(4, "little") for word in state)


def blake3(mode, parameter, data, length, first_block=0):
    """`length` bytes of output from block `first_block`. `parameter` is the key of the keyed mode
    or the context string, as bytes, of key derivation."""
    if mode == "hash":
        key, flags = IV, 0
    elif mode == "keyed":
        key, flags = words(parameter), KEYED_HASH
    else:
        key, flags = words(output(IV, DERIVE_KEY_CONTEXT, parameter, 0)[:32]), DERIVE_KEY_MATERIAL
    blocks = range(first_block, first_block + (length + 63) // 64)
    return b"".join(output(key, flags, data, block) for block in blocks)[:length]


def test_input(n):
    return bytes(i % 251 for i in range(n))


def byte_list(text):
    return bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})", text))


def known_answers(source):
    """The examples of the section: the expression, as written, with the bytes that it is given."""
    start = source.index("/-! ## Known answers")
    section = source[start:source.index("end PQZcash.Hash.Blake3", start)]
    key = re.search(r"def testKey : Vector UInt8 32 :=\s*#v\[(.*?)\]", section, re.S).group(1)
    context = re.search(r'def testContext : List UInt8 := "([^"]*)"\.toUTF8', section).group(1)
    examples = re.findall(
        r"^example : (.*?) =\n(.*?) := by decide \+kernel$", section, re.S | re.M)
    # Every `example` of the section, however it is proved: the count that the examples read
    # above are compared with, so that an example of another shape is not passed over.
    stated = len(re.findall(r"^example\b", section, re.M))
    return byte_list(key), context.encode(), examples, stated


def compute(expression, key, context):
    """The bytes of an expression of the section, or None if it is of no form that is known here."""
    forms = [
        (r"\(Mode\.hash\.root \(testInput (\d+)\)\)\.output (\d+)",
         lambda n, length: blake3("hash", None, test_input(int(n)), int(length))),
        (r"\(\(Mode\.keyed testKey\)\.root \(testInput (\d+)\)\)\.output (\d+)",
         lambda n, length: blake3("keyed", key, test_input(int(n)), int(length))),
        (r"\(\(Mode\.deriveKey testContext\)\.root \(testInput (\d+)\)\)\.output (\d+)",
         lambda n, length: blake3("derive", context, test_input(int(n)), int(length))),
        (r'\(Mode\.hash\.root "([^"]*)"\.toUTF8\.toList\)\.digest\.toList',
         lambda text: blake3("hash", None, text.encode(), 32)),
        (r"\(\(Mode\.hash\.root \[\]\)\.outputBlock \(2 \^ (\d+)\)\)\.toList",
         lambda exponent: blake3("hash", None, b"", 64, first_block=2 ** int(exponent))),
    ]
    for pattern, function in forms:
        match = re.fullmatch(pattern, expression)
        if match:
            return function(*match.groups())
    return None


def check_official(path):
    vectors = json.loads(pathlib.Path(path).read_text())
    key, context = vectors["key"].encode(), vectors["context_string"].encode()
    wrong = 0
    for case in vectors["cases"]:
        data = test_input(case["input_len"])
        for mode, parameter, name in (("hash", None, "hash"), ("keyed", key, "keyed_hash"),
                                      ("derive", context, "derive_key")):
            if blake3(mode, parameter, data, 131).hex() != case[name]:
                wrong += 1
                print(f"official test vector: {name} of {case['input_len']} bytes differs")
    print(f"official test vectors: {3 * len(vectors['cases'])} outputs computed, {wrong} differ")
    return wrong == 0


def main(arguments):
    key, context, examples, stated = known_answers(LEAN.read_text(encoding="utf-8"))
    ok = True
    for expression, written in examples:
        expression = " ".join(expression.split())
        computed = compute(expression, key, context)
        if computed is None:
            ok = False
            print(f"not read: {expression}")
        elif computed != byte_list(written):
            ok = False
            print(f"differs: {expression}")
    if len(examples) != stated:
        ok = False
        print(f"read {len(examples)} examples, but the section states {stated}")
    if not examples:
        ok = False
        print("the section states no example: nothing was computed again")
    print(f"known answers of {LEAN.relative_to(ROOT)}: {len(examples)} computed again")
    if "--official" in arguments:
        ok = check_official(arguments[arguments.index("--official") + 1]) and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
