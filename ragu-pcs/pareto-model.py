"""Pareto surface for Ragu as a split-accumulation PCD scheme: Pedersen-IPA today against
Akita under five field/modulus choices, and against the hash-based schemes (WHIR over Pasta,
Goldilocks and a limb hybrid, a Plonky3-style FRI, the Flock/Binius-style binary-field family,
BitZ), each with ARC accumulation and with its own recursion, a draft of BitZ's
arithmetization over Akita, and Flock-style Boolean circuits over Akita's binary groups;
each priced with a conventional hash (BLAKE3) in its circuits and, as an option, with
Poseidon 1.1 (HASH_POLICIES).

Every point is one configuration. Its coordinates are compressed proof bytes, prover commitment work,
and a third measure: the merge circuit's gates or the atoms it absorbs, the decider's
verification work, or the prover's work for a whole transaction; the `proxies` of the page's
data define them. The numbers come from:
  - ragu-size-model.py: the compressed Pedersen-IPA proof, counted from Ragu's structs and
    checked against Ragu's wire format, `CompressedProof::encoded_len`, at RAGU_REVISION, and
    the circuit budget: the internal circuits' measured gate counts,
    which bound the endoscalings per step and the binders at each step rank;
  - the Akita planner runs in estimates/ and work/akita-pasta-out/groups/: opening sizes per
    number of separately committed groups, at each width variant (pasta-proof-size.md §8);
  - the WHIR reference implementation's sweep in estimates/whir-sweep-grind.tsv, Ulrich
    Haböck's FRI-Binius proof-size optimizer (frib_optimizer.py), and the BitZ and Plonky3
    benchmarks described at their families below.

Writes pareto.html next to this script: a self-contained page with the data inlined.
"""

import contextlib, csv, enum, functools, hashlib, itertools, json, math, pathlib, re, statistics, subprocess, sys
import frib_optimizer as frib


# The model's keys, one enumeration for each kind of thing a key names. A member's value is
# the name the page's data, the figures and the labels spell it by. Members of different
# enumerations are never equal, even where their values are the same string, so a table of one
# kind indexed by a key of another is an error. Where a string is needed, `.value` gives it.


class Family(enum.Enum):
    """A family of configurations on the page (LABEL)."""

    RAGU_PEDERSEN = "ragu_pedersen"
    AKITA_FP128 = "akita_fp128"
    AKITA_FP64 = "akita_fp64"
    AKITA_PASTA_Q64 = "akita_pasta_q64"
    AKITA_PASTA_SIS = "akita_pasta_sis"
    AKITA_PASTA = "akita_pasta"
    WHIR_PASTA_ARC = "whir_pasta_arc"
    WHIR_GOLD_ARC = "whir_gold_arc"
    WHIR_PASTA_GOLD_ARC = "whir_pasta_gold_arc"
    PLONKY3_GOLD_ARC = "plonky3_gold_arc"
    FLOCK_ARC = "flock_arc"
    WHIR_PASTA_REC = "whir_pasta_rec"
    WHIR_GOLD_REC = "whir_gold_rec"
    WHIR_PASTA_GOLD_REC = "whir_pasta_gold_rec"
    PLONKY3_GOLD_REC = "plonky3_gold_rec"
    FLOCK_REC = "flock_rec"
    BITZ_ARC = "bitz_arc"
    BITZ_REC = "bitz_rec"
    KISHU_FP64_CONVENTIONAL = "kishu_fp64_conventional"
    KISHU_FP64_POSEIDON = "kishu_fp64_poseidon"
    FLOCK_AKITA_Q128 = "flock_akita_q128"
    HINOKI_PASTA = "hinoki_pasta"
    TANUKI = "tanuki"


class LatticeVariant(enum.Enum):
    """An Akita commitment variant, or another lattice-based scheme where it shares a
    variant's table (CLAIM_BYTES, STAGE_VALUE_COEFFICIENTS and the like)."""

    FP128 = "fp128"
    FP64 = "fp64"
    PASTA_Q64 = "pasta_q64"
    PASTA_SIS = "pasta_sis"
    PASTA = "pasta"
    KISHU = "kishu"
    FLOCK_AKITA = "flock_akita"


class Arithmetization(enum.Enum):
    """An arithmetization: the unit an application circuit is counted in (ARITHS)."""

    PASTA = "pasta"
    FIELD64 = "field64"
    FIELD128 = "field128"
    BOOLEAN = "boolean"
    BITZ = "bitz"
    KISHU_LIMBS = "kishu_limbs"
    KISHU_FINGERPRINT = "kishu_fingerprint"


class CostUnit(enum.Enum):
    """The unit that counts an arithmetization's hashing and bit logic (logic_unit, bits_unit)."""

    PASTA = "pasta"
    FIELD64 = "field64"
    FIELD128 = "field128"
    BOOLEAN = "boolean"
    BITS = "bits"
    BITS_KISHU = "bits_kishu"


class HashUnit(enum.Enum):
    """The unit one call of a hash is counted in (HASH_UNITS)."""

    GATES = "gates"
    BOOLEAN = "boolean"
    BITS = "bits"


class PastaArithmetic(enum.Enum):
    """How a family realises the Pasta arithmetic that the Ironwood recovery circuit needs
    (PASTA_ARITH)."""

    NATIVE = "native"
    RELATION = "relation"
    LIMBS = "limbs"
    BITS = "bits"


class WhirField(enum.Enum):
    """The field of a WHIR measurement, by its name in the sweep files."""

    FIELD256 = "Field256"
    GOLDILOCKS3 = "Goldilocks3"
    GOLDILOCKS2 = "Goldilocks2"


class Modulus(enum.Enum):
    """A commitment modulus, as the estimator's tables name it (MODULUS, WIDTH_SHRINK_147)."""

    Q128 = "q128"
    Q64 = "q64"
    Q32 = "q32"
    PALLAS = "pallas"
    GOLDILOCKS = "goldilocks"


class RankMapping(enum.Enum):
    """A mapping of the catalog's instances to module ranks (MODULE_RANK_SUMS_147)."""

    OWN = "own"
    Q64 = "q64"
    PALLAS = "pallas"


class HashPolicy(enum.Enum):
    """A hash policy: the hash a configuration's proof system is priced under (HASH_POLICIES and
    LEVEL3_POLICIES), or ANY for a configuration that is the same under either policy of its
    floor."""

    BLAKE3 = "blake3"
    BLAKE2S = "blake2s"
    POSEIDON = "poseidon"
    LEVEL3_BLAKE2S = "level3_blake2s"
    LEVEL3_BLAKE2B = "level3_blake2b"
    LEVEL3_SHA3_384 = "level3_sha3_384"
    ANY = "any"


class TranscriptHash(enum.Enum):
    """The hash of a transcript under a conventional hash policy (TRANSCRIPT_HASH)."""

    BLAKE3 = "blake3"
    BLAKE2S = "blake2s"
    BLAKE2B_384 = "blake2b_384"
    SHA3_384 = "sha3_384"


class ApplicationHash(enum.Enum):
    """A hash that an application circuit computes (HASH_UNITS, HASH_PIOPS)."""

    BLAKE3 = "blake3"
    BLAKE2B_384 = (
        "blake2b_384"  # the study's hash at the 170-bit floor; Ironwood's calls are BLAKE2b-512
    )
    BLAKE2S = "blake2s"
    SHA256 = "sha256"
    SHA512 = "sha512"
    KECCAK = "keccak"


class KishuMulRoute(enum.Enum):
    """How Kishu proves a Pasta multiplication (MULT_ROUTES)."""

    LIMBS = "limbs"
    FINGERPRINT = "fingerprint"


class HashVariant(enum.Enum):
    """A hash-based variant (HASH_VARIANTS): a WHIR-type scheme over a field, or the same
    under BEEP."""

    WHIR = "whir"
    WHIR_GOLD = "whir_gold"
    WHIR_HYBRID = "whir_hybrid"
    PLONKY3 = "plonky3"
    WHIR_GOLD_BEEP = "whir_gold_beep"
    WHIR_HYBRID_BEEP = "whir_hybrid_beep"
    PLONKY3_BEEP = "plonky3_beep"


# The page's family of each Akita variant's configurations.
AKITA_FAMILY = {
    LatticeVariant.FP128: Family.AKITA_FP128,
    LatticeVariant.FP64: Family.AKITA_FP64,
    LatticeVariant.PASTA_Q64: Family.AKITA_PASTA_Q64,
    LatticeVariant.PASTA_SIS: Family.AKITA_PASTA_SIS,
    LatticeVariant.PASTA: Family.AKITA_PASTA,
}


def ceil_div(a, b):
    """a / b rounded up to a whole number, for counts of whole things: the compressions that
    hash a transcript, the words of a byte string, the queries at a floor. A share of a larger
    whole, such as one claim's bytes within a merge's transcript, stays a plain quotient."""
    return int(-(-a // b))


HERE = pathlib.Path(__file__).resolve().parent
# The page's default security floor, in quantum bits under the ADPS16 core-SVP model (the
# user, 2026-11-23); LOWER_FLOORS below lists it and the 128-bit one. Pedersen-IPA and the Flock-Akita configuration exist
# at the 128-bit floor alone, so their figures name it.
DEFAULT_FLOOR = 147
# A third level, at 170 bits (the user, 2026-12-03). It is
# set just above the lattice parameters with which ML-DSA-65 meets NIST's Level 3: that
# scheme's SIS instance is at block size 638, and the level's block size is 642, which is 187
# classical core-SVP bits and 170 in the page's quantum unit, so the level's key is 170. It
# began as an illustration that a move towards 192 bits is not
# cheap; for the lattice configurations it turned out feasible, and the hash-based families have no
# configuration.
#
# No hash with 256 bits of state gives a Merkle tree or a provable transcript this level, and
# BLAKE3's longer outputs have 256-bit bottlenecks inside. So a Merkle tree's hash is
# SHA3-384. For the transcript the page offers both choices, as two hash policies that the
# level's configurations carry: BLAKE3 and SHA3-384 (conventional_hash_gates says what each gives).
#
# Nothing at the level is measured. The openings are planned by Akita's planner
# (AKITA_170_PLANNED); the rest of a configuration is derived from its 147-bit configuration.
LEVEL3_FLOOR = 170
# The level with BLAKE2s for the transcript and for the application, which is the frontier
# page's alternative to a hash that matches the level. The trees are BLAKE2b-384 all the same.
# For a family other than Kishu its BLAKE2s is Sapling's count in a prime field (BLAKE2S_GATES).
LEVEL3_BLAKE2S = HashPolicy.LEVEL3_BLAKE2S
LEVEL3_BLAKE2B = HashPolicy.LEVEL3_BLAKE2B  # the level with BLAKE2b-384 as its hash
LEVEL3_SHA3_384 = HashPolicy.LEVEL3_SHA3_384  # the level with SHA3-384 as its hash
LEVEL3_POLICIES = (LEVEL3_BLAKE2S, LEVEL3_BLAKE2B, LEVEL3_SHA3_384)
# The level's policies whose hash matches the level: a digest of 384 bits, and a state of at
# least twice the level's bits.
LEVEL3_MATCHING = (LEVEL3_BLAKE2B, LEVEL3_SHA3_384)
# The transcript's hash under each conventional hash policy, by name. A policy that is not
# listed is an error wherever a transcript is hashed.
TRANSCRIPT_HASH = {
    HashPolicy.BLAKE3: TranscriptHash.BLAKE3,
    HashPolicy.BLAKE2S: TranscriptHash.BLAKE2S,
    LEVEL3_BLAKE2S: TranscriptHash.BLAKE2S,
    LEVEL3_BLAKE2B: TranscriptHash.BLAKE2B_384,
    LEVEL3_SHA3_384: TranscriptHash.SHA3_384,
}
BLAKE2B_BLOCK = 128  # bytes absorbed a BLAKE2b compression
BLAKE2B_STATE_BITS = 512  # its chaining value
SHA3_384_RATE = 104  # bytes absorbed a Keccak permutation
SHA3_384_DIGEST = 48
_model = {}
exec((HERE / "ragu-size-model.py").read_text().split("CHECKED_IN = ")[0], _model)
size, fixed_counts = _model["size"], _model["fixed_counts"]
max_endoscalings, min_binders = _model["max_endoscalings"], _model["min_binders"]
gates_per_merge, gate_budget = _model["gates_per_merge"], _model["gate_budget"]

# Akita opening bytes for one final group of 2^14 coefficients plus K separately committed
# groups of 2^14, from catalog_reprice on the planner's outputs, by security floor. At 128
# bits: the shipped schedule re-planned under the matching pricing (K = 0) and the per-K
# group runs (K > 0); Goldilocks is the fp64 geometry's 61,050 at K = 0, scaled by fp128's
# growth. At 147 bits: the re-plan of 2026-11-12 in a checkout whose single policy, runtime
# width tables and compression cells are retargeted to that floor, the Goldilocks configurations
# planned in the fp64 geometry.
STEP_RANKS = (12, 13, 14, 15, 16, 17)  # step circuits of 2^(step rank-2) gates
HASH_STEP_RANKS = (
    13,
    14,
    15,
    16,
)  # the WHIR-type configurations depend on the step rank only through their circuit count
# The bit arithmetizations' steps commit 2^(step rank) bits or digits, and their merge is nearly a
# fixed cost, so the transaction measure falls with the step rank until one step holds the whole
# application: the recovery circuit's 8.4 million bits at step rank 24 for BitZ, its 4.7 million
# digits at step rank 23 for Kishu. The step ranks stop there.
BITZ_STEP_RANKS = tuple(range(12, 25))
FRONTEND_STEP_RANKS = tuple(range(12, 24))
AKITA_K = [0, 1, 2, 4, 8, 12]
AKITA_128 = {
    LatticeVariant.FP128: [65074, 69044, 71066, 69492, 68485, 70404],
    LatticeVariant.FP64: None,  # fp64 geometry: 61,050 at K=0; scaled below by fp128's growth
    LatticeVariant.PASTA_Q64: [70725, 74212, 75562, 76804, 77445, 78580],
    LatticeVariant.PASTA_SIS: [83234, 87844, 90090, 89924, 89669, 91700],
    LatticeVariant.PASTA: [101441, 115108, 119146, 116164, 114117, 117940],
}
AKITA_128[LatticeVariant.FP64] = [round(61050 * v / 65074) for v in AKITA_128[LatticeVariant.FP128]]
AKITA_147 = {
    LatticeVariant.FP128: [72443, 76559, 76972, 80721, 76019, 82521],
    LatticeVariant.FP64: [65669, 68584, 68734, 69530, 69646, 69810],
    LatticeVariant.PASTA_Q64: [77227, 78863, 82236, 83233, 83859, 86697],
    LatticeVariant.PASTA_SIS: [91755, 95439, 97916, 100961, 98515, 104425],
    LatticeVariant.PASTA: [110106, 128591, 129276, 136417, 127827, 139881],
}
AKITA = {128: AKITA_128, 147: AKITA_147}


def extrapolate_floor(at128, at147, floor=LEVEL3_FLOOR):
    """A planned quantity at an unplanned floor, on the line through its 128- and 147-bit
    values. The floors are proportional to their block sizes, so the line is in either."""
    return at147 + (at147 - at128) * (floor - 147) / (147 - 128)


def opening_challenge_atoms(name, total):
    """The checking-field atoms in the non-terminal levels of a planned schedule's opening,
    and the bytes of the 64-bit profile's extension-opening reduction, from the planner's
    re-pricing of that schedule: the file `name` under estimates/, and in it the row with no
    separately committed group whose total is `total`. The re-pricings give the non-terminal
    bytes with native-field and checking-field atoms both at 16 bytes, both at 32, and at 8 and
    32, which three sums determine the two counts and the bytes that do not scale."""
    with (HERE / "estimates" / name).open() as f:
        row = next(
            r
            for r in csv.DictReader(f, delimiter="\t")
            if int(r["original_total"]) == total and r["logical_key"].endswith("=")
        )
    at16, at32, at8_32 = (
        int(row[f"{k}_nonterminal"]) for k in ("original", "pallas", "pallas_q64")
    )
    fixed = 2 * at16 - at32
    atoms = (at16 - fixed) // 16
    challenge = (at8_32 - fixed - 8 * atoms) // 24
    assert 16 * atoms + fixed == at16 and 8 * (atoms - challenge) + 32 * challenge + fixed == at8_32
    return challenge, int(row["goldilocks_terminal_eor"])


OPENING_CHALLENGE_ATOMS, FP64_EOR_BYTES = opening_challenge_atoms(
    "reprice-replan-base.tsv", AKITA_128[LatticeVariant.FP128][0]
)
# The opening at the 170-bit floor, planned by Akita's planner at a 170-bit floor with the
# level's three-map compression chain (scripts/akita-170-pipeline.sh, on the worktree that
# scripts/patches/akita/0003-* and 0008-* make; scripts/akita-150-page-inputs.py prints the table from
# the run's output). The planner keeps each profile's own checking field, so the level's wider
# checking-field atoms are added to it.
AKITA_170_PLANNED = {
    LatticeVariant.FP128: [75822, 77866, 76630, 76928, 81656, 82404],
    LatticeVariant.FP64: [70065, 72235, 72385, 73215, 75903, 76084],
    LatticeVariant.PASTA_Q64: [79130, 82506, 83558, 84144, 86984, 88436],
    LatticeVariant.PASTA_SIS: [97118, 98698, 98726, 99312, 104200, 105652],
    LatticeVariant.PASTA: [114021, 131082, 129062, 129648, 138632, 140084],
}
# The planner keeps each profile's own checking field. So the level's plan is counted in the
# same way, and its checking-field atoms are widened to the level's checking field: 16 bytes more
# each where the 128-bit field's claims move to its quadratic extension, and 8 more where the
# 64-bit profile's move to the cubic one, whose extension-opening reduction grows by half.
LEVEL3_OPENING_CHALLENGE_ATOMS, LEVEL3_FP64_EOR_BYTES = opening_challenge_atoms(
    "reprice-replan-base-170.tsv", AKITA_170_PLANNED[LatticeVariant.FP128][0]
)
LEVEL3_OPENING_EXTRA = {
    LatticeVariant.FP128: 16 * LEVEL3_OPENING_CHALLENGE_ATOMS,
    LatticeVariant.FP64: 8 * LEVEL3_OPENING_CHALLENGE_ATOMS + LEVEL3_FP64_EOR_BYTES // 2,
}
AKITA[LEVEL3_FLOOR] = {
    v: [planned + LEVEL3_OPENING_EXTRA.get(v, 0) for planned in AKITA_170_PLANNED[v]]
    for v in AKITA_147
}
# What the line through the 128- and 147-bit plans would have given at the level, for the
# page's comparison of the plan with it.
AKITA_170_EXTRAPOLATED = {
    v: [round(extrapolate_floor(a, b)) for a, b in zip(AKITA_128[v], AKITA_147[v])]
    for v in AKITA_147
}

# Bytes per doubling of the polynomial, from the 2^14 and 2^24 rows of the same runs: the
# growth is concave (fp128: 1,126 per doubling from 2^14 to 2^16, 459 from 2^16 to 2^24, 229
# beyond), and the page extrapolates from 2^14 to about 2^23, so the slope over those ten
# doublings is the one to use; at 128 bits Goldilocks takes fp128's, scaled as its table is,
# and at 147 bits and at the 170-bit floor its own 2^14 and 2^26 rows. The level's slopes
# are from the level's plan.
SLOPE = {
    128: {
        LatticeVariant.FP128: 592,
        LatticeVariant.FP64: 555,
        LatticeVariant.PASTA_Q64: 953,
        LatticeVariant.PASTA_SIS: 1112,
        LatticeVariant.PASTA: 1371,
    },
    147: {
        LatticeVariant.FP128: 584,
        LatticeVariant.FP64: 662,
        LatticeVariant.PASTA_Q64: 1104,
        LatticeVariant.PASTA_SIS: 1118,
        LatticeVariant.PASTA: 1175,
    },
}
SLOPE[LEVEL3_FLOOR] = {
    LatticeVariant.FP128: 419,
    LatticeVariant.FP64: 752,
    LatticeVariant.PASTA_Q64: 1069,
    LatticeVariant.PASTA_SIS: 800,
    LatticeVariant.PASTA: 1097,
}
DIGITS = {
    LatticeVariant.FP128: 43,
    LatticeVariant.FP64: 22,
    LatticeVariant.PASTA_Q64: 85,
    LatticeVariant.PASTA_SIS: 85,
    LatticeVariant.PASTA: 85,
}

# Prover commitment work in native 64-bit word multiplications, for the commitments of one step.
#
# Pedersen over Pasta: a size-n multi-scalar multiplication with 255-bit scalars by Pippenger
# costs about 255/log2(n) mixed point additions per point, so the cost per coefficient falls
# as 1/step rank. The constant is measured (PEDERSEN_FUSE_SECONDS below). Ragu's fuse of its
# production step at step rank 13 commits the step's own circuit and the Standard profile's
# circuits with their four stage polynomials, PEDERSEN_FUSE_COMMITMENTS commitments of 2^13
# coefficients. The earlier estimate, 11 field multiplications of 32 word multiplications per
# addition, gave 6,900 word multiplications a coefficient at step rank 13.
#
# Ajtai over R_q = Z_q[X]/(X^d + 1) by NTT, with the accumulation matrix shaped as Akita's
# catalog shapes its own: a module of `rank` rows over a ring of degree d, 512 or 1024 (the
# catalog's accumulation matrix is rank one at degree 512 at the 2^14 geometry and 1024 above
# it, its bound certified on the coefficient ℓ∞ route). Per digit: `step rank` pointwise ring
# products and log2(d)/2 butterflies for the digit's share of the transform, each a
# multiplication at the modulus width: 32 word multiplications at 255 bits, 8 at 128, 2 at 64
# (Goldilocks's reduction is cheaper still, taken as 1.5). The rank and degree are the
# cheapest that Akita's ℓ∞ estimator certifies at the floor for the configuration's bound and width,
# accumulation_matrix below, from the estimator's tables at the catalog's bound ladder
# (estimates/linf-accumulation-widths.tsv, written by scripts/linf-accumulation-widths.py;
# REGENERATING.md). The variant over Pasta with commitments
# modulo 2^64 - 59 and the Goldilocks variants read the 64-bit modulus's
# table, which the Goldilocks table coincides with. The Euclidean route of the zero-knowledge
# note's §5.5, 143, 284 and 567 scalar rows at the 2^27 bound, stays as ROWS for the note's
# own figures.
WORD_MULTS = {
    LatticeVariant.FP128: 8,
    LatticeVariant.FP64: 1.5,
    LatticeVariant.PASTA_SIS: 32,
    LatticeVariant.PASTA_Q64: 2,
    LatticeVariant.PASTA: 32,
}
ROWS = {
    LatticeVariant.FP128: 284,
    LatticeVariant.FP64: 567,
    LatticeVariant.PASTA_Q64: 567,
    LatticeVariant.PASTA_SIS: 143,
    LatticeVariant.PASTA: 143,
}
MODULUS = {
    LatticeVariant.FP128: Modulus.Q128,
    LatticeVariant.FP64: Modulus.Q64,
    LatticeVariant.PASTA_Q64: Modulus.Q64,
    LatticeVariant.PASTA_SIS: Modulus.PALLAS,
    LatticeVariant.PASTA: Modulus.PALLAS,
}
ACCUMULATION_DEGREES = (512, 1024)
ACCUMULATION_MAX_MODULE_RANK = 6
# Akita's commitment at the 64-bit modulus, measured. The modulus 2^64 - 59 has no large
# power-of-two roots of unity, so Akita computes a matrix-vector product over several small
# primes with vector instructions and recombines. Its own benchmark of that, `ntt_matvec`,
# was run for LayerZero-Labs/akita at 60b82bc on one core of an Apple M4 Max on 2026-12-01
# (scripts/patches/akita/0006-*, which adds the narrow digits at this modulus):
#     cargo bench -p akita-cpu-backend --bench ntt_matvec -- 'ntt_matvec_q64/small_digits'
#     cargo bench -p akita-cpu-backend --bench ntt_matvec -- \
#         'ntt_matvec_q64/rank_ring_dim/w128/i16_l16_base/d(512|1024)_r[12]_'
# The entries are microseconds for a matrix of AKITA_MATVEC_COLUMNS ring elements, by
# (ring degree, module rank). "narrow" is digits of up to 8 bits by the exact i16 kernel told
# their bound: 1-bit, 3-bit, and 8-bit digits take the same time to within 1%, and the
# kernel for pre-decomposed digit planes is about 30% slower at this modulus. "sixteen" is
# 16-bit digits. A wider coordinate, a mask's, is priced as limbs of 16 bits, a pass each. A
# module rank beyond 2 is extrapolated linearly, which the two measured ranks fit.
AKITA_MATVEC_COLUMNS = 128
AKITA_MATVEC_US = {
    "narrow": {(512, 1): 122.69, (1024, 1): 269.00, (512, 2): 158.47, (1024, 2): 342.27},
    "sixteen": {(512, 1): 133.57, (1024, 1): 292.09, (512, 2): 184.66, (1024, 2): 411.46},
}
NARROW_DIGIT_BITS = 8
MATVEC_LIMB_BITS = 16
assert {d for table in AKITA_MATVEC_US.values() for d, _ in table} == set(ACCUMULATION_DEGREES)


def q64_commit_ns(degree, module_rank, digit_bits=NARROW_DIGIT_BITS):
    """Nanoseconds to commit one digit or coordinate of `digit_bits` bits at the 64-bit
    modulus, from Akita's measured matrix-vector product."""
    table = AKITA_MATVEC_US["narrow" if digit_bits <= NARROW_DIGIT_BITS else "sixteen"]
    one, two = table[(degree, 1)], table[(degree, 2)]
    microseconds = one + (module_rank - 1) * (two - one)
    limbs = max(1, ceil_div(digit_bits, MATVEC_LIMB_BITS))
    return limbs * microseconds * 1000 / (AKITA_MATVEC_COLUMNS * degree)


def commit_word_mults(variant, cost, module_rank, degree, digit_bits=NARROW_DIGIT_BITS):
    """Word multiplications to commit one digit under an accumulation matrix: measured at the
    64-bit modulus (q64_commit_ns, at the page's rate), and elsewhere the count, `cost` field
    multiplications at the modulus's width."""
    if MODULUS[variant] == Modulus.Q64:
        return q64_commit_ns(degree, module_rank, digit_bits) * WORD_MULTS_PER_MS / 1e6
    return cost * WORD_MULTS[variant]


LINF_SOURCES = {}  # (modulus, floor) -> the files its rows came from


def load_linf_widths():
    """{(modulus, floor): {(degree, rank): [(bound, width), ...]}}: the largest width in ring
    elements that the ℓ∞ estimator certifies at each bound of the ladder, in bound order."""
    table = {}
    LINF_SOURCES.clear()
    # The 170-bit floor's table is in two files. The 64-bit and 128-bit moduli's rows
    # are the estimator's own, from the tables regenerated at 170 bits. The estimator has not
    # been run for the Pallas modulus at that floor, so its rows are derived from the 147-bit
    # ones by scripts/derive-linf-widths.py, whose rule gave the other two moduli's widths at
    # the level to a median error under 0.02 in log2 of the width.
    for name in (
        "linf-accumulation-widths.tsv",
        "linf-accumulation-widths-170.tsv",
        "linf-accumulation-widths-derived.tsv",
    ):
        with (HERE / "estimates" / name).open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                cells = table.setdefault((Modulus(r["modulus"]), int(r["floor"])), {})
                LINF_SOURCES.setdefault((Modulus(r["modulus"]), int(r["floor"])), set()).add(name)
                cells.setdefault((int(r["d"]), int(r["rank"])), []).append(
                    (int(r["bound"]), int(r["max_width"]))
                )
    for cells in table.values():
        for ladder in cells.values():
            ladder.sort()
    return table


LINF_WIDTHS = load_linf_widths()


@functools.lru_cache(maxsize=None)
def accumulation_matrix(variant, floor, log_beta, log_n):
    """The cheapest accumulation matrix that Akita's ℓ∞ estimator certifies at `floor` as
    binding at the coefficient bound 2^log_beta for vectors of 2^log_n digits: its field
    multiplications a digit, rank + log2(d)/2, its rank, its degree, and the ladder bound it is
    certified at, the first at or above the bound."""
    cells = LINF_WIDTHS[(MODULUS[variant], floor)]
    best = None
    for d in ACCUMULATION_DEGREES:
        width = 2**log_n / d
        for module_rank in range(1, ACCUMULATION_MAX_MODULE_RANK + 1):
            bound, certified = next(
                ((b, w) for b, w in cells[(d, module_rank)] if b >= 2**log_beta), (None, 0)
            )
            if bound is None:
                raise ValueError(f"a bound of 2^{log_beta:.1f} is beyond the estimator's ladder")
            if certified >= width:
                cost = module_rank + math.log2(d) / 2
                if best is None or cost < best[0]:
                    best = (cost, module_rank, d, bound)
                break
    if best is None:
        raise ValueError(
            f"no accumulation matrix of rank up to {ACCUMULATION_MAX_MODULE_RANK}: {variant.value}"
        )
    return best


# The accumulator memory measure: what the prover holds between fuses, in bytes. For the
# lattice configurations it is the folded digit vector, the accumulator's coefficients (the batch
# group's circuits × 2^(step rank) and the stage groups' values, accumulator_coefficients below) in
# digits, each digit stored at the width of its accumulator's norm bound. The certified l2 bound at
# the handoff is about 2^19 (zk-fiat-shamir-with-aborts.md's ledger), which bounds every entry, so
# 20 bits and a sign. Each fold multiplies the entries by up to 40, so a level below the top
# needs five bits fewer. The measure is of the top level. The sum-checks expand a digit to an
# element of the commitment field on the fly (8 bytes at 64 bits, 16 at 128, 32 at Pasta's
# modulus), which is not storage. Pedersen's
# is the uncompressed proof, every committed polynomial's 2^(step rank) Pasta coefficients (26.5 MB
# measured at step rank 13 against the 24.9 MB counted). The hash-based configurations under ARC
# hold the accumulator's codeword, the witness over the rate in the field's elements, and its Merkle
# tree; under their own recursion only the previous proof. BitZ and the 𝔽₂ family hold the
# packed codeword with a tree of 256-byte leaves, and the Flock-Akita configuration the packed
# bits.
PACKED_DIGIT_BITS = 1 + 20  # a sign and the handoff accumulator's bound of about 2^19 per entry


def accumulator_bytes(variant, coefficients, digits=None):
    digits = DIGITS[variant] if digits is None else digits
    return coefficients * digits * PACKED_DIGIT_BITS / 8


# The zero-knowledge option masks the accumulator witness by rejection sampling at the user's
# fold (zk-fiat-shamir-with-aborts.md §5): the one accumulator that fold produces is several
# times longer, nine slices a coordinate at the note's parameters, and the accumulation matrix
# must be binding at the masked bound, since the note's extraction argument needs it there and
# every accumulator is committed under it; where that bound and the configuration's width ask for
# it, the ℓ∞ estimator gives the masked matrix a rank or a degree above the unmasked one's
# (accumulation_matrix). Akita's internal fold levels and its terminal commit the final
# accumulator's ordinary witness under their own matrices, whose bounds the mask does not
# change, so the opening proof is nearly unaffected: the accumulation matrix's larger images
# enter the first level only as lower-order auxiliary digits. The length stays at the
# zero-knowledge layer: the aggregator's first fold on a masked accumulator range-checks its
# digit slices and folds them back to the ordinary length with its other inputs, as every
# lattice fold decomposes and folds, so the merges above and the decider's opening see witnesses
# of the usual size. The merge priced here is one at the zero-knowledge layer, the costlier
# kind: each of its two sum-checks gains three rounds (log2 of the length factor) of three
# elements. Merges above that layer pay the masked matrix's rate only.
#
# The mask and the bounds follow the note's §5.1 to §5.3 at each configuration's own accumulator,
# its coefficients (accumulator_coefficients) in digits; MASK_LOG_N = 22 is the note's N, for the
# note's own figures. The digits are at most DIGIT_MAX in size, balanced base 8 for the Akita
# variants and for Kishu's integer-word digits (its bit positions are smaller, so its bound is
# conservative), so ‖s‖₂ ≤ DIGIT_MAX √N; a challenge of ℓ1 norm MASK_CHALLENGE_L1
# gives ‖cs‖₂ ≤ that times ‖s‖₂; the Gaussian mask has width σ = MASK_ALPHA ‖cs‖₂; and the
# accepted response's coordinates are at most MASK_TAIL σ, which sets the bits a coordinate is
# stored in and the base-8 slices it is handed over as. The relaxed opening that extraction
# yields needs the matrix binding at 2 · ‖c − c'‖₁ · 2 · ‖z‖, with ‖c − c'‖₁ at most twice the
# challenge's norm (§5.2): on the coefficient ℓ∞ route that is EXTRACTION_SLACK · ‖z‖∞, where
# ‖z‖∞ is the response's MASK_TAIL σ under the mask, and without it a fold's output, the two
# children at the challenge's weight and the step's own digits. The page's α = 48 with
# weight-20 ternary challenges in the accumulation matrix's ring, 2^138 challenges in degree
# 512, is the page's choice: the zero-knowledge section's sweep shows that the matrix does
# not move across its widths, so the width trades attempts against the coordinates' bits and
# slices, which the transaction measure does not price; the note's §5.6 prices the
# alternatives. The note's own Euclidean route (masked_log_beta, mask_rank), where the rank
# grows as the square of the bound's log against the unmasked 2^27, stays for its figures.
MASK_ALPHA = 48
MASK_CHALLENGE_L1 = 20
MASK_TAIL = 7  # the prover rejects a response with a coordinate beyond this many σ


def mask_tail_cut(log_n, tail=MASK_TAIL):
    """The chance that a response of 2^log_n Gaussian coordinates has one beyond `tail` σ, which
    the prover rejects. The test is on the response alone, so an accepted response's
    distribution stays independent of the witness."""
    return -math.expm1(2**log_n * math.log1p(-math.erfc(tail / math.sqrt(2))))


MASK_LOG_N = 22
DIGIT_MAX = {v: 4 for v in DIGITS} | {LatticeVariant.KISHU: 4}
EXTRACTION_SLACK = 2 * (2 * MASK_CHALLENGE_L1) * 2
CHALLENGE_DEGREE = 512  # the ring degree that the challenge set's size is counted in


def challenge_space_bits(weight, degree=CHALLENGE_DEGREE):
    """log2 of the number of ternary challenges of the weight in the ring degree."""
    return math.log2(math.comb(degree, weight)) + weight


def challenge_l1(floor):
    """The fold challenge's ℓ1 norm at a floor: the catalog's weight, MASK_CHALLENGE_L1, whose
    2^138 challenges the 128- and 147-bit plans keep, and at the 170-bit floor the least
    weight whose challenge set has 2^170 members, since a fold's knowledge error is the
    reciprocal of the set's size."""
    if floor != LEVEL3_FLOOR:
        return MASK_CHALLENGE_L1
    return next(
        w for w in range(MASK_CHALLENGE_L1, CHALLENGE_DEGREE) if challenge_space_bits(w) >= floor
    )


def log_s2(log_n, digit_max=4):
    """Log of the ℓ2 norm of 2^log_n digits of size at most digit_max."""
    return math.log2(digit_max) + log_n / 2


def mask_log_sigma(alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1, log_n=MASK_LOG_N, digit_max=4):
    return math.log2(alpha) + math.log2(c_l1) + log_s2(log_n, digit_max)


def masked_log_beta_inf(alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1, log_n=MASK_LOG_N, digit_max=4):
    """Log of the coefficient ℓ∞ bound the masked accumulation matrix must be binding at."""
    return (
        math.log2(EXTRACTION_SLACK)
        + math.log2(MASK_TAIL)
        + mask_log_sigma(alpha, c_l1, log_n, digit_max)
    )


def masked_log_beta_inf_l2(log_l2, alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1):
    """As masked_log_beta_inf, from the log of the vector's exact ℓ2 norm in place of
    DIGIT_MAX √N, for a vector of mixed digit widths."""
    return (
        math.log2(EXTRACTION_SLACK)
        + math.log2(MASK_TAIL)
        + math.log2(alpha)
        + math.log2(c_l1)
        + log_l2
    )


def unmasked_log_beta_inf(c_l1=MASK_CHALLENGE_L1, digit_max=4):
    """Log of the coefficient ℓ∞ bound the unmasked accumulation matrix must be binding at."""
    return math.log2(EXTRACTION_SLACK) + math.log2((2 * c_l1 + 1) * digit_max)


def mask_coordinate_bits(alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1, log_n=MASK_LOG_N, digit_max=4):
    """Bits of a masked coordinate stored compactly, its width MASK_TAIL σ."""
    return math.ceil(math.log2(MASK_TAIL) + mask_log_sigma(alpha, c_l1, log_n, digit_max))


def mask_length(alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1, log_n=MASK_LOG_N, digit_max=4):
    """Base-8 slices per masked coordinate."""
    return ceil_div(mask_coordinate_bits(alpha, c_l1, log_n, digit_max), 3)


def mask_sumcheck_atoms(slices):
    """The zk-layer merge's extra sum-check elements: three rounds of three in each of the
    fold's two sum-checks, for six to eleven slices a coordinate."""
    rounds = round(math.log2(slices))
    assert rounds == 3, slices
    return 2 * rounds * 3


# The zero-knowledge note's own example, N = 2^22 base-8 digits with ‖s‖₂ ≤ 2^13, on the
# Euclidean route of its §5.2, where the rank grows as the square of the bound's log against
# the unmasked 2^27.
MASK_LOG_S = log_s2(MASK_LOG_N)
MASK_UNMASKED_LOG_BETA = 27


def masked_log_beta(alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1, log_n=MASK_LOG_N):
    """Log of the note's Euclidean masked bound for a mask over 2^log_n digits at the note's
    σ, since ‖z‖₂ ≈ 2σ√N (its §5.3)."""
    log_z = 1 + mask_log_sigma(alpha, c_l1) + log_n / 2
    return 1 + math.log2(2 * c_l1) + 1 + log_z


def mask_rank(alpha=MASK_ALPHA, c_l1=MASK_CHALLENGE_L1, log_n=MASK_LOG_N):
    """The note's masked rows over its unmasked, the square of the bounds' log ratio (§5.2)."""
    return (masked_log_beta(alpha, c_l1, log_n) / MASK_UNMASKED_LOG_BETA) ** 2


MASK_RANK = mask_rank()
MASK_LENGTH = mask_length()
MASK_SUMCHECK_ATOMS = mask_sumcheck_atoms(MASK_LENGTH)
MASK_COORDINATE_BITS = mask_coordinate_bits()


# The peak fuse memory measure: what a fuse holds at its peak, in bytes. For the lattice
# configurations it is the two children's accumulators, with the output overwriting one of them as
# the linear combination is computed; the fold's second-round sum-check table, half the
# accumulator's digits as checking-field elements, since the first round can stream over the packed
# digits; and under zero knowledge the mask, the accumulator's digits at the configuration's
# coordinate width (mask_coordinate_bits) each. The new step's witness and the commitment's working
# set are small beside these. The other configurations hold two accumulators (the default below the
# points).
def peak_fuse_bytes(accumulator_bytes_, digits, table_element_bytes, zk, mask_bits):
    table = digits / 2 * table_element_bytes
    mask = digits * mask_bits / 8 if zk else 0
    return 2 * accumulator_bytes_ + table + mask


def ajtai_per_coefficient(
    variant,
    zk=False,
    floor=DEFAULT_FLOOR,
    alpha=MASK_ALPHA,
    log_n=MASK_LOG_N,
    digit_max=4,
    mask=False,
):
    """Word multiplications to commit one coefficient's digits under the accumulation matrix
    that the floor's ℓ∞ table certifies for a vector of 2^log_n digits at the bound in force:
    the masked bound at α under zero knowledge, the fold's otherwise. With `mask`, what is
    committed is the mask itself, a coordinate at its own width in place of each digit."""
    assert zk or not mask
    # The floor's challenge weight enters the bound through the mask's width, or the fold's
    # output, and again through the extraction slack, which is proportional to it.
    c_l1 = challenge_l1(floor)
    log_beta = (
        masked_log_beta_inf(alpha, c_l1, log_n, digit_max)
        if zk
        else unmasked_log_beta_inf(c_l1, digit_max)
    ) + math.log2(c_l1 / MASK_CHALLENGE_L1)
    cost, module_rank, degree, _ = accumulation_matrix(variant, floor, log_beta, log_n)
    bits = mask_coordinate_bits(alpha, c_l1, log_n, digit_max) if mask else NARROW_DIGIT_BITS
    return DIGITS[variant] * commit_word_mults(variant, cost, module_rank, degree, bits)


# The revisions that the model's facts about Ragu and Tachyon are read from. Tachyon pins
# Ragu at this revision. The prose cites them through figures, and its links are checked
# against them (`check_revision_links`), so a re-pin changes them here.
RAGU_REVISION = "7914b3b86037e1fb0795a3ffd0cbf9198c2ade92"
TACHYON_REVISION = "b482fbf32fb9e3329754674460647dd921561fcc"
# Ragu's fuse of its nontrivial Merge2 step at the wallet rank, measured on 2026-12-01 at
# RAGU_REVISION: `cargo bench -p ragu_pcd --features multicore --bench criterion_fuse`, one
# worker, the accelerated backend, on one core of an Apple M4 Max, the mean of two runs
# (1.106 s and 1.100 s; the reference backend 1.160 s and 1.127 s). Udon's AArch64 assembly
# is on, as it is by default at that revision. PEDERSEN_FUSE_SECONDS_BEFORE is the figure the
# model had, measured on 2026-11-14 at 8109a41c without the assembly.
PEDERSEN_FUSE_SECONDS = 1.10
PEDERSEN_FUSE_SECONDS_BEFORE = 1.46
PEDERSEN_FUSE_COMMITMENTS = 98  # the step's circuit, the Standard profile's 93, and four stages
PEDERSEN_FUSE_STEP_RANK = 13


def pedersen_per_coefficient(step_rank):
    per_coefficient_measured = (
        PEDERSEN_FUSE_SECONDS
        * 1000
        * WORD_MULTS_PER_MS
        / (PEDERSEN_FUSE_COMMITMENTS * 2**PEDERSEN_FUSE_STEP_RANK)
    )
    return per_coefficient_measured * PEDERSEN_FUSE_STEP_RANK / step_rank


# The user's masking fold, for the page's transaction measure: the expected rejection-sampling
# attempts, exp(12/α + 1/(2α²)), each a commitment of a mask of N coordinates under the masked
# accumulation matrix and N Gaussian samples; N is the accumulator's digits, its coefficients
# (accumulator_coefficients) in digits (zk-fiat-shamir-with-aborts.md §5.4). The handoff's
# merge is added at the point (handoff_merge_cost, handoff_merge_digits): under the note's §5.8
# deferral the user's merge checks the challenge derivation, the commitment identity and the
# claim fold, and the aggregator's first fold does the decomposition and the range and norm
# proofs. A bare leaf handed over without a fuse (LEAF_HANDOFF) masks its own 2^(step rank) digits
# instead, the configuration's fold_leaf. §5.8 also moves the attempts off the device's critical
# path, so this is total work, not latency.
#
# The page's sampler is a rounded continuous Gaussian at MASK_SAMPLE_NS a coordinate, measured
# with scripts/sampler-bench.c on one core of an Apple M4 Max on mains (2026-11-20, the median
# of three runs of 32 × 2^22 coordinates at σ = 2^22.9): AES-128-CTR randomness through
# CommonCrypto on the AES instructions, two 53-bit uniforms per Box–Muller pair in doubles,
# Sheppard's correction, the scaling, the tail check |x| ≤ 14σ and the rounding;
# MASK_SAMPLE_RNG_NS of it is the randomness. With ChaCha20 in plain C the same path is
# MASK_SAMPLE_CHACHA_NS, MASK_SAMPLE_CHACHA_RNG_NS of it the randomness. For comparison,
# Hülsing, Lange and Smeets' AVX Box-Muller sampler (PKC 2018, ePrint 2017/1025, Table 5.1)
# takes 27,672 cycles per 1,024 coordinates, 47,576 with its ChaCha20 randomness, on a 3.5 GHz
# Haswell. With Sheppard's correction σ = s − 1/(24s) the rounded Gaussian is a discrete
# Gaussian of parameter s to a Rényi divergence of order a of 1 + 73aN/(33177600 s^8) (Jeudy,
# ePrint 2026/2583, Theorem 3.1), negligible at this width, so the rejection-sampling argument
# carries over; what double precision cannot do is round exactly: a coordinate's absolute error
# is up to its size times 2^-53, so about 2 τσ 2^-53 of the coordinates lie within it of a
# half-integer, which is also the paper's §5.2 worst-case bound on the divergence per
# coordinate. Refining those few in higher precision makes the rounding exact. The exact
# alternative, Karney's method, is KARNEY_SAMPLE_WORD_MULTS, 300 ns a coordinate (Du, Fan and
# Wei measured Karney's RandomLib sampler at 2.1 to 3.5 million samples a second on an
# i7-8550U, arXiv 2008.03855 Table 1); the note's §5.4 quotes it as the alternative.
def mask_attempts(alpha=MASK_ALPHA, log_n=MASK_LOG_N):
    """The expected attempts at a mask for a response of 2^log_n coordinates: the rejection
    test's, at the Gaussian's width α times the norm, over the chance that the response passes
    the cut of its tail (mask_tail_cut)."""
    return math.exp(12 / alpha + 1 / (2 * alpha**2)) / (1 - mask_tail_cut(log_n))


MASK_ATTEMPTS = mask_attempts()
MASK_SAMPLE_NS = 7.1
MASK_SAMPLE_RNG_NS = 1.5
MASK_SAMPLE_CHACHA_NS = 14.0
MASK_SAMPLE_CHACHA_RNG_NS = 7.7
MASK_SAMPLE_WORD_MULTS = round(MASK_SAMPLE_NS * 3)  # at 3 word multiplications a nanosecond
KARNEY_SAMPLE_WORD_MULTS = 900


def mask_fold(variant, coefficients, floor):
    """The masking fold over `coefficients` of the variant: the masked vector's digits set
    its own σ and bound."""
    digits = DIGITS[variant] * coefficients
    per_digit = (
        ajtai_per_coefficient(variant, True, floor, log_n=math.log2(digits), mask=True)
        / DIGITS[variant]
    )
    return mask_attempts(log_n=math.log2(digits)) * digits * (per_digit + MASK_SAMPLE_WORD_MULTS)


# Akita's opening prover by the opened polynomial's shape, measured
# (estimates/akita-bounded-opening.tsv, by scripts/akita-bounded-opening.sh): the time to prove
# an evaluation of one committed polynomial, on one thread, by the field, the balanced base-8
# digits a coefficient (its digit planes), and the length. The rows read are those of a
# polynomial filled uniformly over its range, which every shape has; the fill does not change the
# time (opening_fill_does_not_matter).
with (HERE / "estimates" / "akita-bounded-opening.tsv").open() as f:
    AKITA_OPENING_ROWS = list(csv.DictReader(f, delimiter="\t"))
AKITA_OPENING_TABLE = {}
for _r in AKITA_OPENING_ROWS:
    if _r["fill"] == "uniform":
        _field = _r["preset"].split("_")[0]
        AKITA_OPENING_TABLE.setdefault(_field, {}).setdefault(int(_r["digits"]), {})[
            int(_r["log2_coefficients"])
        ] = float(_r["prove_ms"])


def akita_opening_ms(field, planes, log_n):
    """Akita's opening of a polynomial of 2^log_n coefficients of `planes` digits each over
    `field` ("fp64" or "fp128"), in milliseconds on one thread, interpolated between measured
    shapes: linearly in the number of coefficients between the two measured lengths that
    bracket it, and linearly in the planes between the two measured plane counts that bracket
    them. None outside the measured shapes, in either direction: the model does not
    extrapolate."""
    table = AKITA_OPENING_TABLE[field]

    def at_planes(digits):
        by_log = table[digits]
        low, high = math.floor(log_n), math.ceil(log_n)
        if low not in by_log or high not in by_log:
            return None
        if low == high:
            return by_log[low]
        share = (2**log_n - 2**low) / (2**high - 2**low)
        return by_log[low] + share * (by_log[high] - by_log[low])

    below = max((d for d in table if d <= planes), default=None)
    above = min((d for d in table if d >= planes), default=None)
    if below is None or above is None:
        return None
    low_ms, high_ms = at_planes(below), at_planes(above)
    if low_ms is None or high_ms is None:
        return None
    if below == above:
        return low_ms
    return low_ms + (planes - below) / (above - below) * (high_ms - low_ms)


# The lattice variants whose opening is measured, each with the field that its accumulator is
# committed over. Akita over Pasta has no modulus profile in Akita, so it has no measurement and
# its configurations carry no opening.
OPENING_FIELD = {
    LatticeVariant.KISHU: "fp64",
    LatticeVariant.FP64: "fp64",
    LatticeVariant.FP128: "fp128",
}


def opening_work(variant, coefficients, floor, zk, alpha=MASK_ALPHA):
    """The word multiplications of Akita's opening of a configuration's accumulator, which makes
    a transaction's proof succinct; None where the opened polynomial is outside the measured
    shapes. Without zero knowledge the accumulator itself is opened: for Kishu its digits, one
    digit plane each, and for Akita's own fields its coefficients at the dense preset's planes.
    With zero knowledge the masked accumulator is opened, the response of the masking fold: a
    coordinate for each of the accumulator's digits, at the mask's width in planes."""
    field = OPENING_FIELD[variant]
    digits = coefficients * (1 if variant == LatticeVariant.KISHU else DIGITS[variant])
    if zk:
        log_n = math.log2(digits)
        planes = mask_length(alpha, challenge_l1(floor), log_n, DIGIT_MAX[variant])
    elif variant == LatticeVariant.KISHU:
        log_n, planes = math.log2(coefficients), 1
    else:
        log_n, planes = math.log2(coefficients), DIGITS[variant]
    ms = akita_opening_ms(field, planes, log_n)
    return None if ms is None else round(ms * WORD_MULTS_PER_MS)


# The accumulation prover: the fold's two norm and range sum-checks run over the accumulator,
# its coefficients (accumulator_coefficients) in digits. A sum-check pass costs about five field
# multiplications per digit, from Kishu's measured Booleanity sum-check: 437.7 ms
# for 2^27 bits on one core, 9.8 word multiplications per 64-bit digit (BOOL_CHECK below). The
# page's accumulation prover measure adds that work to the merge's commitments for the lattice
# configurations, with the fold's own linear combination of the digit vectors, one multiplication
# per digit. The other configurations add nothing: Pedersen-IPA's fuse is measured whole and its
# native folding, the batching of about 95 polynomials and a 100-point linear combination, is about
# one percent of it; the hash-based configurations' ARC step hashes the new accumulator already; and
# the Flock-Akita configuration's measured opening includes its sum-checks.
ACCUMULATION_SUMCHECKS = 2
SUMCHECK_FIELD_MULTS_PER_DIGIT = 5
FOLD_FIELD_MULTS_PER_DIGIT = 1

# The sum-checks run in the checking field, which for Akita over Pasta with commitments over 𝔽_{2⁶⁴ − 59} is
# Pasta's field (pasta-proof-size.md §6.3: every sum-check message is an F_p value), not the
# 64-bit commitment modulus; Kishu's claims are in the 64-bit field itself (its Pasta values
# are held as digits), so it passes the commitment field's rate.
CLAIM_WORD_MULTS = {
    LatticeVariant.FP128: 8,
    LatticeVariant.FP64: 1.5,
    LatticeVariant.PASTA_SIS: 32,
    LatticeVariant.PASTA_Q64: 32,
    LatticeVariant.PASTA: 32,
}


def accumulation_sumchecks(variant, coefficients, digits=None, word_mults=None):
    """Word multiplications of the fold's sum-checks and linear combination over an
    accumulator of `coefficients` coefficients of `digits` digits each (the variant's, or one
    per bit), at the checking field's multiplication cost unless given."""
    digits = DIGITS[variant] if digits is None else digits
    word_mults = CLAIM_WORD_MULTS[variant] if word_mults is None else word_mults
    per_digit = ACCUMULATION_SUMCHECKS * SUMCHECK_FIELD_MULTS_PER_DIGIT + FOLD_FIELD_MULTS_PER_DIGIT
    return per_digit * word_mults * coefficients * digits


# Base-field atoms the merge circuit absorbs per compressed commitment (128 bytes).
# Kishu is not an Akita variant (VARIANTS lists those) but shares the tables where its claim
# field, the quadratic extension of the 64-bit field at 16 bytes an element, sets the figure.
ATOMS_PER_COMMITMENT = {
    LatticeVariant.FP128: 8,
    LatticeVariant.FP64: 16,
    LatticeVariant.PASTA_Q64: 6,
    LatticeVariant.PASTA_SIS: 4,
    LatticeVariant.PASTA: 4,
    LatticeVariant.KISHU: 8,
}
SUMCHECK_ATOMS = 120  # two range/norm sum-checks of about 20 rounds and 3 elements, per merge

# ---- Hashes in circuits --------------------------------------------------------------
# Every in-circuit hash on the page is one of two. The conventional hash is BLAKE3, at
# 14,900 gates per 64-byte compression in a lookup-free R1CS over Pasta or Goldilocks (the
# recovery-circuit note's count: 56 quarter-rounds at 262 gates plus the output XORs) and
# 200 word multiplications natively. The arithmetic hash is Poseidon 1.1 over the circuit's
# own field: 72 gates per absorbed atom for the Akita transcript (four elements per 288-gate
# Pasta permutation) and the per-variant figures in HASH_VARIANTS for the Merkle trees. The
# page's default is the conventional hash, for future-proofing; the option allows the
# arithmetic one, which is what Ragu's checked-in circuits and Tachyon use, so the
# Pedersen-IPA configurations exist only under that option. The 𝔽₂ family and BitZ hash with BLAKE3
# natively and appear under both. A point's `hashes` is the policy it was priced under, or
# HashPolicy.ANY.
HASH_POLICIES = (HashPolicy.BLAKE3, HashPolicy.BLAKE2S, HashPolicy.POSEIDON)
# The page's baseline among the conventional hashes, whose configurations the arithmetic-hash
# option adds Poseidon's to. BLAKE2s is priced beside it, as a comparison.
BASELINE_POLICY = HashPolicy.BLAKE3


def conventional_policy(policy):
    """The policy of the conventional hash that a hash policy's configurations are priced
    under: its own for BLAKE3 or BLAKE2s, and the baseline's under the arithmetic option."""
    return policy if policy in (HashPolicy.BLAKE3, HashPolicy.BLAKE2S) else BASELINE_POLICY


# The policies that the text's figures of the prime-field families are under. A hash-based
# variant, and an Akita variant whose merge is a prime-field circuit, also has configurations
# under BLAKE2s. Its compression there is Sapling's count in a circuit (BLAKE2S_GATES) and is
# estimated from BLAKE3's natively (BLAKE2S_NATIVE), so the text quotes none of them. Kishu counts a hash in digits, and its BLAKE2s is counted.
QUOTED_HASH_POLICIES = tuple(hp for hp in HASH_POLICIES if hp != HashPolicy.BLAKE2S)


BLAKE3_GATES = 14900
# A BLAKE2b compression in the same R1CS, an estimate scaled from BLAKE3's count and not a
# circuit's: its 96 G functions on 64-bit words at twice a quarter-round's 262 gates, and its
# finalization. That XORs three words into each output word, which is one gate a bit: for
# the three bits' sum S and the output bit z, (S - z)(S - z - 2) = 0. A compression within a message outputs all eight words, its
# chaining value. One that ends a message outputs the digest's words alone, six at 384 bits.
BLAKE2B_OUTPUT_WORDS = 8
BLAKE2B_384_OUTPUT_WORDS = 6
BLAKE2B_G_GATES = 12 * 8 * 2 * 262
BLAKE2B_GATES = BLAKE2B_G_GATES + 64 * BLAKE2B_OUTPUT_WORDS
BLAKE2B_384_GATES = BLAKE2B_G_GATES + 64 * BLAKE2B_384_OUTPUT_WORDS
BLAKE3_BLOCK = 64
# BLAKE2s is sequential: a compression for each BLAKE2S_BLOCK bytes, and at least one. Its
# personalization is in its parameter block, and takes no compression.
BLAKE2S_BLOCK = 64


def blake2s_compressions(bytes_, whole=True):
    """BLAKE2s compressions to absorb `bytes_`: whole ones for a whole message, and the
    quotient for a share of a larger one."""
    return max(1, ceil_div(bytes_, BLAKE2S_BLOCK)) if whole else bytes_ / BLAKE2S_BLOCK


# BLAKE3 as specified: a message is split into chunks of BLAKE3_CHUNK bytes, each a chain of
# compressions over its blocks, and the chunks' outputs are joined by a binary tree of parent
# compressions, one fewer than the chunks. The tree is binary, a parent compressing two
# outputs in one block, so the parents are one per chunk, a sixteenth more compressions than
# the blocks.
BLAKE3_CHUNK = 1024


def blake3_split(bytes_, whole=True):
    """The compressions of BLAKE3 over `bytes_`, as (chained, data). A chained one passes its
    output to the next block of its chunk as a chaining value. The last of each chunk and
    every parent give an output that is data: a message word of a parent, or the hash. For a
    whole message the counts are whole. For a share of a larger message (`whole` false) they
    are the share's quotients: a block every BLAKE3_BLOCK bytes, and a chunk's last block and
    a parent every BLAKE3_CHUNK."""
    if whole:
        blocks = max(1, ceil_div(bytes_, BLAKE3_BLOCK))
        chunks = max(1, ceil_div(bytes_, BLAKE3_CHUNK))
        return blocks - chunks, 2 * chunks - 1
    chunks = bytes_ / BLAKE3_CHUNK
    return bytes_ / BLAKE3_BLOCK - chunks, 2 * chunks


def blake3_compressions(bytes_, whole=True):
    """All of BLAKE3's compressions over `bytes_`, the parents included."""
    return sum(blake3_split(bytes_, whole))


# A transcript avoids the parents by a Merkle–Damgård chain at the application level, each
# link a keyed BLAKE3 call on one block: the key is the previous call's output and the message
# is the next BLAKE3_BLOCK bytes of transcript. Every call is BLAKE3 as specified, in its
# keyed mode, on a single block, so it is one compression, and the transcript takes exactly
# one compression a block. The key is the compression's chaining value, so each output but
# the last is consumed as one.


def transcript_split(bytes_, whole=True):
    """The BLAKE3 compressions of a transcript of `bytes_` in that chain, as (chained, data):
    one a block, the last one's output being data. A share of a larger transcript (`whole`
    false) is its quotient of blocks, all chained."""
    if not whole:
        return bytes_ / BLAKE3_BLOCK, 0
    return max(1, ceil_div(bytes_, BLAKE3_BLOCK)) - 1, 1


def transcript_compressions(bytes_, whole=True):
    """All the compressions of a transcript of `bytes_`."""
    return sum(transcript_split(bytes_, whole))


HASH_LABEL = {
    HashPolicy.BLAKE3: ", BLAKE3",
    HashPolicy.BLAKE2S: ", BLAKE2s",
    HashPolicy.POSEIDON: ", Poseidon",
    LEVEL3_BLAKE2S: ", BLAKE2s",
    LEVEL3_BLAKE2B: ", BLAKE2b-384",
    LEVEL3_SHA3_384: ", SHA3-384",
}

# The lattice merge circuit, estimated. Its stage polynomials are committed separately, as
# today's native stages are, and every step circuit's witness goes into one more group, since
# Akita opens a batch of polynomials at the cost of one. Gates: the transcript hashing at the
# policy's price, over the atoms that the merge absorbs (Poseidon) or over their bytes
# (BLAKE3); folding a child's 128-byte commitment image needs a modular reduction, taken as
# one gate per bit; the sum-check verifier's arithmetic is small.
STAGES = 5
HASH_GATES_PER_ATOM = 72
FOLD_GATES_PER_IMAGE = 1024
SUMCHECK_GATES = 400

# Each step circuit's polynomial carries its own evaluation claim: one checking-field element
# in the proof, one atom absorbed per merge, and a few gates to fold it. This is what makes
# a larger step rank, and so fewer circuits, cheaper for Akita. Under BLAKE3 the claim's hashing,
# about 3,700 gates for a 16-byte claim and 7,500 for a 32-byte one, can exceed what a small
# step rank's budget holds per circuit, and then no number of circuits suffices: the merge needs a
# larger step rank, or the claims aggregated before absorption, which is a design change.
CLAIM_BYTES = {
    LatticeVariant.FP128: 16,
    LatticeVariant.FP64: 16,
    LatticeVariant.PASTA_Q64: 32,
    LatticeVariant.PASTA_SIS: 32,
    LatticeVariant.PASTA: 32,
    LatticeVariant.KISHU: 16,
}
BITZ_CLAIM_BYTES = 16  # an element of BitZ's 128-bit binary field
CLAIM_GATES = 4

# The accumulator's length. Its K = STAGES + 1 groups are the fuse's stage polynomials and one
# batch of every step circuit's witness: one committed vector of circuits × 2^(step rank) coefficients,
# since the merge absorbs one image for the batch and the decider opens it at that length, with
# each circuit's claim an evaluation of its own slice. So the batch is about the merge's size
# at every step rank at which the merge needs more than one circuit. A stage polynomial is
# sparse. In Ragu the trace splits by wire position: a stage holds its values at the a and d
# wires of its reserved gates and is zero elsewhere, and bonding circuits enforce that the
# stages do not overlap. So a stage's zeros are structural and public, and what is committed
# and folded is its support. Ragu 8109a41c's native stages (each stage's values() under
# crates/ragu_pcd/src/internal/native/stages/) hold the counts below at the Standard profile.
# The preamble holds, for each of the two children, three values an entry of the header, the
# six online openings twice, a circuit id and the 39 unified wires; it alone depends on the
# header, taken at STAGE_HEADER entries, the largest the page offers. A lattice fuse's stages,
# an estimate, carry the same kinds of values, each a checking-field element: one coefficient
# where a coefficient is a checking-field element, two over Goldilocks, whose claims are in a
# quadratic extension, and the element's bits where the witness is bits (Kishu and the binary
# groups). Akita's grouped opening admits groups of different sizes: every group uses the fold
# level's opening method "though the groups' dimensions and points may differ" (the paper's
# §5), and its planner sizes groups separately. So the mask, the fold's sum-checks and the
# accumulator's memory run over accumulator_coefficients, the batch plus the stages' values,
# not K × 2^(step rank). The merge absorbs K images and folds K groups, and the opening bytes come
# from the planner's runs with K groups of 2^14 coefficients, which overstate the small stage
# groups.
STAGE_HEADER = 9
STAGE_VALUES = {
    "preamble": 2 * (3 * STAGE_HEADER + 2 * 6 + 1 + 39),
    "query": 172,
    "eval": 122,
    "inner_error": 90,
    "outer_error": 42,
}
assert len(STAGE_VALUES) == STAGES
STAGE_VALUES_TOTAL = sum(STAGE_VALUES.values())
STAGE_VALUE_COEFFICIENTS = {
    LatticeVariant.FP128: 1,
    LatticeVariant.FP64: 2,
    LatticeVariant.PASTA_Q64: 1,
    LatticeVariant.PASTA_SIS: 1,
    LatticeVariant.PASTA: 1,
    LatticeVariant.KISHU: None,  # a checking-field element as tribits, set below E_MULT_DIGITS
    LatticeVariant.FLOCK_AKITA: CLAIM_BYTES[LatticeVariant.FP128] * 8,
}


def accumulator_coefficients(variant, step_rank, circuits):
    """The accumulator's coefficients: the batch group's circuits × 2^(step rank) and the stage
    groups' values, each as the variant commits a checking-field element."""
    return circuits * 2**step_rank + STAGE_VALUES_TOTAL * STAGE_VALUE_COEFFICIENTS[variant]


def akita_atoms(variant, K, circuits, zk):
    return (
        SUMCHECK_ATOMS
        + K * ATOMS_PER_COMMITMENT[variant]
        + circuits
        + (MASK_SUMCHECK_ATOMS if zk else 0)
    )


# What the 170-bit floor changes in a lattice configuration's merge, beside its hash:
#   - The checking field has to be large enough for the sum-checks' error. A
#     challenge's error is a loss factor over the field's size, and the largest factor is the
#     ring-switch challenge's (LEVEL3_RING_SWITCH_LOSS), so the field needs some bits more
#     than the level's 170. The 128-bit field's and Goldilocks's quadratic extension's 128 bits
#     are far short of it, so the 128-bit profile's claims move to its
#     quadratic extension and the 64-bit profiles' to the cubic one. Pasta's field already
#     serves.
#   - A commitment's image is compressed by a chain of three maps where the 128- and 147-bit
#     plans have two, to the same 128 bytes. The shipped chain's maps output 2,048 and then
#     1,024 bits and stop at 147.34 and 153.17 bits (the paper's Appendix G). A map's
#     security depends on its output's bits and its input's width, so the level needs a
#     larger first output, and a 1,024-bit last output is secure only for a narrower input
#     than the first map's output; hence a map between. LEVEL3_COMPRESSION_CHAIN is that
#     chain, each map as (input bits, output bits, quantum bits) from Akita's own estimator
#     (scripts/compression-chain.sh). Its outputs are whole coefficients at a 128-bit or a
#     64-bit modulus. Its first two maps alone are a two-map chain to 144 bytes. A fourth
#     map to 120 bytes (LEVEL3_COMPRESSION_FOURTH, whole coefficients at 64 bits only) was
#     sized for a level of 165 bits and falls short of this one. The intermediate outputs
#     are not a power-of-two ring element, so those maps have rank above one over smaller
#     rings. The third map's witness in the opening, its input's bits for each image, is not
#     counted.
LEVEL3_COMPRESSION_CHAIN = ((65536, 2304, 171.72), (2304, 1152, 170.66), (1152, 1024, 173.58))
# The chain in Akita's planner (scripts/patches/akita/0003-*), for the 128-bit modulus: each
# map's module rank, its ring dimension, the largest input width in ring elements that the
# estimator's table regenerated at 170 bits certifies at that rank, and the width that an
# 8 KiB source needs (scripts/akita-170-pipeline.sh writes both to compression-cells.txt). The
# 64-bit and 32-bit moduli's cells are the same maps at twice and four times the dimension.
LEVEL3_COMPRESSION_CELLS = ((9, 2, 34183, 32768), (9, 1, 2349, 2304), (1, 8, 160, 144))
LEVEL3_COMPRESSION_FOURTH = (1024, 960, 165.36)
SHIPPED_COMPRESSION_CHAIN = ((65536, 2048, 147.34), (2048, 1024, 153.17))
LEVEL3_CLAIM_BYTES = {
    LatticeVariant.FP128: 32,
    LatticeVariant.FP64: 24,
    LatticeVariant.KISHU: 24,
}
# The numerator of the error of Kishu's claim reduction over a field E: at most (4m + 1)/|E|
# for m variables (kishu-soundness.md, Theorem B), with m at most 31 (its Lemma B3).
LEVEL3_CLAIM_NUMERATOR = 4 * 31 + 1
# Akita holds each Fiat-Shamir challenge to its own error, a loss factor over the field's size
# (its akita-params crate, transcript_grinding/plan.rs). The largest factor is the ring-switch
# challenge's: 2 d - 1 for an inner ring of dimension d, since a quotient-lift residual has
# degree below 2 d. The others are small: a sum-check round's degree, a point's number of
# coordinates, a batch's number of claims. The dimensions are the largest dA among the
# policies of the level's planned catalog, for the 64-bit and the 128-bit modulus.
LEVEL3_INNER_RING_DIMENSION = {Modulus.Q64: 2048, Modulus.Q128: 1024}
LEVEL3_RING_SWITCH_LOSS = {k: 2 * d - 1 for k, d in LEVEL3_INNER_RING_DIMENSION.items()}
# A chained or sponge transcript hash with a state of c bits is provable for work T while the
# proofs' lost term, about T^2/2^c, is within the level's T/2^170: up to 2^(c - 170) work, and
# at every work up to the level's when c is twice the level. BLAKE3's chaining value is 256
# bits and SHA3-384's capacity 768. A Merkle tree's binding at the level needs the same of a
# digest: a collision search of work T succeeds with about T^2/2^n for n bits of output.
BLAKE2S_STATE_BITS = 256
SHA3_384_CAPACITY_BITS = 768
IMAGE_BYTES = 128


def level3(hp):
    return hp in LEVEL3_POLICIES


def claim_bytes(variant, hp):
    """A claim's bytes for `variant` under hash policy `hp`, which says whether the configuration is
    at the 170-bit floor."""
    return (
        LEVEL3_CLAIM_BYTES.get(variant, CLAIM_BYTES[variant])
        if level3(hp)
        else CLAIM_BYTES[variant]
    )


def claim_field_label(variant, hp):
    """The part of a lattice configuration's label that names its checking field."""
    if CLAIM_BYTES[variant] == 32:
        return ", Pasta's field as the checking field"
    return f", a {8 * claim_bytes(variant, hp)}‑bit checking field"


def image_bytes(hp):
    """A compressed commitment image's bytes under policy `hp`: the same at every level, the
    170-bit one reaching it by a third map (LEVEL3_COMPRESSION_CHAIN)."""
    assert hp in (*HASH_POLICIES, *LEVEL3_POLICIES)
    return IMAGE_BYTES


def fold_gates_per_image(hp):
    """Gates, or digits, to reduce one child image in the fold: one a bit."""
    return FOLD_GATES_PER_IMAGE * image_bytes(hp) // IMAGE_BYTES


def conventional_hash_gates(bytes_, hp):
    """Prime-field gates to hash a transcript of `bytes_` with the configuration's conventional
    hash: the keyed BLAKE3 chain, or where TRANSCRIPT_HASH says so SHA3-384's sponge, a Keccak
    permutation for each SHA3_384_RATE bytes with its padding byte. The 170-bit floor offers both
    (the user, 2026-11-26). No attack on a 256-bit transcript hash is known at the level, but the
    security proofs for Fiat–Shamir over a chained or sponge hash lose a term of about
    T^2/2^c for work T and a state of c bits, so with BLAKE3 the level is not provable, and
    with SHA3-384 it is. The level allows work T a success probability of T/2^170, and at
    c = 256 the lost term is above that beyond 2^91 work."""
    return {
        TranscriptHash.BLAKE3: lambda: transcript_compressions(bytes_) * BLAKE3_GATES,
        TranscriptHash.BLAKE2S: lambda: blake2s_compressions(bytes_) * BLAKE2S_GATES,
        TranscriptHash.BLAKE2B_384: lambda: (
            (blake2b_compressions(bytes_) - 1) * BLAKE2B_GATES + BLAKE2B_384_GATES
        ),
        TranscriptHash.SHA3_384: lambda: (
            sha3_384_permutations(bytes_) * HASH_UNITS[ApplicationHash.KECCAK][HashUnit.GATES]
        ),
    }[TRANSCRIPT_HASH[hp]]()


def blake2b_compressions(bytes_, whole=True):
    """BLAKE2b compressions to absorb `bytes_`: whole ones for a whole transcript, whose last
    block is flagged and not padded out, and the quotient for a share of a larger one."""
    return max(1, ceil_div(bytes_, BLAKE2B_BLOCK)) if whole else bytes_ / BLAKE2B_BLOCK


def sha3_384_permutations(bytes_, whole=True):
    """Keccak permutations for SHA3-384 to absorb `bytes_`: whole ones with the padding byte
    for a whole transcript, the quotient for a share of a larger one."""
    return ceil_div(bytes_ + 1, SHA3_384_RATE) if whole else bytes_ / SHA3_384_RATE


def akita_absorbed_bytes(variant, K, circuits, zk, hp=HashPolicy.BLAKE3):
    """The bytes the merge absorbs: the sum-check elements and the claims at the claim
    field's width, and the K commitment images."""
    return (SUMCHECK_ATOMS + circuits + (MASK_SUMCHECK_ATOMS if zk else 0)) * claim_bytes(
        variant, hp
    ) + K * image_bytes(hp)


def akita_hash_gates(variant, K, circuits, zk, hp):
    if hp == HashPolicy.POSEIDON:
        return HASH_GATES_PER_ATOM * akita_atoms(variant, K, circuits, zk)
    return conventional_hash_gates(akita_absorbed_bytes(variant, K, circuits, zk, hp), hp)


def circuit_slope(cost):
    """What one more circuit adds to a merge whose cost is `cost(circuits)`: the slope over
    BLAKE3_BLOCK circuits from 2 * BLAKE3_BLOCK + 1. Over that span the circuits' claims fill
    whole hash blocks at any claim width, and the count stays between two powers of two, so
    the slope holds neither a compression that one claim happened to start nor a round added
    to the merge's sum-check. A difference of two neighbouring counts could hold either, or
    come out zero."""
    lo = 2 * BLAKE3_BLOCK + 1
    slope = (cost(lo + BLAKE3_BLOCK) - cost(lo)) / BLAKE3_BLOCK
    assert slope > 0
    return slope


def akita_merge_gates(variant, K, circuits, zk, hp):
    return (
        akita_hash_gates(variant, K, circuits, zk, hp)
        + 2 * K * FOLD_GATES_PER_IMAGE * image_bytes(hp) // IMAGE_BYTES
        + SUMCHECK_GATES
        + CLAIM_GATES * circuits
    )


def akita_circuits(variant, K, step_rank, zk, hp):
    """The step circuits a merge needs at this step rank: the gate estimate, which grows with the
    circuit count through each circuit's claim, divided by the budget, at its fixed point;
    None where each circuit adds more gates than the budget holds, so that no count
    converges."""
    per_circuit = circuit_slope(lambda c: akita_merge_gates(variant, K, c, zk, hp))
    if per_circuit >= gate_budget(step_rank):
        return None
    circuits = 1
    for _ in range(2000):
        new = math.ceil(akita_merge_gates(variant, K, circuits, zk, hp) / gate_budget(step_rank))
        if new == circuits:
            return circuits
        circuits = new
    return circuits


LABEL = {
    Family.RAGU_PEDERSEN: "Ragu over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> (Pedersen-IPA)",
    Family.AKITA_FP128: "Akita over 𝔽<sub>2<sup>128</sup> − 2<sup>32</sup> + 22537</sub>",
    Family.AKITA_FP64: "Akita over 𝔽<sub>2<sup>64</sup> − 59</sub>",
    Family.AKITA_PASTA_Q64: "Akita over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> (commitments over 𝔽<sub>2<sup>64</sup> − 59</sub>)",
    Family.AKITA_PASTA_SIS: "Akita over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> (commitments over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> at SIS size)",
    Family.AKITA_PASTA: "Akita over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> (commitments over Pasta 𝔽<sub>q<sub>ℙ</sub></sub>)",
    Family.WHIR_PASTA_ARC: "WHIR over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> with ARC",
    Family.WHIR_GOLD_ARC: "WHIR over Goldilocks with ARC",
    Family.WHIR_PASTA_GOLD_ARC: "WHIR over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> (commitments over Goldilocks) with ARC",
    Family.PLONKY3_GOLD_ARC: "Plonky3 over Goldilocks (FRI commitments) with ARC",
    Family.FLOCK_ARC: "Flock over 𝔽<sub>2</sub> with ARC",
    Family.WHIR_PASTA_REC: "WHIR over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> with recursion",
    Family.WHIR_GOLD_REC: "WHIR over Goldilocks with recursion",
    Family.WHIR_PASTA_GOLD_REC: "WHIR over Pasta 𝔽<sub>q<sub>ℙ</sub></sub> (commitments over Goldilocks) with recursion",
    Family.PLONKY3_GOLD_REC: "Plonky3 over Goldilocks (FRI commitments) with recursion",
    Family.FLOCK_REC: "Flock over 𝔽<sub>2</sub> with recursion",
    Family.BITZ_ARC: "BitZ over ℤ with ARC",
    Family.BITZ_REC: "BitZ over ℤ with recursion",
    Family.KISHU_FP64_CONVENTIONAL: "Kishu over 𝔽<sub>2<sup>64</sup> − 59</sub>, conventional hashes (draft)",
    Family.KISHU_FP64_POSEIDON: "Kishu over 𝔽<sub>2<sup>64</sup> − 59</sub>, Poseidon hashes (draft)",
    Family.FLOCK_AKITA_Q128: "Flock-Akita experiment over 𝔽<sub>2</sub> (Akita commitments over 𝔽<sub>2<sup>128</sup> − 2<sup>32</sup> + 22537</sub>)",
    Family.HINOKI_PASTA: "Hinoki: BitZ with BEEP over Pasta 𝔽<sub>q<sub>ℙ</sub></sub>",
    Family.TANUKI: "Tanuki: Kishu's arithmetization over Hinoki's commitment (estimated)",
}

# The page's fonts lack the double-struck letters, so a browser takes each from whichever
# system font has it, and they come out at different sizes. A label names one font for them,
# which the page loads.
DOUBLE_STRUCK_FONT = "Noto Sans Math"
DOUBLE_STRUCK_SIZE = "110%"  # the font's capitals are a little small beside the page's
LABEL = {
    family: re.sub(
        "[𝔽ℤℙ]",
        lambda m: (
            f'<span style="font-family:{DOUBLE_STRUCK_FONT};font-size:{DOUBLE_STRUCK_SIZE}">{m.group(0)}</span>'
        ),
        label,
    )
    for family, label in LABEL.items()
}


# What a configuration's merge is counted in (its `gates` field), where that is not gates: the
# page's table and hover text name the unit.
MERGE_UNIT = {
    Family.KISHU_FP64_CONVENTIONAL: "digits",
    Family.KISHU_FP64_POSEIDON: "digits",
    Family.FLOCK_ARC: "ANDs",
    Family.FLOCK_AKITA_Q128: "ANDs",
    Family.FLOCK_REC: "ANDs",  # its witness bits are its AND gates, one committed bit each
    Family.BITZ_ARC: "bits",
    Family.BITZ_REC: "bits",
}


# The planner's smallest geometry, 2^14 coefficients. Below it the opening and the decider are
# taken at 2^14: both are lines fitted above it (the opening at the planner's rows there, the
# decider at the paper's 2^27 bits), and the decider's line would go negative fourteen
# doublings down, at the size of a one-compression leaf.
AKITA_MIN_LOG_LEN = 14


def akita_bytes(variant, K, log_len, floor=DEFAULT_FLOOR):
    """Opening bytes with K extra committed groups and a batched witness of 2^log_len
    coefficients, from the planner's rows at 2^14 and the per-doubling slope, at the floor's
    plan, and at 2^14 below it."""
    log_len = max(log_len, AKITA_MIN_LOG_LEN)
    xs, ys = AKITA_K, AKITA[floor][variant]
    if K >= xs[-1]:
        y = ys[-1] + (ys[-1] - ys[-2]) / (xs[-1] - xs[-2]) * (K - xs[-1])
    else:
        i = max(j for j in range(len(xs) - 1) if xs[j] <= K)
        t = (K - xs[i]) / (xs[i + 1] - xs[i])
        y = ys[i] + t * (ys[i + 1] - ys[i])
    return round(y + SLOPE[floor][variant] * (log_len - 14))


# ---- Decider work ----------------------------------------------------------------
# The decider's verification, in the same 64-bit word-multiplication equivalents as the
# prover, at 3e9 per second of one core. Pedersen-IPA: the two IPAs each need a multi-scalar
# multiplication of 2^(step rank) points, plus a scalar multiplication per folded commitment to
# combine the instance (about 255 doublings and additions of 11 field multiplications).
# Akita: the paper's single-thread measurements (Table 16, its rows for p128 and for
# p64 = 2^64 - 59, one thread, 2^27 bits): 4.2 ms at the 128-bit field and 3.9 ms at the
# 64-bit field, growing 0.45 and 0.35 ms per doubling of the
# witness (2^27 to 2^29 bits); the Pasta variants are taken at four times the 128-bit figure,
# the ratio of word multiplications per field multiplication, since the verifier's work is
# sum-check arithmetic in the checking field; the masked witness adds three rounds to each
# sum-check of about twenty. Hash-based: the WHIR verifier's hashes at the witness size, at
# the variant's native permutation cost, plus about a million for the arithmetic; FRI has
# 2.07 times the hashes. 𝔽₂: Flock's Ligerito verifier, 1.3 ms in the same table.
WORD_MULTS_PER_MS = 3e6
SCALAR_MULT_WORD_MULTS = 255 * 2 * 11 * 32
AKITA_VERIFY_MS = {
    LatticeVariant.FP128: (4.2, 0.45, 20),
    LatticeVariant.FP64: (3.9, 0.35, 21),
}


def akita_verify(variant, log_len, zk, module_rank_scale=1.0):
    base, slope, ref = AKITA_VERIFY_MS[
        LatticeVariant.FP64 if variant == LatticeVariant.FP64 else LatticeVariant.FP128
    ]
    ms = base + slope * (max(log_len, AKITA_MIN_LOG_LEN) - ref)
    if variant not in (LatticeVariant.FP128, LatticeVariant.FP64):
        ms *= 4
    # With zero knowledge the final accumulator is at the ordinary length, so the sum-checks
    # are unchanged; the masked rank arrives in module_rank_scale, composed by the caller.
    return round(ms * module_rank_scale * WORD_MULTS_PER_MS)


def pedersen_verify(step_rank, nat, nes):
    return round(
        2 * 2**step_rank * pedersen_per_coefficient(step_rank)
        + 2 * (nat + nes + 5) * SCALAR_MULT_WORD_MULTS
    )


# ---- Multiplication in a Boolean circuit ------------------------------------------------
# Counted in AND gates with XOR free, which is the garbled-circuit cost model and the cost of
# the Flock-style families' witnesses: a full adder is one AND, since the carry is
# b ⊕ ((a ⊕ b) ∧ (b ⊕ c)), so an m-bit addition or subtraction is about m.
# A BLAKE3 compression is its seven rounds of eight G functions. A G function has four
# addition statements, two of them of three words (a + b + m), so six additions of two 32-bit
# words, each of 31 carries, the carry out of the top bit being discarded: 10,416 AND gates,
# as Flock's own BLAKE3 circuit counts them (r1cs_hashes/blake3.rs in its prover crate, as
# vendored by the BitZ proof of concept). BLAKE2B_ANDS and BLAKE2S_ANDS count the same G
# function at their rounds and word sizes. Flock lays a batch out as one block of 2^m0
# committed bits per instance (its §4.1). Its BLAKE3 block is 2^14 (K_LOG there), of which
# 15,409 bits are used: the carries, two of a G function's words committed to keep the
# matrices sparse, and the inputs and outputs. So BLAKE3_ANDS_PADDED is a compression's share
# of a Flock witness. It is used where the count is Flock's witness or hypercube: the per-bit
# rate measured on Flock's BLAKE3 batches, the base matrix's sum-check rounds, and the hashes
# of the Flock-style merges. An application's count is the unpadded AND gates, the step doing
# the padding.
BLAKE2OR3_G_ADDITIONS = 6
BLAKE3_ANDS = 7 * 8 * BLAKE2OR3_G_ADDITIONS * 31
BLAKE3_ANDS_PADDED = 2**14


@functools.lru_cache(maxsize=None)
def mult_ands(n):
    """AND gates of an n-bit by n-bit integer multiplication, the cheapest at each width of:
    schoolbook, n² partial products and a reduction tree of about n² full adders; Karatsuba,
    three products of about half the width, with the two half-width sums, two subtractions
    and the recombination, about 4.5n; and Toom-Cook 3, five products of about a third of
    the width (the evaluations at 1, -1 and -2 are two to four bits wider), with the
    evaluations, the interpolation's eight additions on values of twice the part's width and
    its one exact division by three, done bit-serially at about four ANDs per bit, and the
    recombination, about 13.6n. Karatsuba pays from about 20 bits, as the free-XOR literature
    finds; Toom-Cook 3 gains a further few percent at 128 bits."""
    best = 2 * n * n - n
    if n >= 8:
        h = (n + 1) // 2
        best = min(best, mult_ands(h) + mult_ands(n - h) + mult_ands(h + 1) + round(4.5 * n) + 4)
    if n >= 12:
        k = (n + 2) // 3
        m = 2 * (k + 4)
        best = min(
            best,
            mult_ands(k)
            + mult_ands(n - 2 * k)
            + 2 * mult_ands(k + 2)
            + mult_ands(k + 4)
            + (10 * k + 12)
            + 12 * m
            + 5 * k,
        )
    return best


# ---- Pasta arithmetic in each arithmetization, for the transaction measure ----------------
# The transaction measure counts application gates as Pasta gates of a Pasta-arithmetic
# application, with the Ironwood recovery circuit as the reference (the recovery-circuit
# estimate of 2026-11-03, extended to the bit arithmetizations on 2026-11-12): seven BLAKE2b
# and one BLAKE3 compression, 160 Sinsemilla chunks, five fixed-base and one variable-base
# full-width scalar multiplication with complete additions, the nullifier's Poseidon,
# reductions and linking, and a Merkle path hashed under the page's policy; 570,000 gates
# over Pasta with a Poseidon path and 1,050,000 with a BLAKE3 one. Each arithmetization is
# costed component by component, in its own unit:
#   - The hashes, the generator selections and the reductions are bit operations. Over a
#     prime field they cost about the same gates in every field: one per bit for an XOR
#     (x + y - 2xy), one per bit and a carry for an addition, and 1,013 per Sinsemilla chunk,
#     the subset products of its ten bits, of which the generator's coordinates are free
#     linear forms. In a Boolean circuit with XOR free a 64-bit addition is 64 ANDs and an
#     XOR nothing, so a BLAKE2b compression is 24,576 ANDs against 51,600 Pasta gates, and a
#     selection is the same 1,013 products, each output bit then a free XOR of them. In a bit
#     arithmetization (BitZ's, or Kishu's) each wire bit is one
#     committed bit: the XOR's output, the addition's 64 sum bits and its carry, the chunk's
#     1,013 products; a BLAKE2b compression is 50,560 bits.
#   - The curve arithmetic, about 14,450 multiplications in Pallas's base field as the
#     estimate had it, with every addition complete (RECOVERY, below), must be
#     emulated off Pasta: about 1,100 gates each over Goldilocks (nine 29-bit limbs, no
#     lookups) and about 700 at a 128-bit field (61-bit limbs). In a Boolean circuit a
#     multiplication is the 255-bit product by mult_ands and a Montgomery reduction by a
#     prime of no special form, whose two multiplications by constants are about three
#     quarters of a product each: about 120,000 ANDs. In BitZ's integer arithmetization it
#     is 510 committed bits: the value and the quotient of a b = q p + r, checked as one
#     integer relation. Kishu's claims are in the 64-bit field, so its Pasta arithmetic is
#     the same integer relation, and a multiplication is 510 digits there too.
#   - The Merkle path is 33 BLAKE3 compressions in the bit arithmetizations under either
#     policy, since Poseidon over Pallas's field would cost them 240 multiplications a node.
# So the recovery circuit is about 16.5 million Goldilocks gates, 10.7 million at a 128-bit
# field, 1.73 billion AND gates (the multiplications are all of it), 8.4 million committed
# bits in BitZ's arithmetization and as many digits in Kishu's, against the
# reference with a Poseidon path; per Pasta gate 29, 19, 3,100 and 15, or 16, 11, 1,700 and 8
# with a BLAKE3 path, which raises the reference to 1.05 million gates. Those counts are the
# estimate's, at fixed-base windows of three bits; Kishu, the Boolean circuits, and BitZ take
# wider windows and so have fewer multiplications (recovery_cost). The hashes
# are what makes the bit arithmetizations cheap: a field multiplication alone would put a
# Pasta gate at 510 bits. The page's transaction measure takes an application, the recovery
# circuit or a number of Merkle path checks (APPLICATIONS, in each arithmetization's unit
# under each policy), and divides it by the step's capacity in the same unit, `step_units`:
# 2^(step rank) coefficients, which is 2^(step rank-2) gates of four wires for the field families, 2^(step rank)
# bits or digits for BitZ and Kishu, and BOOL_STEP_BITS AND gates for the
# Boolean families; rounded up, since a transaction smaller than a step pays a whole step.
BITZ_GATE_BITS = 510  # a Pasta gate as committed bits in BitZ's arithmetization: a 255-bit value and a 255-bit quotient
# Kishu's witness carries bits where the circuit needs bits as factors, in the hashes, and
# wider digits for integer-word data, which enters constraints only through linear forms:
# limbs, quotients, carries, checking-field values, amounts, hash inputs. A word of `bits` bits is
# floor(bits / 3) tribits, digits of three bits in Akita's own balanced base-8 alphabet
# (DIGIT_MAX 4), and a bit for each bit of the remainder, so that its range is exact. A witness
# has those two widths and no other. The commitment and the fold cost the
# same per digit at either width (the accumulation matrix stays rank 1 unmasked and
# rank 2 masked at the wider bound), and the range check costs
# one product for a bit, which the per-digit Booleanity rate charges, and 2.25
# for a tribit (the page "What Kishu is made of"). A product is the measured Booleanity
# sum-check's: degree 3 with the equality weight, so 4 evaluation points a round, and 2
# multiplications a point. A digit's bit image is one. A tribit's block sum-check has degree 5
# and 3 multiplications a point, 6 x 3 against 4 x 2, so 2.25. A plain count would add the
# two, 3.25 for a tribit: its bit image, which ties the block's check to the witness, and the
# block. But those two together are the whole of Akita's range check at base 8: its product
# stages and its leaf. That check measures less than 3.25 products at every table size
# (AKITA_STAGE1_NS), since Akita computes its first rounds from small tables. So a tribit's
# whole range check is charged 2.25 products, and its bit image is not charged again; the
# guard `tribit_range_within_measured` holds that within the measurement. The products
# beyond one a digit are charged to the application's PIOP (word_range_piop). Bitwise
# operations keep bits: tribits have no degree-two XOR.
WORD_DIGIT_BITS = 3
RANGE_PRODUCTS = {1: 1, 3: 2.25}  # products a digit of the range check, by the digit's bits
# Akita's whole range check (its Stage 1: the product stages that a digit base has, then the
# range leaf) over one flat table of random balanced digits, by digit base: nanoseconds a
# digit at tables of 2^20, 2^22, and 2^24 digits, over the quadratic extension of the field
# of 2^64 - 59 elements. Measured for LayerZero-Labs/akita at 60b82bc under the 147-bit
# policy on one core of an Apple M4 Max on 2026-12-01, the run of least total of five
# (scripts/patches/akita/0004-* and 0005-*, which add the harness):
#     cargo bench -p akita-cpu-backend --bench stage1_bases
# Bases 4 and 8 take Akita's path of four rounds computed from small tables; a wider base
# gets two such rounds and whole product stages.
AKITA_STAGE1_LOG_SIZES = (20, 22, 24)
AKITA_STAGE1_NS = {
    4: (2.306, 2.276, 2.217),
    8: (9.052, 5.806, 4.728),
    16: (21.758, 20.618, 21.295),
    32: (54.021, 52.878, 51.557),
    64: (105.750, 106.005, 106.360),
}


def word_digits(bits):
    """Digits of a `bits`-bit word: tribits, and a bit for each bit of the remainder."""
    whole, rest = divmod(bits, WORD_DIGIT_BITS)
    return whole + rest


def word_range_products(bits):
    """The range check's products over a word's digits beyond one a digit, which a word's
    tribits have and its bits do not."""
    return (bits // WORD_DIGIT_BITS) * (RANGE_PRODUCTS[3] - 1)


def word_range_piop(bits):
    """The range check's surplus products as a PIOP part of their own."""
    return (0, 0, 0, word_range_products(bits))


BITS_PER_VALUE = 255  # a Pasta value's bits
VALUE_DIGITS = word_digits(BITS_PER_VALUE)  # a Pasta value in Kishu's digits
BLAKE2B_ANDS = (
    12 * 8 * BLAKE2OR3_G_ADDITIONS * 63
)  # twelve rounds of eight G functions on 64-bit words
# A compression's committed digits in a degree-two arithmetization over bits (BitZ's and
# Kishu's): per G function the four adders' sums and carries, and two of the four XOR words.
# Every word of G is used once as a factor, in an XOR, and once linearly, in an adder. A word
# needs committing only to be a factor, and an uncommitted XOR word enters its adder as the
# exact expressions x + y - 2xy of its bits. So of each chain of two XORs only the second's
# word is committed, certified against both XORs' inputs at once (XOR3_PIOP); a third
# XOR in the chain would need degree three. Rotations are wiring. The G function is the same
# in BLAKE2 and BLAKE3; the finalisation is not. BLAKE3's XORs two state words into each output
# word, which is an expression too. Where the output is the next compression's chaining value,
# within one message, only the four words that are that compression's b inputs are committed,
# its factors in the first round; the other four enter its first additions as expressions.
# Where the output is data for its consumer, all eight words are committed, at one term a
# bit: a Merkle node's output and a hash call's are message words of the next compression,
# addends in seven rounds of it, and a transcript's last output is a challenge. BLAKE2's
# finalisation XORs the old chaining word in as well, a chain of two XORs, so all eight
# output words are committed in either place, each certified against its three inputs as a
# G function's second XOR word is.
BLAKE2OR3_G_COMMITTED_XORS = 2
BLAKE2OR3_OUTPUT_WORDS = 8
BLAKE3_CHAIN_WORDS = 4
BLAKE2_CHAIN_WORDS = BLAKE2OR3_OUTPUT_WORDS


def blake2or3_bits(rounds, word_bits, add2, add3, chain_words):
    """A BLAKE2 or BLAKE3 compression's committed digits: per G function two additions of two
    words at `add2` digits (the sum and a carry bit), two of three words at `add3` (the carry
    up to two, two bits), and the committed XOR words; then the committed chaining words."""
    g = rounds * 8
    return (
        g * (2 * add2 + 2 * add3 + BLAKE2OR3_G_COMMITTED_XORS * word_bits) + chain_words * word_bits
    )


BLAKE2B_BITS = blake2or3_bits(12, 64, 65, 66, BLAKE2_CHAIN_WORDS)
BLAKE3_BITS = blake2or3_bits(7, 32, 33, 34, BLAKE2OR3_OUTPUT_WORDS)  # its output is data
BLAKE3_CHAINED_BITS = blake2or3_bits(7, 32, 33, 34, BLAKE3_CHAIN_WORDS)  # or a chaining value
# As BLAKE2B_BITS, each 64-bit addition in two halves with a carry each, since a 64-bit sum
# can wrap modulo q.
BLAKE2B_BITS_KISHU = blake2or3_bits(12, 64, 66, 68, BLAKE2_CHAIN_WORDS)
# A compression that ends a message of BLAKE2b-384 outputs six of the eight words, so the
# other two are neither committed nor certified.
BLAKE2B_384_BITS_KISHU = blake2or3_bits(12, 64, 66, 68, BLAKE2B_384_OUTPUT_WORDS)
# Constraint counts for Kishu's PIOP, a sum-check over a constraint system on the committed
# table (Zinc+'s UCS, R1CS or CCS alike), beside the digit counts, as (product terms, nonzeros
# of small constants, nonzeros of field constants). A product term costs the prover
# CONSTRAINT_TERM_WORD_MULTS below, and a linear-only constraint counts as one term; a nonzero of a linear form costs
# one multiplication of an extension element by the constant in the matrix-evaluation phase,
# two word multiplications for a power of two or a small constant and four for a field
# constant. Linear forms are over word entries: the table is laid out by bit position, so a
# word's evaluation is a batch of column claims, which Akita opens at the cost of one, and a
# bit is a one-bit word. An XOR bit committed on its own is z = x + y - 2xy, one product; a
# committed XOR word certified against the two XORs that produced it, z ⊕ a2 = d ⊕ a1 bit by
# bit, is two products a bit; a 32-bit addition a + b = s + 2^32 c over word entries with 33
# committed bits is one linear constraint, or 32 products and the constraint when an addend is
# an uncommitted XOR word; a 64-bit one two halves; a Sinsemilla chunk its committed subset
# products and its two coordinates' constraints (SINSEMILLA_CHUNK_PIOP below); the reductions
# and linking one term each.
# The study's masked hybrid runs compare the binary witness in separate columns with the
# same bits included in the arithmetic opening. Two baseline profiles served as controls.
# See estimates/hinoki-hybrid.tsv and scripts/hinoki-variants.sh.
HINOKI_HYBRID_REVISIONS = dict(
    orchard="b869a8bdb874eaf6dcc44bf8a15d38f3dde51034",
    halo2="480c663ee5423a44ce726b79c46739122959b000",
)
with (HERE / "estimates" / "hinoki-hybrid.tsv").open() as f:
    HINOKI_HYBRID_VARIANTS = {
        row["variant"]: {
            k: (v if k in ("variant", "ladder") else float(v) if v else None)
            for k, v in row.items()
        }
        for row in csv.DictReader(f, delimiter="\t")
    }
HINOKI_HYBRID, HINOKI_HYBRID_JOINED = "hybrid", "hybrid-joined"
# An implementation of something like Tanuki by Hinoki's author, on a branch of the prototype:
# a prover of its own beside Hinoki's, which lowers the Halo 2 circuit of the IronwoodJoinSplit
# to constraints over the 64-bit field, with the products over Pallas under one quotient checked
# modulo three sampled primes. It is measured as Hinoki is (estimates/tanuki-experiment.tsv, by
# scripts/hinoki-variants.sh at the revisions below with the patches for them), at four
# variants beside the hybrid from the same build: the hashes kept in Hinoki's binary relation;
# the hashes as words over the 64-bit field with each XOR committed; with the XORs inlined
# into the word additions; and with the gates' advice substituted as well, up to degree five.
TANUKI_EXPERIMENT_REVISIONS = dict(
    orchard="54bd7750f73e7e41d54c2ebd8bc0cdd989a7bbbf",
    halo2="a65706e9aab395c1280a9e9d993d703c2dea3e39",
)
with (HERE / "estimates" / "tanuki-experiment.tsv").open() as f:
    TANUKI_EXPERIMENT = {
        row["variant"]: {
            k: (v if k in ("variant", "ladder") else float(v) if v else None)
            for k, v in row.items()
        }
        for row in csv.DictReader(f, delimiter="\t")
    }
TANUKI_EXPERIMENT_VARIANTS = {
    "tanuki-binary": "the experiment, the hashes kept in Hinoki's binary relation",
    "tanuki-words": "the experiment, the hashes as words over the small field, each XOR committed",
    "tanuki-inlined": "the same, with the XORs inlined into the word additions",
    "tanuki-compact": "the same, with the gates' advice substituted, up to degree five",
}
TANUKI_EXPERIMENT_BEST = "tanuki-compact"
# A product of the range check runs at the measured rate of the Booleanity sum-check, whose
# first rounds Akita computes from small tables (BOOL_CHECK's rate, asserted there).
RANGE_PRODUCT_WORD_MULTS = 437.7 / 2**27 * WORD_MULTS_PER_MS
# A constraint's product term gathers committed bits from arbitrary places under weights that
# are no equality polynomial, so it has no such tables. It is charged the measured rate of
# the hybrid's bit sum-check, a weighted sum-check over the extension of the same field, for
# each bit of its padded witness (the user). Two programs measure a sum-check with no such
# structure near ten times that: Akita's range check at base 64 (AKITA_STAGE1_NS), and the
# hash products of the Tanuki experiment (TANUKI_EXPERIMENT).
SUMCHECK_BIT_NS = (
    1e6
    * HINOKI_HYBRID_VARIANTS[HINOKI_HYBRID]["bit_sumcheck_ms"]
    * HINOKI_HYBRID_VARIANTS[HINOKI_HYBRID]["prove_ms"]
    / HINOKI_HYBRID_VARIANTS[HINOKI_HYBRID]["traced_prove_ms"]
    / HINOKI_HYBRID_VARIANTS[HINOKI_HYBRID]["padded_bits"]
)
CONSTRAINT_TERM_WORD_MULTS = SUMCHECK_BIT_NS / 1e6 * WORD_MULTS_PER_MS
# Building the witness: turning the circuit's values into the committed bits or digits, and
# packing them. Synthesis, which is running the circuit, is in no family's proving time. The
# rate is the Tanuki experiment's measured stage for it, net of synthesis, for each bit of its
# witness, where the hashes are words over the 64-bit field as Kishu's and Tanuki's are. Kishu
# is charged it for each committed digit, and Tanuki for each bit.
WITNESS_BIT_NS = (
    1e6
    * TANUKI_EXPERIMENT[TANUKI_EXPERIMENT_BEST]["witness_ms"]
    * TANUKI_EXPERIMENT[TANUKI_EXPERIMENT_BEST]["prove_ms"]
    / TANUKI_EXPERIMENT[TANUKI_EXPERIMENT_BEST]["traced_prove_ms"]
    / TANUKI_EXPERIMENT[TANUKI_EXPERIMENT_BEST]["tanuki_active_bits"]
)
WITNESS_DIGIT_WORD_MULTS = WITNESS_BIT_NS / 1e6 * WORD_MULTS_PER_MS
NONZERO_SMALL_WORD_MULTS = WORD_MULTS[LatticeVariant.PASTA_Q64]
NONZERO_FIELD_WORD_MULTS = 2 * WORD_MULTS[LatticeVariant.PASTA_Q64]
XOR_BIT_PIOP = (1, 4, 0)
XOR_RELATION_PIOP = (
    2,
    8,
    0,
)  # a committed XOR word's bit against both XORs' inputs: two products, four factors and four linear entries
# A three-input XOR z of bits x, y, and w, with z committed: for S = x + y + w, the one product
# (S - z)(S - z - 2) = 0. Since z is a bit, S - z is then 0 or 2, so z is S's parity. Its two
# factors have four entries each, eight nonzeros, which are counted, since that is more than
# the few that a term's rule of thumb allows. The same product certifies a committed majority
# bit m of three bits: (S - 2m)(S - 2m - 1) = 0, so that S - 2m is 0 or 1. Where a chain of
# two XORs ends in a committed word, that word is the three-input XOR of the chain's inputs.
XOR3_PIOP = (0, 0, 0, 0, 1, 8)
TRIBIT_RANGE_PIOP = (0, 0, 0, RANGE_PRODUCTS[3] - 1)  # a tribit's range check beyond a bit's
ADD32_PIOP = (1, 4, 0)
ADD32_XOR_PIOP = (
    32,
    68,
    0,
)  # an addition with an uncommitted XOR word as an addend: its 32 products' factors and the four word entries
ADD64_PIOP = (2, 8, 0)
ADD64_XOR_PIOP = (64, 136, 0)


# A constraint count's parts: product terms, small nonzeros, field nonzeros, and range-check
# products beyond one a digit; then, for constraints whose linear combinations are very large,
# their product terms and their nonzeros, kept apart so that the rule of thumb can count the
# nonzeros themselves where its 5/3 a term, which allows a term a few coefficients, would not.
PIOP_PARTS = 6


def piop_sum(*parts):
    """The constraint counts of `count` copies of each (count, counts) part, summed; a part of
    three counts has no range-check products."""
    return tuple(
        sum(count * (part[i] if i < len(part) else 0) for count, part in parts)
        for i in range(PIOP_PARTS)
    )


def piop_terms(piop):
    """A constraint count's product terms, those whose coefficients are counted included."""
    return piop[0] + (piop[4] if len(piop) > 4 else 0)


def piop_word_mults(piop):
    """Word multiplications of the constraint PIOP and the range checks together; the range
    checks' products run at the Booleanity sum-check's rate, and the constraint terms at the
    measured rate of a weighted sum-check."""
    terms, small, field, range_products, wide_terms, wide_nonzeros = (*piop, 0, 0, 0)[:PIOP_PARTS]
    return (
        (terms + wide_terms) * CONSTRAINT_TERM_WORD_MULTS
        + range_products * RANGE_PRODUCT_WORD_MULTS
        + (small + wide_nonzeros) * NONZERO_SMALL_WORD_MULTS
        + field * NONZERO_FIELD_WORD_MULTS
    )


def piop_verifier_word_mults(piop):
    """Word multiplications of a verifier that evaluates the constraints at a point itself,
    with no commitment to them: one pass over the coefficients, at the prover's cost for a
    coefficient, and a field multiplication for each product term."""
    terms, small, field, _, wide_terms, wide_nonzeros = (*piop, 0, 0, 0)[:PIOP_PARTS]
    return (small + wide_nonzeros) * NONZERO_SMALL_WORD_MULTS + (
        field + terms + wide_terms
    ) * NONZERO_FIELD_WORD_MULTS


def piop_range_word_mults(piop):
    """The range checks' share of piop_word_mults."""
    return (piop[3] if len(piop) > 3 else 0) * RANGE_PRODUCT_WORD_MULTS


# The rule of thumb for a circuit's cost (the page "What Kishu is made of"), in doodads. The
# unit is a thirteenth of a bit's whole cost, a little under two word multiplications; the
# guard `digit_cost_rule` holds each constant to the model's costs. A digit's cost is all that
# using it costs in a step: building it, committing it, and its range check.
DOODADS_PER_BIT = 5  # a bit's range check, one product
DOODADS_PER_TRIBIT = 11  # a tribit's range check, the equivalent of 2.25 products
DOODADS_PER_DIGIT = 8  # a digit's commitment, about three, and building it, about five
DOODADS_PER_DIGIT_ZK = 1  # more for a digit with zero knowledge: the masked matrix's rate
DOODADS_PER_MASK_DIGIT = 30  # the masking fold, a digit of the step's length
DOODADS_PER_TERM = 15  # a product term of a constraint, with a few coefficients
DOODADS_PER_WIDE_TERM = 11  # a product term alone, where coefficients are counted
DOODADS_PER_NONZERO = 1  # a counted coefficient
# What a transaction pays once, by the rule: the opening that makes its proof succinct, and with
# zero knowledge the mask and the opening of the masked accumulator. It follows the step's
# length: without zero knowledge its rank alone, counted in doublings from ONCE_RULE_RANK, and
# with zero knowledge its digits as well. The merges are their own costs, before the digits in
# use in the step that a merge with a fold takes in. The guard `once_rule` holds these to the
# step table's costs.
ONCE_RULE_RANK = 21
DOODADS_ONCE = 200e6  # the opening at a step of 2^ONCE_RULE_RANK digits
DOODADS_ONCE_DOUBLING = 72e6  # more for each doubling of the step
DOODADS_ONCE_ZK = 340e6  # the mask and the opening at that step, less the digits' rate
DOODADS_ONCE_ZK_DOUBLING = 38e6
DOODADS_ONCE_ZK_DIGIT = 38  # a digit of the step's length: the mask, and the wider opening
DOODADS_MERGE_FIRST = 24e6  # a merge of a first step, which has no fold
DOODADS_MERGE = 52e6  # any other merge, before its digits in use


def doodads(digits, piop, zk=False):
    """A circuit's cost by the rule of thumb, to a whole doodad: DOODADS_PER_DIGIT for each
    digit, DOODADS_PER_BIT more for a bit or DOODADS_PER_TRIBIT more for a tribit, one more for
    each digit with zero knowledge, and DOODADS_PER_TERM for each product term. The digits' tribits are read off the range check's
    products beyond one a digit, which only tribits have. A term's figure is a heuristic that
    allows it a few coefficients. Where a constraint's linear combinations are very large the
    count is precise instead: DOODADS_PER_WIDE_TERM for each of its terms and one for each
    of its nonzeros, a nonzero's two word multiplications. With zero knowledge this is the circuit's cost in any step; the
    transaction's mask is mask_doodads, once."""
    _, _, _, range_products, wide_terms, wide_nonzeros = (*piop, 0, 0, 0)[:PIOP_PARTS]
    tribits = range_products / (RANGE_PRODUCTS[3] - 1)
    return round(
        DOODADS_PER_BIT * (digits - tribits)
        + DOODADS_PER_TRIBIT * tribits
        + (DOODADS_PER_DIGIT + (DOODADS_PER_DIGIT_ZK if zk else 0)) * digits
        + DOODADS_PER_TERM * piop[0]
        + DOODADS_PER_WIDE_TERM * wide_terms
        + DOODADS_PER_NONZERO * wide_nonzeros
    )


def mask_doodads(step_digits):
    """The masking fold's cost by the rule of thumb: a transaction with zero knowledge pays it
    once, for each digit of the length of its steps."""
    return round(DOODADS_PER_MASK_DIGIT * step_digits)


def once_doodads(step_digits, zk):
    """What a transaction pays once by the rule of thumb, at the length of its steps: the
    opening, and with zero knowledge the mask and the masked accumulator's opening."""
    doublings = math.log2(step_digits) - ONCE_RULE_RANK
    if zk:
        return (
            DOODADS_ONCE_ZK_DIGIT * step_digits
            + DOODADS_ONCE_ZK
            + DOODADS_ONCE_ZK_DOUBLING * doublings
        )
    return DOODADS_ONCE + DOODADS_ONCE_DOUBLING * doublings


def blake2or3_piop(rounds, word_bits, output):
    """A BLAKE2 or BLAKE3 compression's constraint counts in Kishu's PIOP: per G function two
    plain additions, two additions taking an uncommitted XOR word, and two committed XOR words
    certified by XOR3_PIOP; then the output words, by `output`. A BLAKE3 chaining
    value ("blake3-chained") is four words committed by XOR_BIT_PIOP and four entering the
    next compression's first additions as expressions; a BLAKE3 output that is data
    ("blake3") is eight committed by XOR_BIT_PIOP; BLAKE2's ("blake2") are eight committed
    and certified by XOR3_PIOP. A truncated digest is ("blake2", words) or ("blake3", words)."""
    add, add_xor = (ADD32_PIOP, ADD32_XOR_PIOP) if word_bits == 32 else (ADD64_PIOP, ADD64_XOR_PIOP)
    g = rounds * 8
    chain = {
        "blake3-chained": (
            (BLAKE3_CHAIN_WORDS * word_bits, XOR_BIT_PIOP),
            (BLAKE2OR3_OUTPUT_WORDS - BLAKE3_CHAIN_WORDS, (word_bits, 2 * word_bits, 0)),
        ),
        "blake3": ((BLAKE2OR3_OUTPUT_WORDS * word_bits, XOR_BIT_PIOP),),
        "blake2": ((BLAKE2_CHAIN_WORDS * word_bits, XOR3_PIOP),),
        "blake2b-384": ((BLAKE2B_384_OUTPUT_WORDS * word_bits, XOR3_PIOP),),
    }.get(output) or (
        (output[1] * word_bits, XOR_BIT_PIOP if output[0] == "blake3" else XOR3_PIOP),
    )
    return piop_sum(
        (2 * g, add),
        (2 * g, add_xor),
        (BLAKE2OR3_G_COMMITTED_XORS * g * word_bits, XOR3_PIOP),
        *chain,
    )


BLAKE3_PIOP = blake2or3_piop(7, 32, "blake3")
BLAKE3_CHAINED_PIOP = blake2or3_piop(7, 32, "blake3-chained")
BLAKE2B_PIOP = blake2or3_piop(12, 64, "blake2")
BLAKE2B_384_PIOP = blake2or3_piop(12, 64, "blake2b-384")
# SHA-256 and SHA-512 (FIPS 180-4) are one design at two word sizes: 64 rounds on 32-bit words
# and 80 on 64-bit words. None of these counts is taken from a circuit.
#
# A round computes two new state words. With T1 = h + Sigma1(e) + Ch(e, f, g) + K + W, they
# are e' = d + T1, a sum of six terms, and a' = T1 + Sigma0(a) + Maj(a, b, c), a sum of seven.
# In a degree-two arithmetization over bits:
# - e' and a' are committed, since they are factors in later rounds, each with its carry. A
#   carry is at most six and is an addend only, so it is one tribit. T1 is not committed: it
#   is linear in the other terms.
# - Sigma0 and Sigma1 each XOR three rotations of a state word, and are addends only. Each is
#   a committed word, certified by one product a bit (XOR3_PIOP).
# - Maj(a, b, c) is the majority of three bits, a committed word certified by the same one
#   product a bit.
# - Ch(e, f, g) = g + e (f - g) is one product a bit, left uncommitted inside each of the two
#   sums that take it.
# - K is a constant, and rotations are wiring.
# The message schedule computes a word for each round after the sixteenth: a sum of four
# terms with a tribit of carry, two of the terms being XORs of two rotations and a shift of
# an earlier word, each a committed word certified as Sigma0 is. The shift leaves a few bits
# as XORs of two inputs, which are charged as the others are. The compression ends by adding
# the state words to the chaining value, one addition for each word that is output.
#
# Some words are addends only, and are folded into the sums that take them and not
# committed. The last two schedule words are inputs to no later XOR. Each enters its round's
# two sums as its four terms, so those sums' carries can pass seven: a bit more for each of
# the round before the last's two. The last round's two state words are factors in nothing,
# and enter the two output words that take them, whose carries are a tribit and a bit. Where
# the digest is truncated so that the word taking the last round's e' is not output, that
# sum is not computed.
#
# In Kishu a 64-bit addition is two halves with a carry each, since a 64-bit sum can wrap
# modulo q.
SHA2_STATE_WORDS = 8
SHA2_E_OUTPUT = 4  # the index of the output word that takes the last round's e'


def sha2_shape(rounds, word_bits, halves, output_words):
    """A SHA-256 or SHA-512 compression's committed sums and tribits: the rounds' committed
    sums, the committed schedule words, the output words that take a folded state word, and
    the tribits among the carries."""
    sums = 2 * (rounds - 1)
    schedule = rounds - 16 - 2
    folded = 1 + (output_words > SHA2_E_OUTPUT)
    return sums, schedule, folded, halves * (sums + schedule + folded)


def sha2_bits(rounds, word_bits, halves, output_words=SHA2_STATE_WORDS):
    """A SHA-256 or SHA-512 compression's committed digits: the rounds' sums with their
    carries, and the three committed words of every round; the committed schedule words with
    their carries, and every schedule word's two XOR words; and the output words."""
    sums, schedule, folded, _ = sha2_shape(rounds, word_bits, halves, output_words)
    return (
        sums * (word_bits + halves)
        + 2 * halves  # the round before the last takes an uncommitted schedule word
        + rounds * 3 * word_bits
        + schedule * (word_bits + halves)
        + (rounds - 16) * 2 * word_bits
        + output_words * word_bits
        + (output_words - folded) * halves
        + folded * 2 * halves
    )


def sha2_piop(rounds, word_bits, halves, output_words=SHA2_STATE_WORDS):
    """The same compression's constraint counts in Kishu's PIOP. A sum that takes Ch has its
    product a bit as its terms, with a nonzero for each of its three entries and seven word
    entries a half; a sum of committed words is one term a half."""
    sums, schedule, folded, tribits = sha2_shape(rounds, word_bits, halves, output_words)
    ch_sums = 2 * rounds - (output_words <= SHA2_E_OUTPUT)
    return piop_sum(
        (ch_sums, (word_bits, 3 * word_bits + 7 * halves, 0)),
        (rounds * 3 * word_bits, XOR3_PIOP),  # Sigma0, Sigma1, and Maj
        ((rounds - 16) * 2 * word_bits, XOR3_PIOP),  # the schedule's two XOR words
        (schedule, (halves, 6 * halves, 0)),  # a committed schedule word's sum
        (output_words - folded, (halves, 4 * halves, 0)),  # into the chaining value
        (tribits, TRIBIT_RANGE_PIOP),
    )


def sha2_ands(rounds, word_bits, output_words=SHA2_STATE_WORDS):
    """The same compression's AND gates with XOR free: an AND a bit for Ch and for Maj, seven
    additions of two words a round, three a schedule word, and one for each output word, each
    of a carry for every bit but the top."""
    return (
        rounds * (2 * word_bits + 7 * (word_bits - 1))
        + (rounds - 16) * 3 * (word_bits - 1)
        + output_words * (word_bits - 1)
    )


def sha2_gates(rounds, word_bits, output_words=SHA2_STATE_WORDS):
    """The same compression in a lookup-free R1CS over a large prime field, an estimate: one
    gate a bit for each three-input XOR and for Maj, by the product above, one for Ch, and
    one for each committed bit of a sum and its carry, which is that bit's Booleanity."""
    round_ = 4 * word_bits + 2 * (word_bits + 3)
    schedule = 2 * word_bits + word_bits + 2
    return rounds * round_ + (rounds - 16) * schedule + output_words * (word_bits + 1)


SHA256_BITS = sha2_bits(64, 32, 1)
SHA256_PIOP = sha2_piop(64, 32, 1)
SHA256_ANDS = sha2_ands(64, 32)
SHA256_GATES = sha2_gates(64, 32)
SHA512_BITS_KISHU = sha2_bits(80, 64, 2)
SHA512_PIOP = sha2_piop(80, 64, 2)
SHA512_ANDS = sha2_ands(80, 64)
SHA512_GATES = sha2_gates(80, 64)
SHA256_BLOCK, SHA512_BLOCK = 64, 128  # bytes a compression absorbs
SHA256_PADDING, SHA512_PADDING = 9, 17  # the least bytes of padding in a message's last block
# Selecting one of 2^w fixed points of the Pasta curve by w committed bits. A coordinate of
# the selected point is a 255-bit value, which one constraint in the 64-bit field cannot pin:
# it is committed as tribits and checked limb by limb, each limb an exact integer, since
# exactly one point is selected. A limb of the selected coordinate is a fixed linear form in
# the subset products of the bits, one small coefficient a subset. The bits are split in two
# halves. The subset products within a half are committed as bits, one product each, since
# they are factors. A product spanning both halves is not committed: a limb's constraint has
# one term for each nonempty subset of the smaller half, that subset's product times a linear
# form in the other half's, with a nonzero for every subset of the w bits in all, and the
# limb's own digits. So a selection is the committed products, the two coordinates, and
# 2 x SELECTION_LIMBS limb constraints of 2^(w // 2) - 1 terms and about 2^w nonzeros each,
# counted precisely (PIOP_PARTS). A Sinsemilla chunk is a selection by ten bits.
SELECTION_LIMBS = 9  # the limbs of a coordinate, MULT_LIMBS below


def selection(window_bits):
    """Digits and constraint counts of selecting one of 2^window_bits fixed points."""
    low = window_bits // 2
    high = window_bits - low
    committed = (2**low - 1 - low) + (2**high - 1 - high)
    return (
        committed + 2 * VALUE_DIGITS,
        piop_sum(
            (committed, (1, 3, 0)),
            (2, word_range_piop(BITS_PER_VALUE)),
            (
                2 * SELECTION_LIMBS,
                (
                    0,
                    0,
                    0,
                    0,
                    2**low - 1,
                    2**window_bits + ceil_div(VALUE_DIGITS, SELECTION_LIMBS),
                ),
            ),
        ),
    )


SINSEMILLA_CHUNK_BITS = 10
SINSEMILLA_HALF_MONOMIALS = 2**5 - 1 - 5
SINSEMILLA_COMMITTED_PRODUCTS = 2 * SINSEMILLA_HALF_MONOMIALS
SINSEMILLA_CHUNK_DIGITS_KISHU, SINSEMILLA_CHUNK_PIOP = selection(SINSEMILLA_CHUNK_BITS)
assert SINSEMILLA_CHUNK_DIGITS_KISHU == SINSEMILLA_COMMITTED_PRODUCTS + 2 * VALUE_DIGITS
REDUCTIONS_PIOP = (4000, 12000, 0)

# Two routes for Kishu's Pasta multiplication a b = k p + r over committed bits, since Akita's
# claims are in one fixed field and the relation cannot be checked modulo it alone: the prover
# could choose r.
#
# Limbs: the relation is checked coefficient by coefficient over 29-bit limbs, which are
# linear in the bits and cost nothing to commit; each of the 17 coefficients is one constraint
# of up to 9 product terms, bounded below q/2 so that it holds over the integers, with a
# committed carry of about 34 bits; the result, the quotient and the carries are committed.
MULT_LIMBS = 9  # 29-bit limbs of a 255-bit value
assert SELECTION_LIMBS == MULT_LIMBS
MULT_CARRY_BITS = 34
MULT_COEFFICIENTS = 2 * MULT_LIMBS - 1

# Fingerprint: as BitZ, the relation is checked in each of FINGERPRINT_INSTANCES PIOP
# instances, each over a random prime of FINGERPRINT_PRIME_BITS bits. Each instance's
# evaluation claim becomes integer column sums by BitZ's tensor split, each exact as one claim
# in the 64-bit field and committed as a word of COLUMN_SUM_BITS bits: the route's cost per
# step. A sum has as many terms as keep it exact, so the sums are the step's length divided
# by that many ({tanuki,kishu}_fingerprint_step_sums). On this route a step's multiplications
# share ONE quotient. A multiplication commits its result alone. After the witness is
# committed the verifier draws one challenge of TENSOR_WEIGHT_BITS bits for each bit of a
# multiplication's index, and a multiplication's weight is the product of the challenges that
# its index selects. The prover then commits the one integer K with
# ∑_i ρ_i (a_i b_i - r_i) = K p, before the primes are drawn. A relation that does not hold
# modulo p survives the weights with probability about 2^-128. The sum less K p, an integer
# of about TENSOR_INTEGER_BITS bits, is then tested against the primes, which a nonzero one
# passes with probability about 2^-125 (fingerprint_error_bits). The verifier derives no
# weight for each multiplication.
MULT_LIMBS = 9  # 29-bit limbs of a 255-bit value
assert SELECTION_LIMBS == MULT_LIMBS
MULT_CARRY_BITS = 34
MULT_COEFFICIENTS = 2 * MULT_LIMBS - 1

# Fingerprint: as BitZ, the relation is checked in each of three PIOP instances over random
# primes of length FINGERPRINT_PRIME_BITS. Each instance's evaluation claim becomes
# {tanuki,kishu}_fingerprint_step_sums(step_rank) (about sqrt(2^step_rank)) integer column
# sums by BitZ's tensor split, each exact as one claim in the 64-bit field. The sums are
# committed as digits of 64 bits, the route's cost per step. On this route a step's
# multiplications share ONE quotient. A multiplication commits its result alone. After the
# witness is committed the verifier draws one challenge of TENSOR_WEIGHT_BITS bits for each
# bit of a multiplication's index, and a multiplication's weight is the product of the
# challenges that its index selects. The prover then commits the one integer K with
# ∑_i ρ_i (a_i b_i - r_i) = K p, before the primes are drawn. A relation that does not hold
# modulo p survives the weights with probability at most 2^-125. The sum less K p, an
# integer of about TENSOR_INTEGER_BITS bits, is then tested against FINGERPRINT_INSTANCES
# random primes each of length FINGERPRINT_PRIME_BITS. The verifier derives no weight for
# each multiplication.
FINGERPRINT_INSTANCES = 4
FINGERPRINT_TARGET_BITS = 128
COLUMN_SUM_BITS = 64
QUOTIENT_WEIGHT_BITS = 128

# The widths behind the shared quotient's soundness sketch (the circuits page). A relation's
# residual a b - r is below 2^RELATION_RESIDUAL_BITS in absolute value where its factors are
# linear forms with small coefficients in values below p. The weighted sum of up to
# 2^SHARED_QUOTIENT_LOG_RELATIONS of them, less K p, is the integer that the primes test.
RELATION_RESIDUAL_BITS = 2 * BITS_PER_VALUE + 2
SHARED_QUOTIENT_LOG_RELATIONS = 24
FINGERPRINT_INTEGER_BITS = (
    RELATION_RESIDUAL_BITS + QUOTIENT_WEIGHT_BITS + SHARED_QUOTIENT_LOG_RELATIONS + 1
)
# Weights that are a tensor of one challenge for each bit of a relation's index, each challenge
# wide enough for the Schwartz-Zippel bound over that many variables.
TENSOR_WEIGHT_BITS = QUOTIENT_WEIGHT_BITS + math.ceil(math.log2(SHARED_QUOTIENT_LOG_RELATIONS))
TENSOR_INTEGER_BITS = (
    RELATION_RESIDUAL_BITS + TENSOR_WEIGHT_BITS * SHARED_QUOTIENT_LOG_RELATIONS + 1
)
SHARED_QUOTIENT_BITS = TENSOR_INTEGER_BITS - (BITS_PER_VALUE - 1)


def primes_log(prime_bits):
    """The logarithm of the number of primes of exactly `prime_bits` bits, by x / (ln x - 1)."""
    count = lambda bits: 2**bits / (bits * math.log(2) - 1)
    return math.log2(count(prime_bits) - count(prime_bits - 1))


def prime_factors_most(integer_bits, prime_bits):
    """The most primes of exactly `prime_bits` bits that divide a nonzero integer below
    2^integer_bits: each is at least 2^(prime_bits - 1)."""
    return integer_bits // (prime_bits - 1)


def primes_error_bits(integer_bits, prime_bits, instances):
    """The bits of soundness of testing a nonzero integer below 2^integer_bits against
    `instances` independent random primes of `prime_bits` bits."""
    return instances * (
        primes_log(prime_bits) - math.log2(prime_factors_most(integer_bits, prime_bits))
    )


# The primes are the shortest that test the identity to the target, since a shorter prime
# leaves room for more terms in a column sum, and the column sums are the route's cost.
FINGERPRINT_PRIME_BITS = min(
    bits
    for bits in range(32, COLUMN_SUM_BITS)
    if primes_error_bits(TENSOR_INTEGER_BITS, bits, FINGERPRINT_INSTANCES)
    >= FINGERPRINT_TARGET_BITS
)
FINGERPRINT_PRIME_BYTES = ceil_div(FINGERPRINT_PRIME_BITS, 8)  # a round's element


def fingerprint_primes_log():
    return primes_log(FINGERPRINT_PRIME_BITS)


def fingerprint_factors(integer_bits):
    return prime_factors_most(integer_bits, FINGERPRINT_PRIME_BITS)


def fingerprint_error_bits(integer_bits, instances):
    """The bits of soundness of testing a nonzero integer below 2^integer_bits against
    `instances` of the route's primes."""
    return primes_error_bits(integer_bits, FINGERPRINT_PRIME_BITS, instances)


# What a product's factors may be. A circuit's multiplications are counted one for each
# product in its curve's formulas, and a formula's factor is often not a value below p but a
# sum or a difference of two, or a multiple by a constant. Whether that needs a reduction of
# its own depends on the route.
#
# Limbs: a coefficient is a sum of limb products, and holds over the integers while it is
# below half the checking field's modulus in magnitude. A top limb is short, so the largest
# coefficient is the one with eight products of whole limbs.
#   - Two values: a quarter of the room, so the factors together may be scaled by up to
#     LIMB_FACTOR_ROOM. A difference is as a value, since its limbs are no larger in
#     magnitude. A sum of two values times a value, or times a difference, fits. So do two
#     sums, with nothing to spare, and with a quotient and carries two bits longer, which are
#     not counted.
#   - A multiple by a constant above that room does not fit, whatever the constant's form:
#     Jubjub's d is -10240/10241, and a relation cleared of its denominator still has
#     constants of 14 bits. So that multiple is reduced first, which is charged as a
#     multiplication of its own. That is high: the reduction is a linear relation, with a
#     limb product for each coefficient where a multiplication has up to nine.
# The Pallas formulas counted above have no factor beyond a sum times a difference, and no
# constant in a factor but 2, so they need nothing more on this route.
def limb_coefficient_most(scale_a, scale_b):
    """The largest coefficient of a product of two factors whose limbs are at most `scale_a`
    and `scale_b` times a value's."""
    top = BITS_PER_VALUE - (MULT_LIMBS - 1) * 29
    limbs = [2**29 - 1] * (MULT_LIMBS - 1) + [2**top - 1]
    return max(
        sum(
            scale_a * limbs[i] * scale_b * limbs[j - i]
            for i in range(MULT_LIMBS)
            if 0 <= j - i < MULT_LIMBS
        )
        for j in range(MULT_COEFFICIENTS)
    )


LIMB_FACTOR_ROOM = 4
JUBJUB_D_CONSTANT_BITS = 14  # 10240 and 10241, of d = -10240/10241
assert limb_coefficient_most(LIMB_FACTOR_ROOM, 1) < (2**64 - 59) / 2
assert limb_coefficient_most(2, 2) < (2**64 - 59) / 2  # two sums
assert limb_coefficient_most(LIMB_FACTOR_ROOM + 1, 1) > (2**64 - 59) / 2
assert limb_coefficient_most(2**JUBJUB_D_CONSTANT_BITS, 1) > 2**64

# Fingerprint: the relation is one integer, tested against the primes, and nothing has to fit
# a word. RELATION_RESIDUAL_BITS allows each factor a sum of two values. A constant of b bits
# in a factor makes the residual, and the step's one quotient, b bits longer, and the primes
# test a longer integer. That costs soundness only through the number of primes that can
# divide it: even a constant of a value's whole width leaves the route's primes as they are.
# So on this route a constant multiple needs no reduction, and Jubjub's d costs nothing but
# the quotient's bits, which are not counted.
assert (
    primes_error_bits(
        TENSOR_INTEGER_BITS + BITS_PER_VALUE, FINGERPRINT_PRIME_BITS, FINGERPRINT_INSTANCES
    )
    >= FINGERPRINT_TARGET_BITS
)

MULT_LIMBS_TERMS = MULT_LIMBS**2 + MULT_COEFFICIENTS  # the limb products and the carry relations
MULT_LIMBS_DIGITS = 2 * VALUE_DIGITS + MULT_COEFFICIENTS * word_digits(MULT_CARRY_BITS)
MULT_FINGERPRINT_DIGITS = VALUE_DIGITS  # the result; the quotient is the step's one
# Digits, and constraint counts, per multiplication; the counts include the range checks'
# products beyond one a digit on the result, the quotient and the carries.
MULT_ROUTES = {
    KishuMulRoute.LIMBS: (
        MULT_LIMBS_DIGITS,
        piop_sum(
            (1, (MULT_LIMBS_TERMS, 2 * MULT_LIMBS**2 + MULT_COEFFICIENTS * (MULT_LIMBS + 3), 0)),
            (2, word_range_piop(BITS_PER_VALUE)),
            (MULT_COEFFICIENTS, word_range_piop(MULT_CARRY_BITS)),
        ),
    ),
    KishuMulRoute.FINGERPRINT: (
        MULT_FINGERPRINT_DIGITS,
        piop_sum(
            # a term in each instance, its three values, and its weight
            (1, (FINGERPRINT_INSTANCES, 3 * FINGERPRINT_INSTANCES, FINGERPRINT_INSTANCES)),
            (1, word_range_piop(BITS_PER_VALUE)),
        ),
    ),
}
# Kishu's arithmetization by multiplication route.
KISHU_ARITH = {
    KishuMulRoute.LIMBS: Arithmetization.KISHU_LIMBS,
    KishuMulRoute.FINGERPRINT: Arithmetization.KISHU_FINGERPRINT,
}
assert tuple(KISHU_ARITH) == tuple(MULT_ROUTES)
KISHU_ARITHS = tuple(KISHU_ARITH.values())
# The multiplication route of each of Kishu's arithmetizations.
KISHU_ROUTE = {arith: route for route, arith in KISHU_ARITH.items()}


def kishu_route(arith):
    return KISHU_ROUTE[arith]


# The curve operations of the Orchard and Ironwood circuits in Kishu's digits, PROVISIONAL:
# counts of Pasta multiplications from straightforward affine formulas, the recovery-circuit
# estimate's, not optimized for this arithmetization and not checked against an
# implementation. An incomplete addition takes one multiplication each for the slope, a
# witness, and the sum's two coordinates. A complete addition takes both slopes with their
# inverses as multiplication checks, the selection between them, the sum's coordinates, and
# the identity cases. A fixed-base multiplication has a window for each w bits of the scalar:
# the window selects one of 2^w fixed points (`selection`) and adds it, by an incomplete
# addition for every window but the last, whose addition is complete.
# The estimate took the Orchard circuit's three-bit windows. Here a selection is cheap beside
# an addition, so wider windows pay. The scalar's bits are divided among the windows as evenly
# as they go, so that the widths differ by at most a bit, which costs less than equal windows
# and a short last one, a selection's cost about doubling with each bit. The number of windows
# is the one of least cost with zero knowledge, for each scalar length and multiplication
# route (FIXED_BASE_WINDOW_CANDIDATES, which `--figures` lists). A
# variable-base multiplication takes 6 multiplications a bit, for a doubling and an addition by
# incomplete additions that share a slope (five) and the bit's choice of sign (one): the
# optimization of Eisenträger, Lauter, and Montgomery, which the Orchard circuit's
# double-and-add uses, computes 2P + Q as (P + Q) + P without the middle point's y-coordinate. Its last bits take 21 each: a doubling, a complete
# addition, and the selection between them. The incomplete additions inside a scalar
# multiplication are sound without assuming that discrete logarithms are hard: the scalar's
# range rules out their exceptional cases, which the Ironwood formalization proves for the
# Orchard circuit. The additions that the argument does not cover are the complete ones here.
# In Sinsemilla an exceptional case is excluded only by a discrete logarithm relation, so each
# of a chunk's two additions carries a check that its operands' x-coordinates differ, by a
# committed inverse of the difference: a chunk takes five multiplications for the two
# incomplete additions, which share a slope as a variable-base bit's do, and two for the checks.
# The scalar's bits are committed. Not counted: a short
# multiplication's sign, and a variable-base multiplication's overflow check.
INCOMPLETE_ADDITION_MULTS = 3
COMPLETE_ADDITION_MULTS = 15
VARIABLE_BASE_MULTS_PER_BIT = 21  # a bit whose addition is complete
VARIABLE_BASE_INCOMPLETE_MULTS_PER_BIT = 6
VARIABLE_BASE_COMPLETE_BITS = 4  # the last bits, as in the Orchard circuit
SINSEMILLA_CHUNK_MULTS = 7  # two incomplete additions sharing a slope, and their two checks


def variable_base_mults(bits, complete=False):
    """A variable-base multiplication's Pasta multiplications over a scalar of `bits` bits;
    with `complete`, as the recovery-circuit estimate had it, every addition complete."""
    last = bits if complete else VARIABLE_BASE_COMPLETE_BITS
    return (
        bits - last
    ) * VARIABLE_BASE_INCOMPLETE_MULTS_PER_BIT + last * VARIABLE_BASE_MULTS_PER_BIT


def fixed_base_mults(windows, multiplications=1, complete=False):
    """The Pasta multiplications of the additions of `multiplications` fixed-base
    multiplications of `windows` windows each: incomplete but for each one's last; with
    `complete`, as the recovery-circuit estimate had them, every addition complete."""
    if complete:
        return multiplications * windows * COMPLETE_ADDITION_MULTS
    return multiplications * (
        windows * INCOMPLETE_ADDITION_MULTS + COMPLETE_ADDITION_MULTS - INCOMPLETE_ADDITION_MULTS
    )


ESTIMATE_WINDOW_BITS = 3  # the recovery-circuit estimate's fixed-base windows, Orchard's
SHORT_SCALAR_BITS = 64
CURVE_OPERATIONS = (
    "incomplete_addition",
    "complete_addition",
    "fixed_base_full",
    "fixed_base_short",
    "variable_base_full",
)
FIXED_BASE_SCALAR_BITS = {"fixed_base_full": BITS_PER_VALUE, "fixed_base_short": SHORT_SCALAR_BITS}


MAX_WINDOW_BITS = 14  # the widest window tried
# A fixed-base multiplication's windows trade digits against cost: wider windows mean fewer
# additions, so fewer digits, and larger tables. Which trade is best depends on what a digit
# is worth to the transaction around the circuit: nothing while the circuit fits its steps,
# and a step's merge, or a shorter step's mask, where fewer digits save one. So a Kishu
# configuration chooses among alternatives of each application that has such multiplications
# (ALTERNATIVES), one for each price of a digit in DIGIT_PRICES, in doodads: at a price the
# windows are those of least cost with the price added for each digit. Price 0 is the
# circuit's own least cost, the default that the circuits page describes; the last price is
# high enough to give the fewest digits. The alternatives are the lower convex hull of the
# trade, which is every choice that is best at some price.
# Only Kishu has the trade. The Boolean circuits and BitZ are counted in one unit, which is
# both size and work, so their windows of fewest units (and_logic_windows) are the best at any
# step size. The arithmetizations whose witness values are field elements keep the circuits' own
# three-bit windows.
DIGIT_PRICES = (0, 1, 2, 4, 8, 16, 32, 64, 10**6)
DIGIT_PRICE = 0  # the price in force while a circuit is sized; set by digit_price()


@contextlib.contextmanager
def digit_price(price):
    """Size circuits at a digit's price within the block."""
    global DIGIT_PRICE
    before, DIGIT_PRICE = DIGIT_PRICE, price
    try:
        yield
    finally:
        DIGIT_PRICE = before


def fixed_base_widths(bits, windows):
    """The widths of `windows` windows over a scalar of `bits` bits, as even as they go."""
    width, wider = divmod(bits, windows)
    return {w: n for w, n in ((width + 1, wider), (width, windows - wider)) if n}


def curve_counts(name, route, windows=None):
    """A curve operation's Pasta multiplications, its fixed-base windows as a count for each
    width, and its committed scalar bits, by multiplication route."""
    if name == "incomplete_addition":
        return INCOMPLETE_ADDITION_MULTS, {}, 0
    if name == "complete_addition":
        return COMPLETE_ADDITION_MULTS, {}, 0
    if name == "variable_base_full":
        return variable_base_mults(BITS_PER_VALUE), {}, BITS_PER_VALUE
    bits = FIXED_BASE_SCALAR_BITS[name]
    windows = windows or fixed_base_windows_at(route, name, DIGIT_PRICE)
    return fixed_base_mults(windows), fixed_base_widths(bits, windows), bits


def curve_operation(name, route, windows=None):
    """A curve operation's digits and constraint counts in Kishu, by multiplication route."""
    mults, widths, bits = curve_counts(name, route, windows)
    mult_digits, mult_piop = MULT_ROUTES[route]
    return (
        mults * mult_digits + sum(n * selection(w)[0] for w, n in widths.items()) + bits,
        piop_sum((mults, mult_piop), *((n, selection(w)[1]) for w, n in widths.items())),
    )


FIXED_BASE_WINDOW_CANDIDATES = {
    route: {
        name: {
            windows: doodads(*curve_operation(name, route, windows), True)
            for windows in range(ceil_div(bits, MAX_WINDOW_BITS), bits + 1)
        }
        for name, bits in FIXED_BASE_SCALAR_BITS.items()
    }
    for route in MULT_ROUTES
}


@functools.lru_cache(maxsize=None)
def fixed_base_windows_at(route, name, price):
    """The number of windows of a fixed-base multiplication of least cost at a digit's price:
    its own doodads with zero knowledge, plus `price` doodads for each of its digits."""
    costs = FIXED_BASE_WINDOW_CANDIDATES[route][name]
    return min(
        costs,
        key=lambda windows: costs[windows] + price * curve_operation(name, route, windows)[0],
    )


# The recovery circuit has five fixed-base multiplications. In Kishu's digits each takes the
# route's windows in place of the estimate's, so it has fewer additions than RECOVERY_MULTS
# counts, and its windows' selections are charged.
RECOVERY_FIXED_BASE_MULTIPLICATIONS = 5


def recovery_kishu_windows(route):
    """The recovery circuit's fixed-base windows in Kishu, as a count for each width."""
    widths = curve_counts("fixed_base_full", route)[1]
    return {w: RECOVERY_FIXED_BASE_MULTIPLICATIONS * n for w, n in widths.items()}


# A column sum is exact as one claim in the 64-bit field if it cannot wrap around the modulus.
# Each of its terms is a row's weight, which is below the prime, times a committed digit. Where
# the digits are bits, as Tanuki's are, a sum of 2^COLUMN_TERMS_LOG_BITS terms is below the
# modulus. Kishu's digits are signed and reach DIGIT_MAX in magnitude, so its sums have fewer
# terms, 2^COLUMN_TERMS_LOG_KISHU, and stay below half the modulus in magnitude.
FP64_MODULUS = 2**64 - 59
COLUMN_TERMS_LOG_BITS = COLUMN_SUM_BITS - FINGERPRINT_PRIME_BITS
COLUMN_TERMS_LOG_KISHU = (
    COLUMN_TERMS_LOG_BITS - 1 - math.ceil(math.log2(DIGIT_MAX[LatticeVariant.KISHU]))
)
assert (2**FINGERPRINT_PRIME_BITS - 1) * 2**COLUMN_TERMS_LOG_BITS < FP64_MODULUS
assert (
    2
    * (2**FINGERPRINT_PRIME_BITS - 1)
    * 2**COLUMN_TERMS_LOG_KISHU
    * DIGIT_MAX[LatticeVariant.KISHU]
    < FP64_MODULUS
)


# How many terms a sum has is a trade between the prover and the verifier. The prover commits
# a sum for each column, so longer columns are fewer sums. The verifier computes a weight for
# each row and evaluates the weights where the opening is checked, and it computes a weight for
# each column and multiplies it into that column's sum: FINGERPRINT_ROW_MULTS multiplications
# a row and FINGERPRINT_COLUMN_MULTS a column, for each instance. Those counts are from how
# the claim has to be checked, not from an implementation.
#   - Where a merge verifies the step, the multiplications are in its circuit, at the cost of
#     a multiplication in the checking field's extension, which is what the model charges a
#     round of an instance's sum-check. Each step takes the grid that costs it fewest digits.
#     This assumes that the merge does the work itself. It is linear work, which an
#     accumulation scheme might defer to the decider; whether it can is not worked out.
#   - Where a proof is verified natively, the multiplications are a small part of the
#     verifier's time at any length that keeps a sum exact (the guard
#     `column_sum_verifier_share`), so the columns are as long as exactness allows.
FINGERPRINT_ROW_MULTS = 2
FINGERPRINT_COLUMN_MULTS = 2


def fingerprint_sums_at(log_len, log_terms):
    """The route's column sums for 2^log_len digits in columns of 2^log_terms terms, over its
    instances."""
    return FINGERPRINT_INSTANCES * math.ceil(2 ** (log_len - log_terms))


def fingerprint_rows_at(log_terms):
    """The row weights for columns of 2^log_terms terms, over the route's instances."""
    return FINGERPRINT_INSTANCES * 2**log_terms


def fingerprint_exact_terms_log(log_len, cap):
    """The longest columns that keep a sum exact: 2^cap terms, or the whole length."""
    return min(cap, math.floor(log_len))


def fingerprint_sums(log_len, cap):
    """The route's column sums for 2^log_len digits verified natively."""
    return fingerprint_sums_at(log_len, fingerprint_exact_terms_log(log_len, cap))


def fingerprint_row_weights(log_len, cap):
    """The row weights that a native verifier computes for 2^log_len digits."""
    return fingerprint_rows_at(fingerprint_exact_terms_log(log_len, cap))


def tanuki_fingerprint_sums(log_len):
    """The column sums on Tanuki's fingerprint route, for a witness of 2^log_len bits. Tanuki
    is one proof, verified natively."""
    return fingerprint_sums(log_len, COLUMN_TERMS_LOG_BITS)


def kishu_fingerprint_proof_sums(log_len):
    """The column sums on Kishu's fingerprint route for one proof with no proof-carrying data,
    verified natively."""
    return fingerprint_sums(log_len, COLUMN_TERMS_LOG_KISHU)


def kishu_fingerprint_sums_digits(sums):
    """The digits that the route commits beside the circuits: the column sums and the shared
    quotient."""
    return sums * word_digits(COLUMN_SUM_BITS) + word_digits(SHARED_QUOTIENT_BITS)


def kishu_fingerprint_sums_range_mults(sums):
    """The column sums' range checks beyond one product a digit, in word multiplications."""
    return piop_word_mults(
        (
            sums * word_range_products(COLUMN_SUM_BITS) + word_range_products(SHARED_QUOTIENT_BITS),
            0,
            0,
        )
    )


def kishu_fingerprint_merge_mults(log_len, log_terms):
    """The multiplications in a merge's circuit for the route's weights, for a step of
    2^log_len digits in columns of 2^log_terms terms."""
    return FINGERPRINT_ROW_MULTS * fingerprint_rows_at(
        log_terms
    ) + FINGERPRINT_COLUMN_MULTS * fingerprint_sums_at(log_len, log_terms)


def kishu_fingerprint_shape_digits(log_len, log_terms, hp):
    """The digits that a grid's shape sets for a step that a merge verifies: the column sums,
    and the merge's multiplications for the weights."""
    return kishu_fingerprint_sums_digits(
        fingerprint_sums_at(log_len, log_terms)
    ) + kishu_fingerprint_merge_mults(log_len, log_terms) * e_mult_digits(hp)


@functools.lru_cache(maxsize=None)
def kishu_fingerprint_step_terms_log(log_len, hp):
    """The logarithm of a column's terms in the grid that costs a merged step fewest digits,
    among those that keep a sum exact."""
    return min(
        range(fingerprint_exact_terms_log(log_len, COLUMN_TERMS_LOG_KISHU) + 1),
        key=lambda log_terms: kishu_fingerprint_shape_digits(log_len, log_terms, hp),
    )


def kishu_fingerprint_step_sums(log_len, hp):
    """The column sums on Kishu's fingerprint route for a step that a merge verifies."""
    return fingerprint_sums_at(log_len, kishu_fingerprint_step_terms_log(log_len, hp))


def kishu_fingerprint_step_digits(log_len, hp):
    return kishu_fingerprint_sums_digits(kishu_fingerprint_step_sums(log_len, hp))


def kishu_fingerprint_step_range_mults(log_len, hp):
    return kishu_fingerprint_sums_range_mults(kishu_fingerprint_step_sums(log_len, hp))


def kishu_fingerprint_step_merge_mults(log_len, hp):
    return kishu_fingerprint_merge_mults(log_len, kishu_fingerprint_step_terms_log(log_len, hp))


def kishu_fingerprint_proof_digits(log_len):
    return kishu_fingerprint_sums_digits(kishu_fingerprint_proof_sums(log_len))


def kishu_fingerprint_proof_range_mults(log_len):
    return kishu_fingerprint_sums_range_mults(kishu_fingerprint_proof_sums(log_len))


# The unit of an arithmetization's bits: committed bits for BitZ and Kishu, and otherwise
# the arithmetization's own unit.
BITS_UNIT = {
    Arithmetization.PASTA: CostUnit.PASTA,
    Arithmetization.FIELD64: CostUnit.FIELD64,
    Arithmetization.FIELD128: CostUnit.FIELD128,
    Arithmetization.BOOLEAN: CostUnit.BOOLEAN,
    Arithmetization.BITZ: CostUnit.BITS,
    **{a: CostUnit.BITS for a in KISHU_ARITHS},
}


def bits_unit(field):
    return BITS_UNIT[field]


def logic_unit(field):
    """The unit that counts `field`'s hashing and bit logic. Kishu's is its committed digits.
    BitZ's is the AND gates of a Boolean circuit: its hybrid SNARK proves bit logic over the
    binary field, where XOR is linear and free and each AND gate is one committed bit, and
    keeps the integers for arithmetic (the BitZ paper's Section 2.4.1 and Table 14)."""
    return CostUnit.BOOLEAN if field == Arithmetization.BITZ else bits_unit(field)


class Op(enum.Enum):
    """An operation that the statements' circuits are made of. A circuit is counted as a list
    of its operations, each a number of times, and no circuit is counted as another with
    operations taken away."""

    BLAKE2B = "a BLAKE2b compression"
    BLAKE3 = "a BLAKE3 compression, outside a Merkle path"
    SHA256 = "a SHA-256 compression"
    BLAKE2S = "a BLAKE2s compression"
    CHACHA20 = "a ChaCha20 block, with the XOR of 52 bytes of its output"
    CHUNK = "a Sinsemilla chunk, with its exception-excluding addition"
    FIXED_BASE = "a full-width fixed-base multiplication"
    VARIABLE_BASE = "a full-width variable-base multiplication"
    POSEIDON_PALLAS = "a Poseidon permutation over Pallas's base field"
    ADDITION = "a single complete addition"
    REDUCTION = "a reduction of a hash output"
    FIELD_MULT = "a multiplication over Pallas's base field"
    FIXED_BASE_JUBJUB = "a full-width fixed-base multiplication on Jubjub"
    VARIABLE_BASE_JUBJUB = "a variable-base multiplication on Jubjub by an incoming viewing key"
    PEDERSEN_CHUNK = "a Pedersen hash's chunk of three bits, with its addition"
    JUBJUB_ADDITION = "a single complete addition on Jubjub"
    JUBJUB_DOUBLING = "a single doubling on Jubjub"
    JUBJUB_MULT = "a multiplication over Jubjub's base field"
    CIPHERTEXT_LEAF = "the hash of a leaf that holds a commitment with the start of its ciphertext"
    CIPHERTEXT_RHO_LEAF = "the hash of such a leaf that holds the note's rho as well"
    FROZEN_PATH = "a Merkle path in a frozen tree"
    FROZEN_PATH_BARE = "a Merkle path in a frozen tree, from a leaf that is not hashed"
    LIVE_PATH = "a Merkle path in a tree that still grows"
    RANGE_VALUE = "a range check of a 64-bit value"
    RANGE_FIELD = "a range check of a field element's width"


def ops_sum(*terms):
    """The operations of several parts, each taken a number of times: (times, part), ..."""
    total = {}
    for times, part in terms:
        for op, n in part.items():
            total[op] = total.get(op, 0) + times * n
    return total


# The nullifier's PRF is a Poseidon over Pallas's base field: width 3, 8 full and 56 partial
# rounds, x^5. Its 80 S-boxes are 240 multiplications, and Ragu's gadget for it over its
# native field measures 288 gates with its linear layers. Where Pallas is emulated a linear
# layer's multiplication by a full-width constant still needs a reduction, so all 288 are
# counted as multiplications, and 240 is the floor.
NULLIFIER_POSEIDON_MULTS = 288


def ops_field_mults(part, windows, complete):
    """The multiplications over Pallas's base field of a part's operations, with `windows`
    windows in each fixed-base multiplication. With `complete`, every addition is a complete
    one, as the recovery-circuit estimate had them; without, the additions inside a scalar
    multiplication are incomplete but for its last, and a Sinsemilla chunk's are
    exception-excluding."""
    return (
        fixed_base_mults(windows, part.get(Op.FIXED_BASE, 0), complete)
        + part.get(Op.VARIABLE_BASE, 0) * variable_base_mults(BITS_PER_VALUE, complete)
        + part.get(Op.CHUNK, 0) * (COMPLETE_ADDITION_MULTS if complete else SINSEMILLA_CHUNK_MULTS)
        + part.get(Op.POSEIDON_PALLAS, 0) * NULLIFIER_POSEIDON_MULTS
        + part.get(Op.ADDITION, 0) * COMPLETE_ADDITION_MULTS
        + part.get(Op.FIELD_MULT, 0)
    )


# Jubjub's arithmetic, in multiplications over its base field, which is the scalar field of
# BLS12-381 and 255 bits as Pallas's is. They are counted from the curve's formulas in affine
# coordinates with each result witnessed, as the specification's circuit has them, and not
# from that circuit's constraint counts, which are of another arithmetization and count a
# bit's constraint as a multiplication's. A complete addition on the twisted Edwards form is
# six products and a doubling five: for an addition, T = (u1 + v1) (v2 - a u2), A = u1 v2,
# B = v1 u2, C = (d A) B, (1 + C) u3 = A + B, and (1 - C) v3 = T - A + a B. One factor, d A,
# is a multiple by the curve's constant d. Where a product's factors have to fit the limbs,
# that multiple is reduced first, at one multiplication more; where the relation is tested
# as an integer, it is not (the notes on what a product's factors may be). An addition on
# the Montgomery form, which a Pedersen hash uses within a segment, is three and incomplete.
# A variable-base multiplication doubles and conditionally adds for each bit of an incoming
# viewing key, which has 251: two to select the addend, the addition, and the doubling. A
# fixed-base multiplication has an addition for each window. A Pedersen chunk looks one of
# four points up by two bits and negates it by a third, which a prime field does in two
# multiplications, and adds it.
JUBJUB_ADDITION_PRODUCTS, JUBJUB_DOUBLING_PRODUCTS, MONTGOMERY_ADDITION_MULTS = 6, 5, 3
JUBJUB_IVK_BITS = 251
PEDERSEN_CHUNK_BITS = 3
PEDERSEN_LOOKUP_MULTS = 2


def ops_jubjub_mults(part, windows, lookups_as_mults, constant_reduced):
    """The multiplications over Jubjub's base field of a part's operations, with `windows`
    windows in each fixed-base multiplication. With `lookups_as_mults` a Pedersen chunk's
    lookup is multiplications too, as in a prime field's arithmetization; without, it is a
    selection that the arithmetization charges by itself. With `constant_reduced` an
    addition's and a doubling's multiple by the curve's constant is reduced first."""
    more = 1 if constant_reduced else 0
    addition, doubling = JUBJUB_ADDITION_PRODUCTS + more, JUBJUB_DOUBLING_PRODUCTS + more
    chunk = MONTGOMERY_ADDITION_MULTS + (PEDERSEN_LOOKUP_MULTS if lookups_as_mults else 0)
    return (
        part.get(Op.FIXED_BASE_JUBJUB, 0) * windows * addition
        + part.get(Op.VARIABLE_BASE_JUBJUB, 0) * JUBJUB_IVK_BITS * (2 + addition + doubling)
        + part.get(Op.JUBJUB_ADDITION, 0) * addition
        + part.get(Op.JUBJUB_DOUBLING, 0) * doubling
        + part.get(Op.PEDERSEN_CHUNK, 0) * chunk
        + part.get(Op.JUBJUB_MULT, 0)
    )


# The recovery circuit, ZIP 2005's Recovery Statement, in two parts. A recovery transaction
# that spends several notes with one incoming viewing key need prove the authorization up to
# ivk once. That part is the key's: the three BLAKE2b compressions of the key derivations and
# the one of the internal rivk, the BLAKE3 compression of the quantum key in its signature of
# knowledge, Commit^ivk's 51 Sinsemilla chunks, two fixed-base multiplications, [ask] G and
# [rivk] R, and four of the six reductions of PRF outputs. The rest is a note's: three BLAKE2b
# compressions (psi, and rcm's two), NoteCommit's 109 chunks, three fixed-base
# multiplications ([rcm] R, [alpha] G, and the nullifier's [(PRF^nf + psi) mod q] K), the
# variable-base multiplication [ivk] g_d, the nullifier's Poseidon, two single complete
# additions (of [alpha] G to ak for rk, and of cm in the nullifier), two reductions, and the
# Merkle path. A node proves the key's part and passes ivk in its header to the notes' nodes,
# so the link costs nothing more.
RECOVERY_KEY = {
    Op.BLAKE2B: 4,
    Op.BLAKE3: 1,
    Op.CHUNK: 51,
    Op.FIXED_BASE: 2,
    Op.REDUCTION: 4,
}
RECOVERY_NOTE = {
    Op.BLAKE2B: 3,
    Op.CHUNK: 109,
    Op.FIXED_BASE: 3,
    Op.VARIABLE_BASE: 1,
    Op.POSEIDON_PALLAS: 1,
    Op.ADDITION: 2,
    Op.REDUCTION: 2,
    Op.FROZEN_PATH: 1,
}
RECOVERY = ops_sum((1, RECOVERY_KEY), (1, RECOVERY_NOTE))
assert RECOVERY[Op.FIXED_BASE] == RECOVERY_FIXED_BASE_MULTIPLICATIONS
assert (RECOVERY[Op.BLAKE2B], RECOVERY[Op.CHUNK]) == (7, 160)
RECOVERY_ESTIMATE_WINDOWS = ceil_div(BITS_PER_VALUE, ESTIMATE_WINDOW_BITS)
# The circuit's multiplications over a prime field, at the estimate's three-bit windows.
RECOVERY_MULTS = ops_field_mults(RECOVERY, RECOVERY_ESTIMATE_WINDOWS, False)
RECOVERY_CURVE_PASTA = (
    16_100  # the multiplications as native gates, with the selectors and identity cases
)
RECOVERY_MULT = {
    Arithmetization.FIELD64: 1_100,
    Arithmetization.FIELD128: 700,
    Arithmetization.BITZ: BITZ_GATE_BITS,
    **{a: MULT_ROUTES[kishu_route(a)][0] for a in KISHU_ARITHS},
}
# The recovery circuit's Merkle path is in the pool's frozen tree, which is rehashed and need
# be no deeper than its commitments fill. The tree is assumed to have 27 levels at the freeze
# (the user, 2026-11-28; a node at height 3,619,230 has about 1.4 million Ironwood
# commitments, 50.5 million Orchard ones, and 74.0 million Sapling ones, so 2^20.4, 2^25.6,
# and 2^26.1). The path costs below are for 32 levels and the leaf, PATH_HASHES hashes, and
# the recovery circuit's is that scaled to its own levels and the leaf.
PATH_HASHES = 33
RECOVERY_TREE_HEIGHT = 27
RECOVERY_PATH_HASHES = RECOVERY_TREE_HEIGHT + 1
RECOVERY_PATH_POSEIDON = {
    Arithmetization.PASTA: 9_500,
    Arithmetization.FIELD64: 15_600,
    Arithmetization.FIELD128: 15_600,
}
RECOVERY_PATH_BLAKE3 = {
    CostUnit.PASTA: 33 * BLAKE3_GATES,
    CostUnit.FIELD64: 33 * BLAKE3_GATES,
    CostUnit.FIELD128: 33 * BLAKE3_GATES,
    CostUnit.BOOLEAN: 33 * BLAKE3_ANDS,
    CostUnit.BITS: 33 * BLAKE3_BITS,
}
BOOL_REDUCTION = 1.5  # the Montgomery reduction, as a multiple of the product
BOOL_STEP_BITS = 2**22


# A static cap for the recovery circuit's Merkle path (the user and Jack Grigg, Zcon3). The
# tree is frozen before the Recovery Statement is switched on. So the nodes at some depth are
# a fixed public table, the cap. The path's levels above the cap become one selection from it
# by the position's top bits, as a Sinsemilla chunk selects a generator.
#   - In a gate or Boolean arithmetization the selection is the subset products of the index
#     bits, 2^k - k - 1 of them for k levels, of which the node is free linear forms.
#   - In Kishu the index bits are split into two halves. The subset products within a half
#     are committed, at one term and three small nonzeros each, as in a chunk. Each product
#     across the halves is a term with a field constant. There is one such constraint for
#     each 64-bit limb of the node. A limb is compared in F_q, which is sound when every cap
#     limb is at least 2^64 - q and below q; the tree is rehashed under another
#     personalization otherwise.
# Each arithmetization takes the depth that costs it least. Kishu's is chosen at the masked
# rate of a step of 2^22 digits, with a digit's range check at one product; the choice moves
# little with the step.
CAP_LIMBS = 4


def kishu_cap_selection(levels, limbs=CAP_LIMBS):
    """(committed products, terms across the halves) of Kishu's selection from a cap of
    2^levels nodes, each a digest of `limbs` limbs: CAP_LIMBS for 32 bytes."""
    high, low = (levels + 1) // 2, levels // 2
    return (2**high - 1 - high) + (2**low - 1 - low), limbs * (2**high - 1) * (2**low - 1)


def kishu_cap_piop(levels, limbs=CAP_LIMBS):
    committed, terms = kishu_cap_selection(levels, limbs)
    return (committed + terms, 3 * committed, terms)


def kishu_cap_work(levels, digit, limbs=CAP_LIMBS):
    """Prover work of Kishu's selection at `digit` word multiplications a committed digit."""
    return kishu_cap_selection(levels, limbs)[0] * digit + piop_word_mults(
        kishu_cap_piop(levels, limbs)
    )


def gate_cap_selection(levels):
    return 2**levels - levels - 1


KISHU_CAP_DIGIT_WORD_MULTS = (
    ajtai_per_coefficient(
        LatticeVariant.PASTA_Q64,
        True,
        DEFAULT_FLOOR,
        log_n=22,
        digit_max=DIGIT_MAX[LatticeVariant.KISHU],
    )
    / DIGITS[LatticeVariant.PASTA_Q64]
    + RANGE_PRODUCT_WORD_MULTS
    + WITNESS_DIGIT_WORD_MULTS
)
KISHU_COMPRESSION_WORD_MULTS = BLAKE3_BITS * KISHU_CAP_DIGIT_WORD_MULTS + piop_word_mults(
    BLAKE3_PIOP
)
RECOVERY_CAP_LEVELS_KISHU = max(
    range(RECOVERY_TREE_HEIGHT + 1),
    key=lambda k: k * KISHU_COMPRESSION_WORD_MULTS - kishu_cap_work(k, KISHU_CAP_DIGIT_WORD_MULTS),
)


def recovery_cap_levels(field, hp):
    """The cap's depth for `field` under policy `hp`: the one that leaves the path cheapest."""
    if field in KISHU_ARITHS:
        return kishu_cap_levels(hp)
    per_hash = path_cost(field, hp) / PATH_HASHES
    return max(range(RECOVERY_TREE_HEIGHT + 1), key=lambda k: k * per_hash - gate_cap_selection(k))


def recovery_path(field, hp, leaf_hashed=True):
    """The recovery circuit's Merkle path in the unit of `field`'s arithmetization: the leaf
    and the levels below the cap, hashed, and the selection from the cap. Without
    `leaf_hashed` the leaf is the path's first node as it stands, and only the levels are
    hashed."""
    levels = recovery_cap_levels(field, hp)
    hashes = RECOVERY_PATH_HASHES - levels - (0 if leaf_hashed else 1)
    hashed = hashes * path_cost(field, hp) / PATH_HASHES
    if field in KISHU_ARITHS:
        return hashed + kishu_cap_selection(levels, cap_limbs(hp))[0]
    return hashed + gate_cap_selection(levels)


# The recovery circuit's fixed-base multiplications in the arithmetizations whose bit logic
# is AND gates, the Boolean circuits' and BitZ's. Selecting one of 2^w fixed points costs
# only the subset products of the window's bits, 2^w - 1 - w AND gates shared by every bit of
# both coordinates, each of which is then an XOR of products. That is cheap beside a complete
# addition, so these configurations take wide windows as Kishu's do: the scalar's bits divided among
# the windows as evenly as they go, and the number of windows of least cost, with no window
# wider than MAX_WINDOW_BITS. The cap stands in for a cost that the count of AND gates does
# not see: at w bits each coordinate bit is an XOR of up to 2^w terms, which a prover has to
# evaluate, and without the cap the count would keep rewarding wider windows.
AND_LOGIC_ARITHS = (Arithmetization.BOOLEAN, Arithmetization.BITZ)


def and_selection(window_bits):
    """AND gates to select one of 2^window_bits fixed points by a window's bits."""
    return 2**window_bits - 1 - window_bits


def recovery_mult(field):
    """A Pasta multiplication of the recovery circuit in `field`'s unit, off Kishu."""
    if field == Arithmetization.PASTA:
        # the estimate's native gates over its multiplications, which had every addition complete
        return RECOVERY_CURVE_PASTA / ops_field_mults(RECOVERY, RECOVERY_ESTIMATE_WINDOWS, True)
    if field == Arithmetization.BOOLEAN:
        return (1 + BOOL_REDUCTION) * mult_ands(255)
    return RECOVERY_MULT[field]


def and_logic_window_candidates(field):
    """The cost of a full-width fixed-base multiplication in `field`'s unit, by its number of
    windows."""
    mult = recovery_mult(field)
    return {
        windows: fixed_base_mults(windows) * mult
        + sum(n * and_selection(w) for w, n in fixed_base_widths(BITS_PER_VALUE, windows).items())
        for windows in range(ceil_div(BITS_PER_VALUE, MAX_WINDOW_BITS), BITS_PER_VALUE + 1)
    }


def and_logic_windows(field):
    """The recovery circuit's fixed-base windows in `field`, as a count for each width."""
    costs = and_logic_window_candidates(field)
    widths = fixed_base_widths(BITS_PER_VALUE, min(costs, key=costs.get))
    return {w: RECOVERY_FIXED_BASE_MULTIPLICATIONS * n for w, n in widths.items()}


def path_cost(field, hp):
    """One Merkle path check, 32 levels and the leaf, in the unit of `field`'s
    arithmetization: hashed under policy `hp` where the field has a Poseidon, by BLAKE3 in
    the bit arithmetizations under either."""
    if hp == HashPolicy.POSEIDON and field in RECOVERY_PATH_POSEIDON:
        return RECOVERY_PATH_POSEIDON[field]
    return PATH_HASHES * study_cost(field, hp, "node")


# The IronwoodJoinSplit spends notes of the Ironwood pool, whose tree is not frozen: notes are
# still added to it. So no level of an input's path can be selected from a static cap, and the
# tree has to have room for the notes to come: 32 levels (the user, 2026-12-09), as the Orchard
# tree has. A level costs the circuit a hash for each input, under 1% of it. The bound below is
# of how long the levels would last at a load that the user takes as very conservative, since a
# chain with such blocks would also have changed the circuit or the pool.
IRONWOOD_JOINSPLIT_TREE_HEIGHT = 32
TREE_BOUND_BLOCK_BYTES, TREE_BOUND_BLOCK_S = 100e6, 10


def ironwood_joinsplit_path(field, hp):
    """An IronwoodJoinSplit input's Merkle path in the unit of `field`'s arithmetization: the
    leaf and every level, hashed."""
    return (IRONWOOD_JOINSPLIT_TREE_HEIGHT + 1) * path_cost(field, hp) / PATH_HASHES


# ---- The hardware wallet's part of the Recovery Statement, as applications ----------------
# ZIP 2005's SoK^qsk is made on the device that holds qsk (its Option A), and the host's
# Recovery Statement proves the rest. Two shapes of that part are priced as applications on
# their own, under either hash policy, since their hash is the scheme's and not the page's:
#   - the device's own statement, one BLAKE3 compression for H^qk(qsk) = qk with the linking
#     commitment left out, for a device that proves it as a leaf of the same proof system;
#   - a leanSPHINCS verifier, for a device that signs SigHash with the stateless hash-based
#     signature of post-quantum Ethereum (EthLib's Cryptography/Sphincs module; EIP-8288 and
#     the draft EIP of ethereum/EIPs#12672), the host proving the verification with the
#     signature and the public key as witnesses. The counts are sphincs.art's pruned key of
#     lifetime 2^30 (TomWambsgans/sphincs.art at 8157875, scripts/scheme.py --json: one tree
#     of height 26 with a kept subtree of height 12, WOTS+C with 64 chains of 4 positions and
#     target sum 128, 8 forest coordinates), 262 Keccak-f[1600] permutations or 298 BLAKE2s
#     compressions, with the 4,276-byte signature as committed input bits; the signer grinds
#     2^(26 - 12) digests per signature, and the key's proved lifetime is 126,900 signatures,
#     one per recovery transaction. The layered forest key of the same lifetime verifies in
#     408 or 462 with a 6,332-byte signature, and Ethereum's provisional set, with FORS of 24
#     trees of height 10 in place of the forest, in 515 with 7,740 bytes.
# XOR is not free in a digit arithmetization or over a prime field. Keccak-f costs its 24
# rounds of committed lanes: in theta a parity lane and a carry lane a column, then the 25
# lanes after theta, each the XOR of its lane and two parities; and chi's 25 output lanes,
# each bit certified by a'' ⊕ b0 = (1 - b1) b2 with no AND digit (KECCAK_PIOP below). Beside it a BLAKE2s compression is ten rounds of
# BLAKE3's G function. In a Boolean circuit with XOR free Keccak-f is chi's 38,400 ANDs and
# BLAKE2s its additions.
BLAKE2S_ROUNDS = 10
BLAKE2S_BITS = blake2or3_bits(BLAKE2S_ROUNDS, 32, 33, 34, BLAKE2_CHAIN_WORDS)
BLAKE2S_ANDS = BLAKE2S_ROUNDS * 8 * BLAKE2OR3_G_ADDITIONS * 31
BLAKE2S_PIOP = blake2or3_piop(BLAKE2S_ROUNDS, 32, "blake2")
# A BLAKE2s compression in a prime field's R1CS is the Sapling circuit's count: 21,006
# constraints, which are 262 for each of its 80 G functions and the rest for its output. That
# count is of a field of 255 bits and of a message's first block, where the chaining words are
# constants. It is taken here for every prime field and for a block at any position, which is
# an approximation (the user, 2026-12-31).
BLAKE2S_GATES = 21_006
# Natively a BLAKE2s compression is not measured. It is ESTIMATED from BLAKE3's by the ratio of
# their rounds, ten to seven (the user, 2026-12-31: "For now just estimate that as 10/7 times
# BLAKE3"). The two have the same G function, and a block and a state of the same sizes.
BLAKE3_ROUNDS = 7
BLAKE3_NATIVE = 200  # word multiplications per compression natively, about 70 ns at 3e9
BLAKE2S_NATIVE = BLAKE3_NATIVE * BLAKE2S_ROUNDS / BLAKE3_ROUNDS
# A BLAKE2s compression's share of a Flock witness, as BLAKE3_ANDS_PADDED is BLAKE3's. Flock has
# no BLAKE2s circuit, so the block is ESTIMATED from the layout of its BLAKE3 one: the carries,
# two of a G function's words committed, and the inputs and outputs. With BLAKE2s's ten rounds
# that is about 21,400 bits, which is over 2^14, so the block is 2^15 (the user, 2026-12-31).
# It may be conservative: a circuit that is written for BLAKE2s might commit fewer bits.
FLOCK_BLAKE3_BITS = 15409  # the bits of Flock's BLAKE3 block that are used
BLAKE2S_FLOCK_BITS = (
    BLAKE2S_ANDS
    + 2 * 32 * 8 * BLAKE2S_ROUNDS
    + (FLOCK_BLAKE3_BITS - BLAKE3_ANDS - 2 * 32 * 8 * BLAKE3_ROUNDS)
)
BLAKE2S_ANDS_PADDED = 2**15
assert BLAKE3_ANDS_PADDED < BLAKE2S_FLOCK_BITS <= BLAKE2S_ANDS_PADDED
# The Boolean families' own hash: the binary-field family's, BitZ's, and Flock-Akita's. Their
# implementations hash with BLAKE3, and their measurements are of it. A configuration of theirs
# under BLAKE2s is ESTIMATED from the one under BLAKE3: its AND gates are counted, its block
# in a Flock witness is the estimate above, and its native cost is 10/7 of BLAKE3's. The hash
# in force while such a configuration is priced is BOOLEAN_POLICY, which boolean_hash() sets.
BOOLEAN_HASHES = {
    HashPolicy.BLAKE3: {
        "ands": BLAKE3_ANDS,
        "block": BLAKE3_ANDS_PADDED,
        "native": BLAKE3_NATIVE,
        "label": "",
    },
    HashPolicy.BLAKE2S: {
        "ands": BLAKE2S_ANDS,
        "block": BLAKE2S_ANDS_PADDED,
        "native": BLAKE2S_NATIVE,
        "label": ", BLAKE2s (estimated from BLAKE3)",
    },
}
# BLAKE3 is last, so that a name that a generation loop leaves behind has the value that it had
# when the loop ran for BLAKE3 alone.
BOOLEAN_POLICIES = (HashPolicy.BLAKE2S, HashPolicy.BLAKE3)
BOOLEAN_POLICY = HashPolicy.BLAKE3


@contextlib.contextmanager
def boolean_hash(policy):
    """Price the Boolean families' own hashing under the policy within the block."""
    global BOOLEAN_POLICY
    before, BOOLEAN_POLICY = BOOLEAN_POLICY, policy
    try:
        yield
    finally:
        BOOLEAN_POLICY = before


def boolean_ands():
    """The AND gates of a compression of the Boolean families' hash in force."""
    return BOOLEAN_HASHES[BOOLEAN_POLICY]["ands"]


def boolean_block():
    """That compression's share of a Flock witness."""
    return BOOLEAN_HASHES[BOOLEAN_POLICY]["block"]


def boolean_native():
    """Its word multiplications natively."""
    return BOOLEAN_HASHES[BOOLEAN_POLICY]["native"]


def boolean_label():
    """What a configuration's label says of the hash in force, where it is not BLAKE3."""
    return BOOLEAN_HASHES[BOOLEAN_POLICY]["label"]


# A ChaCha20 block (RFC 8439), counted as BLAKE2s's compression is, since a quarter-round is
# BLAKE2's G function without its two additions of message words: four additions of two words,
# four XORs in two chains of two, and rotations, which are wiring. It has 20 rounds of four
# quarter-rounds, so 80 of them, as BLAKE2s has 80 G functions. The block ends by adding the
# initial state to the working state, a word each. SaplingRecovery reads 52 bytes of the
# output, so 13 of the 16 words, and XORs them with the ciphertext's bytes: the plaintext's
# bits are committed already, so that is a product a bit and no further digit. Nothing here is
# measured, and no circuit for it has been written.
CHACHA20_QUARTER_ROUNDS = 20 * 4
CHACHA20_OUTPUT_WORDS = 13
CHACHA20_XOR_BITS = 52 * 8
CHACHA20_BITS = (
    CHACHA20_QUARTER_ROUNDS * (4 * 33 + BLAKE2OR3_G_COMMITTED_XORS * 32)
    + CHACHA20_OUTPUT_WORDS * 33
)
CHACHA20_ANDS = (CHACHA20_QUARTER_ROUNDS * 4 + CHACHA20_OUTPUT_WORDS) * 31
CHACHA20_PIOP = piop_sum(
    (2 * CHACHA20_QUARTER_ROUNDS + CHACHA20_OUTPUT_WORDS, ADD32_PIOP),
    (2 * CHACHA20_QUARTER_ROUNDS, ADD32_XOR_PIOP),
    (BLAKE2OR3_G_COMMITTED_XORS * CHACHA20_QUARTER_ROUNDS * 32, XOR3_PIOP),
    (CHACHA20_XOR_BITS, XOR_BIT_PIOP),
)
KECCAK_ROUNDS = 24
# Theta's parity lane and carry lane for each column, and its 25 lanes after it; chi's 25
# lanes. A column's parity is over its five lanes. Their sum is the parity bit and twice a
# carry of at most two, which is an addend only and so a tribit: one linear constraint a bit
# with seven nonzeros, which are counted. A lane after theta is the three-input XOR of its
# lane and two parities, one product a bit (XOR3_PIOP). Chi's output bit is certified by
# a'' xor b0 = (1 - b1) b2, two products (XOR_RELATION_PIOP).
KECCAK_COLUMNS = 5
KECCAK_ROUND_LANES = 2 * KECCAK_COLUMNS + 25 + 25
KECCAK_ROUND_BITS = KECCAK_ROUND_LANES * 64
KECCAK_BITS = KECCAK_ROUNDS * KECCAK_ROUND_BITS
KECCAK_ANDS = KECCAK_ROUNDS * 1600
KECCAK_PARITY_PIOP = (
    0,
    0,
    0,
    RANGE_PRODUCTS[3] - 1,
    1,
    7,
)  # the constraint, and the carry's tribit
KECCAK_PIOP = piop_sum(
    (KECCAK_ROUNDS * 64 * KECCAK_COLUMNS, KECCAK_PARITY_PIOP),
    (KECCAK_ROUNDS * 64 * 25, XOR3_PIOP),
    (KECCAK_ROUNDS * 64 * 25, XOR_RELATION_PIOP),
)
# Hash calls of one verification of the pruned key, its signature bytes, its grinding digests
# per signature and its proved lifetime; the layered forest key's calls and bytes; Ethereum's
# provisional FORS set's; and the hash rates of a Ledger Nano S+ from sphincs.art's
# hardware-wallet benchmark, for the grinding's time there.
# In increasing order of cost in a digit arithmetization. BLAKE3's block and output sizes are
# BLAKE2s's, so its call count is the same.
LEANSPHINCS_VERIFY = {
    ApplicationHash.BLAKE3: 298,
    ApplicationHash.BLAKE2S: 298,
    ApplicationHash.KECCAK: 262,
}
LEANSPHINCS_SIG_BYTES = 4276
# CAPSS (ePrint 2025/061), typed from its Tables 2, 3, and 6, over a 256-bit field at 128 bits
# unless said: signature bytes and the verifier's R1CS constraints of the instances the CAPSS
# page quotes, the permutation calls of verifying and signing (Anemoi-3 and Poseidon-3 at the
# default trade-off, the latter summed over its three widths), the Goldilocks instance's
# figures, the paper's estimate for a 64-bit field, and the factor it implies. The page's Kishu
# estimates take the Poseidon call counts at FP64_POSEIDON_MULTS a permutation and FP64_DIGITS a
# wire.
CAPSS_BYTES = {
    "anemoi3_short": 9504,
    "anemoi3_default": 12640,
    "poseidon3_default": 19616,
    "poseidon5_fast": 25824,
}
CAPSS_R1CS = {
    "griffin3_short": 20717,
    "anemoi3_default": 23484,
    "poseidon3_default": 46567,
    "poseidon5_fast": 71145,
}
CAPSS_ANEMOI_CALLS = {"verify": 173, "sign": 13902}
CAPSS_POSEIDON_CALLS = {"verify": 85 + 10 + 48, "sign": 1936 + 286 + 7790}
CAPSS_GOLDILOCKS = {"bytes": 9715, "sign_ms": 101, "verify_ms": 1.4}
CAPSS_GOLDILOCKS_R1CS = (80_000, 100_000)
CAPSS_BN254_SIGN_MS = 2460
CAPSS_FIELD_FACTOR = 4
LEANSPHINCS_GRIND = 2 ** (26 - 12)
LEANSPHINCS_LIFETIME = 126_900
# The pruned key by the height b of the subtree that the signer keeps, in a tree of height
# LEANSPHINCS_TREE_HEIGHT (a lifetime of 2^30), from sphincs.art at 8157875. The full tree is b
# equal to the height.
#   - The signature limits proved at 127 bits: the table "Proved lifetimes" in its
#     formal/sphincs/README.md.
#   - Key generation in BLAKE2s compressions, which the Nano S+'s rate is in: its cost script's
#     count, printed by scripts/leansphincs-keygen.py. It is 7% more than the 226 * 2^b +
#     2 (h - b) hash calls that the Lean development proves, since a one-time leaf hashes its
#     chain ends in several compressions.
#   - A signature's grind: 2^(h - b) attempts expected, each one compression with every hash,
#     since the randomizer is alone in the digest's last block (crates/sphincs/src/scheme.rs, at
#     digest_midstate).
LEANSPHINCS_TREE_HEIGHT = 26
LEANSPHINCS_PRUNED_LIFETIME = {26: 1_381_000_000, 20: 26_030_000, 14: 480_100, 12: 126_900}
LEANSPHINCS_KEYGEN_COMPRESSIONS = {
    26: 16_240_345_088,
    20: 253_755_404,
    14: 3_964_952,
    12: 991_260,
}
LEANSPHINCS_SECURITY_BITS = 127


LEANSPHINCS_LAYERED_VERIFY = {ApplicationHash.KECCAK: 408, ApplicationHash.BLAKE2S: 462}
LEANSPHINCS_LAYERED_SIG_BYTES = 6332
LEANSPHINCS_ETHEREUM_PERMS = 515
LEANSPHINCS_ETHEREUM_BYTES = 7740
LEDGER_HASH_PER_S = {ApplicationHash.KECCAK: 5800, ApplicationHash.BLAKE2S: 32600}
# One call of each hash as prime-field gates, AND gates, and bits or digits.
HASH_UNITS = {
    ApplicationHash.BLAKE3: {
        HashUnit.GATES: BLAKE3_GATES,
        HashUnit.BOOLEAN: BLAKE3_ANDS,
        HashUnit.BITS: BLAKE3_BITS,
    },
    ApplicationHash.BLAKE2B_384: {
        HashUnit.GATES: BLAKE2B_384_GATES,
        HashUnit.BOOLEAN: BLAKE2B_ANDS,
        HashUnit.BITS: BLAKE2B_384_BITS_KISHU,
    },
    ApplicationHash.BLAKE2S: {
        HashUnit.GATES: BLAKE2S_GATES,
        HashUnit.BOOLEAN: BLAKE2S_ANDS,
        HashUnit.BITS: BLAKE2S_BITS,
    },
    ApplicationHash.SHA256: {
        HashUnit.GATES: SHA256_GATES,
        HashUnit.BOOLEAN: SHA256_ANDS,
        HashUnit.BITS: SHA256_BITS,
    },
    ApplicationHash.SHA512: {
        HashUnit.GATES: SHA512_GATES,
        HashUnit.BOOLEAN: SHA512_ANDS,
        HashUnit.BITS: SHA512_BITS_KISHU,
    },
    ApplicationHash.KECCAK: {
        HashUnit.GATES: KECCAK_BITS,
        HashUnit.BOOLEAN: KECCAK_ANDS,
        HashUnit.BITS: KECCAK_BITS,
    },
}
HASH_PIOPS = {
    ApplicationHash.BLAKE3: BLAKE3_PIOP,
    ApplicationHash.BLAKE2B_384: BLAKE2B_384_PIOP,
    ApplicationHash.BLAKE2S: BLAKE2S_PIOP,
    ApplicationHash.SHA256: SHA256_PIOP,
    ApplicationHash.SHA512: SHA512_PIOP,
    ApplicationHash.KECCAK: KECCAK_PIOP,
}
# HASH_UNITS and HASH_PIOPS give a call that ends a message, whose output is data: BLAKE3's
# eight output words committed, and BLAKE2b's digest of 384 bits, the hash that this study
# uses it at. A compression that does not end its message outputs a chaining value instead.
# These are what such a compression costs beyond a final one, by unit, and in Kishu's PIOP as
# parts to add. BLAKE3's is less than a final one: four of the chaining value's words enter
# the next compression as expressions. BLAKE2b's is more: all eight words are output. An AND
# count does not move, since the outputs' XORs are free there, and neither does BLAKE3's
# count of gates, which has one figure for a compression. A Keccak permutation's output is
# its state, and BLAKE2s's digest is its whole chaining value.
NONFINAL_EXTRA = {
    ApplicationHash.BLAKE3: {HashUnit.BITS: BLAKE3_CHAINED_BITS - BLAKE3_BITS},
    ApplicationHash.BLAKE2B_384: {
        HashUnit.GATES: BLAKE2B_GATES - BLAKE2B_384_GATES,
        HashUnit.BITS: BLAKE2B_BITS_KISHU - BLAKE2B_384_BITS_KISHU,
    },
}
NONFINAL_PIOP = {
    ApplicationHash.BLAKE3: ((1, BLAKE3_CHAINED_PIOP), (-1, BLAKE3_PIOP)),
    ApplicationHash.BLAKE2B_384: ((1, BLAKE2B_PIOP), (-1, BLAKE2B_384_PIOP)),
}
# The wallet's own share of the device statement when the host proves the handoff. The
# handoff merge's witness is simulatable: the hiding commitment, the mask's commitment, the
# challenge, the claims and the obligation transcripts (the zero-knowledge note's §4.2). So the
# host can derive the challenge, prove the fold's merge and the obligations (the note's §5.8
# deferral), and verify the leaf's sum-checks in its own merge. The wallet keeps what touches
# the secret. It commits the leaf with a hiding padding at the masked rank. It proves its
# constraint and Booleanity sum-checks under Libra-style masking polynomials, ℓ (d + 1)
# committed elements each with ℓ the rounds, since the host sees their transcripts. It samples
# and commits the mask in idle time, and computes the response z = y + cs with the rejection
# test. The padding is computational. Aρ for ρ of HIDING_PADDING_BITS uniform bits is
# pseudorandom if knapsack-LWE is hard at the commitment's rows, which by the Micciancio–Mol
# duality is LWE of dimension bits − rows with rows samples and binary secret and error at the
# 64-bit modulus. HIDING_PADDING_ATTACK_BITS is the pinned lattice estimator's cheapest attack
# on that instance at 5,000 bits under the ADPS16 quantum model, by rows, and
# HIDING_PADDING_SWEEPS the same by the padding's bits, at each of the device's row counts:
# 1,024 rows at the 128- and 147-bit floors, and 2,048 at the 170-bit floor, where no digit
# width of the mask elements keeps the matrix at 1,024 (HIDING_PADDING_SWEEP_ROWS)
# (scripts/knapsack-lwe-check.py, REGENERATING.md): the dual hybrid attack on the binary
# secret, about a hundred bits below the primal attacks, so a primal estimate alone overstates
# the margin. The padding is sized per floor, the least on the sweep's grid, 50 bits where the
# floors are crossed, whose cheapest attack reaches the floor, so that the higher floor's hedge
# covers it too (the user, 2026-11-23). The device's matrix is the ℓ∞ route's for its own
# vector (accumulation_matrix, qk_device_matrix_rows); the zero-knowledge note's Euclidean
# masked matrix at q64 has 1,385 rows. The note's leftover-hash padding would be rows × 64 +
# 256 bits.
# Device rates are assumptions scaled from sphincs.art's hardware-wallet benchmark. A Ledger
# Nano S+ hashes BLAKE2s about 500 times below a laptop core and a Trezor Safe 3 about 200
# times, and 64-bit modular multiplication fares worse on a 32-bit core. The link rates are
# that benchmark's measured USB rate on the Nano S+ and its estimate for a pipelined transport.
# The device's matrix rows at each floor, which the padding's sweep for the floor is run at.
HIDING_PADDING_SWEEP_ROWS = {128: 1024, 147: 1024, LEVEL3_FLOOR: 2048}
HIDING_PADDING_ATTACK_BITS = {1024: 159.3, 1385: 140.5, 2048: 107.1}
HIDING_PADDING_SWEEP = {  # at 1,024 rows
    3500: 83.8,
    3750: 95.7,
    4000: 108.1,
    4250: 120.8,
    4300: 123.3,
    4350: 125.6,
    4400: 128.3,
    4450: 130.9,
    4500: 133.3,
    4550: 136.0,
    4600: 138.6,
    4650: 141.2,
    4700: 143.7,
    4750: 146.3,
    4800: 148.9,
    4850: 151.5,
    4900: 154.2,
    4950: 156.8,
    5000: 159.3,
    5250: 172.6,
    5500: 186.0,
    5750: 199.6,
    6000: 213.4,
}
# At 2,048 rows: by 250 bits, by 50 where the level is crossed, and by 8 around the crossing,
# since a padding is a whole number of bytes.
HIDING_PADDING_SWEEP_2048 = {
    5500: 132.1,
    5750: 145.0,
    6000: 158.0,
    6050: 160.9,
    6100: 163.3,
    6120: 164.6,
    6128: 164.8,
    6136: 165.4,
    6144: 165.9,
    6150: 166.2,
    6200: 168.8,
    6208: 169.1,
    6216: 169.6,
    6224: 170.1,
    6232: 170.4,
    6240: 170.9,
    6250: 171.4,
    6500: 184.7,
    6750: 198.3,
    7000: 212.0,
    7250: 225.8,
    7500: 239.8,
    7750: 253.7,
    8000: 268.0,
}
HIDING_PADDING_SWEEPS = {1024: HIDING_PADDING_SWEEP, 2048: HIDING_PADDING_SWEEP_2048}
# A floor's padding is a whole number of bytes whose cheapest attack reaches the floor: the
# least on its sweep, except at the 170-bit floor, where 778 bytes is the least and the padding
# is taken as 780, for a little margin: there the primal uSVP attack, which the sweep also
# prints, reaches 200 bits (the user, 2026-12-03).
HIDING_PADDING_LEAST_BITS = {
    floor: min(
        bits
        for bits, attack in HIDING_PADDING_SWEEPS[rows].items()
        if attack >= floor and bits % 8 == 0
    )
    for floor, rows in HIDING_PADDING_SWEEP_ROWS.items()
}
assert HIDING_PADDING_LEAST_BITS == {128: 4400, 147: 4800, LEVEL3_FLOOR: 8 * 778}
HIDING_PADDING_BITS = {**HIDING_PADDING_LEAST_BITS, LEVEL3_FLOOR: 8 * 780}
HIDING_PADDING_LEVEL3_PRIMAL_BITS = 200.1  # the primal uSVP attack at the level's padding
SUMCHECK_MASK_DEGREE = 3
# The wallet's vector holds, besides the leaf's bits, randomness of the zero-knowledge layer's
# own: the padding's uniform bits, and the sum-check masking coefficients, uniform elements of
# F_q, each written in a base b with digits that are the b consecutive integers nearest zero,
# as the representative of least absolute value. No claim of the range check covers that
# randomness, so the bases tried are any whose digits lie inside the commitment's alphabet
# {-4, ..., 3}: base 8 and the odd bases below it. The mask's width is set for a bound on the
# honest vector's norm. The leaf's bits are the witness and are taken at their worst case. The
# randomness is the wallet's to sample, so its squared norm is taken at a bound that it
# exceeds with probability at most 2^RANDOMNESS_TAIL_LOG2, a Chernoff bound from the exact
# distribution of a coefficient's squared digits. The wallet checks the bound, and reports a
# failure as a likely implementation error rather than sampling again. Either way the
# failure's probability is a term of the statistical error, like the mask's 14 sigma cut.
RANDOMNESS_TAIL_LOG2 = -128
MASK_ELEMENT_BASES = (8, 7, 5, 3)


def element_digits(base):
    """Digits to a value of F_q in `base`: the least k with base^k values."""
    digits = 1
    while base**digits < FP64_MODULUS:
        digits += 1
    return digits


_ELEMENT_SQUARE_COUNTS = {}


def element_square_counts(base):
    """How many residues of q have each sum of squared digits, where a residue is written in
    `base` as its representative of least absolute value, with digits from -(base // 2). The
    integers are counted by their offsets from the least representable one, whose digits are
    then those of an unsigned numeral."""
    if base in _ELEMENT_SQUARE_COUNTS:
        return _ELEMENT_SQUARE_COUNTS[base]
    q = FP64_MODULUS
    k, half = element_digits(base), base // 2
    free = [{0: 1}]  # free[j]: counts over every numeral of j digits
    for _ in range(k):
        step = {}
        for x, c in free[-1].items():
            for e in range(base):
                y = x + (e - half) ** 2
                step[y] = step.get(y, 0) + c
        free.append(step)

    def below(end):
        """Counts over the offsets in [0, end)."""
        if end == base**k:
            return free[k]
        counts, prefix = {}, 0
        for i in range(k):
            digit = end // base ** (k - 1 - i) % base
            for e in range(digit):
                shift = prefix + (e - half) ** 2
                for x, c in free[k - 1 - i].items():
                    counts[shift + x] = counts.get(shift + x, 0) + c
            prefix += (digit - half) ** 2
        return counts

    low = half * (base**k - 1) // (base - 1) - (q - 1) // 2  # the least representative's offset
    assert 0 <= low and low + q <= base**k
    upper, lower = below(low + q), below(low)
    counts = {x: c - lower.get(x, 0) for x, c in upper.items() if c != lower.get(x, 0)}
    assert sum(counts.values()) == q and min(counts.values()) > 0
    _ELEMENT_SQUARE_COUNTS[base] = counts
    return counts


_RANDOMNESS_SQUARE_BOUNDS = {}
# Every base tried for the wallet's vector at each floor, for `--figures` to list.
DEVICE_VECTOR_CANDIDATES = {}


def randomness_square_bound(base, elements, pad):
    """The least bound that the squared norm of `pad` uniform bits and `elements` uniform
    values of F_q in `base` reaches with probability at most 2^RANDOMNESS_TAIL_LOG2, by the
    Chernoff bound min over t of E[exp(t (X - bound))]."""
    key = (base, elements, pad)
    if key in _RANDOMNESS_SQUARE_BOUNDS:
        return _RANDOMNESS_SQUARE_BOUNDS[key]
    q = FP64_MODULUS
    weights = [(x, c / q) for x, c in element_square_counts(base).items()]

    def log2_tail(bound):
        def exponent(t):
            return (
                pad * math.log((1 + math.exp(t)) / 2)
                + elements * math.log(sum(w * math.exp(t * x) for x, w in weights))
                - t * bound
            )

        lo, hi = 0.0, 1.0  # the exponent is convex in t
        for _ in range(100):
            a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            lo, hi = (lo, b) if exponent(a) < exponent(b) else (a, hi)
        return exponent(lo) / math.log(2)

    lo = math.ceil(pad / 2 + elements * sum(x * w for x, w in weights))  # the mean
    hi = pad + elements * max(x for x, _ in weights)  # the worst case
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if log2_tail(mid) <= RANDOMNESS_TAIL_LOG2 else (mid, hi)
    _RANDOMNESS_SQUARE_BOUNDS[key] = hi
    return hi


DEVICE_WORD_MULTS_PER_S = {"mcu": 1e7, "secure_element": 3e6}
DEVICE_LINK_BYTES_PER_S = {"measured": 21_000, "pipelined": 58_000}
# An animated QR channel (the hardware-wallets chapter): Keystone's firmware sends fountain-coded
# fragments of QR_FRAGMENT_BYTES at QR_FRAMES_PER_S, a kilobyte a second. A denser fragment
# that the format allows, and the ceiling of a version-40 symbol at error-correction level L,
# 4,296 alphanumeric characters or about 2,100 bytes of fragment after the UR encoding's
# overhead, are neither a demonstrated reliable operating point: reading dense codes depends on
# the screen, the light and the camera. The fountain code's redundancy after missed frames
# multiplies the lossless time, by about two at a quarter of the frames missed.
QR_FRAGMENT_BYTES = 200
QR_FRAMES_PER_S = 5
QR_DENSE_FRAGMENT_BYTES = 800
QR_MAX_FRAGMENT_BYTES = 2100


# The unit of HASH_UNITS that a logic unit counts a hash in; prime-field gates otherwise.
HASH_UNIT = {CostUnit.BOOLEAN: HashUnit.BOOLEAN, CostUnit.BITS: HashUnit.BITS}


def hash_app_cost(field, hash_, calls, input_bytes=0):
    """`calls` of `hash_` and `input_bytes` of witness in the unit of `field`'s
    arithmetization: the inputs are tribits in Kishu, since a hash consumes its message words
    as addends, committed bits in BitZ, Boolean-checked wires in a field, and free wires in a
    Boolean circuit."""
    unit = logic_unit(field)
    kind = HASH_UNIT.get(unit, HashUnit.GATES)
    if field == Arithmetization.BOOLEAN:
        inputs = 0
    elif field in KISHU_ARITHS:
        inputs = word_digits(8 * input_bytes)
    else:
        inputs = 8 * input_bytes
    return calls * HASH_UNITS[hash_][kind] + inputs


def messages_cost(field, hash_, calls, messages):
    """`calls` of `hash_` over `messages` messages in the unit of `field`'s arithmetization:
    each message's last call at the hash's unit, and the calls before it at what a compression
    within a message costs."""
    kind = HASH_UNIT.get(logic_unit(field), HashUnit.GATES)
    extra = NONFINAL_EXTRA.get(hash_, {}).get(kind, 0)
    return hash_app_cost(field, hash_, calls) + (calls - messages) * extra


def messages_piop(hash_, calls, messages):
    """The same in Kishu's PIOP."""
    return piop_sum(
        (calls, HASH_PIOPS[hash_]),
        *((count * (calls - messages), part) for count, part in NONFINAL_PIOP.get(hash_, ())),
    )


def hash_app_piop(hash_, calls, input_bytes=0):
    """The constraint counts of `calls` of `hash_` in Kishu's PIOP, with the input words' range
    checks beyond one product a digit."""
    return piop_sum((calls, HASH_PIOPS[hash_]), (1, word_range_piop(8 * input_bytes)))


# The hash that this study chooses, by policy: for the rehashed commitment tree and its static
# cap, for everything in Zoodles, for the migrations' trees, and in place of Tachyon's Poseidon
# where an arithmetic hash is not allowed. It is BLAKE3 at the two lower floors, and at the
# 170-bit floor under a policy whose hash matches the floor, BLAKE2b-384 or SHA3-384 (the user,
# 2026-12-03). The hashes inherited from Ironwood and ZIP 2005, and a signature scheme's own,
# are not this study's and do not change.
STUDY_HASH = {
    HashPolicy.BLAKE3: ApplicationHash.BLAKE3,
    HashPolicy.BLAKE2S: ApplicationHash.BLAKE2S,
    HashPolicy.POSEIDON: ApplicationHash.BLAKE3,
    LEVEL3_BLAKE2S: ApplicationHash.BLAKE2S,
    LEVEL3_BLAKE2B: ApplicationHash.BLAKE2B_384,
    LEVEL3_SHA3_384: ApplicationHash.KECCAK,
}
STATEMENT_POLICIES = (
    *HASH_POLICIES,
    *LEVEL3_MATCHING,
)  # the policies applications are costed under
BLAKE3_DIGEST = 32
KEY_BYTES = 32
EPOCH_BYTES = 4  # Tachyon holds an epoch's index as a u32, of which it uses 20 bits
# Each of the study's hashed messages has a domain separator. BLAKE3 and BLAKE2b take one at
# the application's level outside the message, at no cost. SHA3-384 does not, so under it a
# message is prefixed with a separator of this many bytes.
SHA3_SEPARATOR_BYTES = 4
# What each of the study's hashes absorbs: its digests, its key-sized fields, its other bytes,
# and the bytes more that it holds under a 384-bit hash. A key is 32 bytes at every floor,
# which includes a note's commitment randomness: a search for one is at least as hard as the
# floor asks. A note's rho is 32 bytes too. A collision in it would let two notes share a
# nullifier, the Faerie gold attack. Classical attacks taking more than 2^128 work, and
# exponential quantum attacks (Grover, Brassard–Høyer–Tapp, and the like), are outside the
# threat model for Faerie gold attacks. An epoch nullifier is a function of rho and the epoch, of
# EPOCH_BYTES, keyed by the nullifier key. Under BLAKE3 that is its keyed mode, where the key
# is the chaining value and the message is rho and the epoch. Under BLAKE2s the message is the
# key and rho, which is one block, and the epoch is in the personalization (the user,
# 2026-12-31). Under a 384-bit hash the key is in the message before rho and the epoch. The
# keyed mode of BLAKE2s or of BLAKE2b would spend a block on the key. A note's
# commitment is its payment key, a digest, its value, rho, and the randomness: 104 bytes and
# two compressions of BLAKE3, and 120 bytes and one of BLAKE2b.
MESSAGES = {
    "node": (2, 0, 0, 0),  # a tree's node: two children
    "quantum_key": (0, 1, 0, 0),  # the quantum spending key
    "payment_key": (1, 1, 0, 0),  # the nullifier key and the quantum key, a digest
    "nullifier": (0, 1, EPOCH_BYTES, KEY_BYTES),  # rho and the epoch; the nullifier key
    "note": (1, 2, 8, 0),  # the payment key; rho and the randomness; the value
    # A rehashed tree's leaf that holds a note commitment with the start of its ciphertext: the
    # commitment and the ephemeral key, and the 52 bytes that encode the note. That is 116
    # bytes: two compressions of BLAKE3, and one of BLAKE2b-384, whose block is twice as long.
    # The leaf does not hold a digest of the ciphertext's other bytes, which would be a third
    # compression of BLAKE3.
    "ciphertext_leaf": (0, 2, 52, 0),
    # The same with the note's rho, as the OrchardRecovery statement's leaf holds it: 148 bytes,
    # which is three compressions of BLAKE3, and two of BLAKE2b-384.
    "ciphertext_rho_leaf": (0, 3, 52, 0),
}

# What BLAKE2s absorbs where that differs: an epoch nullifier's message is the nullifier key
# and rho, and the epoch is not in it.
BLAKE2S_MESSAGES = {"nullifier": (0, 2, 0, 0)}

# Zoodles's own messages: all but the rehashed trees' leaves with a ciphertext, which the
# recovery statements hash.
ZOODLES_MESSAGES = tuple(
    name for name in MESSAGES if name not in ("ciphertext_leaf", "ciphertext_rho_leaf")
)


def digest_bytes(hp):
    return SHA3_384_DIGEST if hp in LEVEL3_MATCHING else BLAKE3_DIGEST


def message_bytes(name, hp):
    fields = MESSAGES[name]
    if STUDY_HASH[hp] == ApplicationHash.BLAKE2S:
        fields = BLAKE2S_MESSAGES.get(name, fields)
    digests, keys, other, more = fields
    wide = hp in LEVEL3_MATCHING
    separator = SHA3_SEPARATOR_BYTES if STUDY_HASH[hp] == ApplicationHash.KECCAK else 0
    return separator + digests * digest_bytes(hp) + keys * KEY_BYTES + other + (more if wide else 0)


# The bytes that one call absorbs of a long message: a block, or SHA3-384's rate.
HASH_BLOCK = {
    ApplicationHash.BLAKE3: BLAKE3_BLOCK,
    ApplicationHash.BLAKE2S: BLAKE2S_BLOCK,
    ApplicationHash.BLAKE2B_384: BLAKE2B_BLOCK,
    ApplicationHash.KECCAK: SHA3_384_RATE,
}


def hash_calls(hash_, bytes_):
    """Calls of a hash's compression or permutation to hash `bytes_` as the hash specifies."""
    return {
        ApplicationHash.BLAKE3: blake3_compressions,
        ApplicationHash.BLAKE2S: blake2s_compressions,
        ApplicationHash.BLAKE2B_384: blake2b_compressions,
        ApplicationHash.KECCAK: sha3_384_permutations,
    }[hash_](bytes_)


def study_calls(hp, *names):
    return sum(hash_calls(STUDY_HASH[hp], message_bytes(name, hp)) for name in names)


def study_cost(field, hp, *names):
    """The study's hash over the named messages, in the unit of `field`'s arithmetization."""
    return messages_cost(field, STUDY_HASH[hp], study_calls(hp, *names), len(names))


def study_piop(hp, *names, times=1):
    """The same in Kishu's PIOP, `times` over, as a part for piop_sum."""
    calls = times * study_calls(hp, *names)
    return (1, messages_piop(STUDY_HASH[hp], calls, times * len(names)))


assert [study_calls(HashPolicy.BLAKE3, name) for name in ZOODLES_MESSAGES] == [1, 1, 1, 1, 2]
assert [study_calls(HashPolicy.BLAKE2S, name) for name in ZOODLES_MESSAGES] == [1, 1, 1, 1, 2]
assert message_bytes("nullifier", HashPolicy.BLAKE2S) == BLAKE2S_BLOCK
assert study_calls(HashPolicy.BLAKE3, "ciphertext_leaf") == 2
assert study_calls(LEVEL3_BLAKE2B, "ciphertext_leaf") == 1
assert study_calls(HashPolicy.BLAKE3, "ciphertext_rho_leaf") == 3
assert study_calls(LEVEL3_BLAKE2B, "ciphertext_rho_leaf") == 2


def cap_limbs(hp):
    """The limbs of an entry of the static cap's table: a digest."""
    return CAP_LIMBS * digest_bytes(hp) // BLAKE3_DIGEST


@functools.lru_cache(maxsize=None)
def kishu_cap_levels(hp):
    """The static cap's depth in Kishu under a policy: the one that leaves the path cheapest
    at the study's hash and the cap's entries' width."""
    hash_ = STUDY_HASH[hp]
    compression = HASH_UNITS[hash_][HashUnit.BITS] * KISHU_CAP_DIGIT_WORD_MULTS + piop_word_mults(
        HASH_PIOPS[hash_]
    )
    return max(
        range(RECOVERY_TREE_HEIGHT + 1),
        key=lambda k: (
            k * compression - kishu_cap_work(k, KISHU_CAP_DIGIT_WORD_MULTS, cap_limbs(hp))
        ),
    )


assert kishu_cap_levels(HashPolicy.BLAKE3) == RECOVERY_CAP_LEVELS_KISHU


# Kishu's checking field and transcript: an F_q value as one-bit digits, a multiplication in E,
# the Poseidon variant's rate and cost, the range check before BLAKE3 hashes a prover-supplied
# word, and the digits and constraints of absorbing transcript bytes. Here, before the
# applications, since Zoodles prices its set openings with them.
FP64_BITS = 64
assert FP64_BITS >= COLUMN_SUM_BITS
FP64_DIGITS = word_digits(FP64_BITS)  # an F_q value as digits: 21 tribits and a bit
E_MULT_DIGITS = 2 * FP64_DIGITS  # a multiplication in E: its output, two F_q values, as digits
STAGE_VALUE_COEFFICIENTS[LatticeVariant.KISHU] = (
    E_MULT_DIGITS  # a stage value, a checking-field element, as tribits
)
FP64_POSEIDON_RATE_BYTES = 8 * 8  # width 12, rate 8, 8-byte words
assert BLAKE3_BLOCK % FP64_POSEIDON_RATE_BYTES == 0  # circuit_slope spans whole blocks of either
FP64_POSEIDON_MULTS = 138 * 2  # 8 full and 42 partial rounds of x^3 (calc_round_numbers.py)
# A prover-supplied word that BLAKE3 hashes is 64 bits, and 59 values of F_q, with q = 2^64 - 59,
# have two 64-bit representations. The merge does not check that a word is the canonical one.
# It reads a word's value as the linear form of its bits, so the bits that are hashed determine
# one field element, which is what Fiat-Shamir needs: a query to the hash fixes the message it
# is a query for. A second representation of a value is a second query for the same message,
# and costs the prover a query like any other attempt, so it is no grinding advantage; where a
# challenge is behind a proof of work, each representation needs its own. An honest prover
# supplies canonical words, so that the transcript can be recomputed outside the circuit.
# Canonicity matters where equal field values are taken to mean equal bit strings, as in the
# recovery circuit's static cap, which compares a digest's limbs with a table's entries.


# Two constraints per S-box, their linear forms over about fifty state words after the partial
# rounds' layers; and the range checks of the multiplications' outputs beyond one product a digit.
POSEIDON_FP64_PIOP = piop_sum(
    (1, (FP64_POSEIDON_MULTS, 0, 138 * 100)), (FP64_POSEIDON_MULTS, word_range_piop(FP64_BITS))
)
# Three field products by Karatsuba; the output's two values' range checks.
E_MULT_PIOP = piop_sum((1, (3, 12, 0)), (2, word_range_piop(FP64_BITS)))
# At the 170-bit floor Kishu's claims are in the cubic extension of F_q, 192 bits: an
# element is three F_q values, and a multiplication is six field products by Karatsuba with
# three values of output. The sum-checks' prover, measured in the quadratic extension, is
# scaled by the field products of a multiplication, six against three: after a sum-check's
# first round its table is of extension elements, and folding it is their multiplications.
E3_MULT_DIGITS = 3 * FP64_DIGITS
E3_MULT_PIOP = piop_sum((1, (6, 24, 0)), (3, word_range_piop(FP64_BITS)))
# The same scaling for the sum-checks of each configuration whose checking field grows at the level:
# the 128-bit field's claims move to its quadratic extension, three products where there was
# one, and the 64-bit profiles' from the quadratic extension to the cubic.
LEVEL3_SUMCHECK_FACTOR = {
    LatticeVariant.FP128: 3,
    LatticeVariant.FP64: 2,
    LatticeVariant.KISHU: 2,
}


def sumcheck_factor(variant, hp):
    """The multiplier on a configuration's sum-check prover for its checking field under policy
    `hp`."""
    return LEVEL3_SUMCHECK_FACTOR.get(variant, 1) if level3(hp) else 1


def e_mult_digits(hp):
    return E3_MULT_DIGITS if level3(hp) else E_MULT_DIGITS


def e_mult_piop(hp):
    return E3_MULT_PIOP if level3(hp) else E_MULT_PIOP


def absorb_calls(bytes_, block, whole):
    """The hash calls that absorb `bytes_` at `block` bytes a call: whole calls for a whole
    transcript, the plain quotient for a share of a larger one."""
    return ceil_div(bytes_, block) if whole else bytes_ / block


def absorb_digits(bytes_, hp, whole=False):
    """Digits to absorb `bytes_` of transcript under policy `hp`. `whole` says the bytes are
    a transcript of their own and not a share of the merge's."""
    if hp == HashPolicy.POSEIDON:
        calls = absorb_calls(bytes_, FP64_POSEIDON_RATE_BYTES, whole)
        return calls * FP64_POSEIDON_MULTS * FP64_DIGITS

    def blake3():
        chained, data = transcript_split(bytes_, whole)
        return chained * BLAKE3_CHAINED_BITS + data * BLAKE3_BITS

    hashing = {
        TranscriptHash.BLAKE3: blake3,
        # Sequential BLAKE2s: every compression outputs all eight words, the last one too.
        TranscriptHash.BLAKE2S: lambda: blake2s_compressions(bytes_, whole) * BLAKE2S_BITS,
        TranscriptHash.BLAKE2B_384: lambda: (
            (blake2b_compressions(bytes_, whole) - whole) * BLAKE2B_BITS_KISHU
            + whole * BLAKE2B_384_BITS_KISHU
        ),
        TranscriptHash.SHA3_384: lambda: sha3_384_permutations(bytes_, whole) * KECCAK_BITS,
    }[TRANSCRIPT_HASH[hp]]()
    return hashing


def absorb_piop(bytes_, hp, whole=False):
    if hp == HashPolicy.POSEIDON:
        return piop_sum((absorb_calls(bytes_, FP64_POSEIDON_RATE_BYTES, whole), POSEIDON_FP64_PIOP))

    def blake3():
        chained, data = transcript_split(bytes_, whole)
        return ((chained, BLAKE3_CHAINED_PIOP), (data, BLAKE3_PIOP))

    hashing = {
        TranscriptHash.BLAKE3: blake3,
        TranscriptHash.BLAKE2S: lambda: ((blake2s_compressions(bytes_, whole), BLAKE2S_PIOP),),
        TranscriptHash.BLAKE2B_384: lambda: (
            (blake2b_compressions(bytes_, whole) - whole, BLAKE2B_PIOP),
            (whole, BLAKE2B_384_PIOP),
        ),
        TranscriptHash.SHA3_384: lambda: ((sha3_384_permutations(bytes_, whole), KECCAK_PIOP),),
    }[TRANSCRIPT_HASH[hp]]()
    return piop_sum(*hashing)


# A Tachyon transaction keeps Tachyon's own proof tree (tachyon-zcash/tachyon at
# b482fbf32fb9e3329754674460647dd921561fcc, `Plan::prove` in crates/tachyon/src/stamp.rs). A
# spend is a SpendBind and a SpendAction step, and an output an OutputBind seed and an
# OutputAction step. Each action after the first is an ActionMerge; then comes the FeeFuse,
# which turns the actions into a transaction. Proving does not rerandomize: the publisher
# does, before the proof leaves the wallet, by Ragu's `Application::rerandomize`, two fuses
# of the internal rerandomization step with the public bootstrap proof as the right child
# (Ragu at 7914b3b8, the revision Tachyon pins). So a transaction of s spends and o outputs
# is 3s + 3o + 2 nodes. A spend whose note was proved spendable at an earlier anchor than
# the transaction's takes an ActionLift for each span of anchors between them, which is not
# counted: the transaction here spends at its notes' anchor. The page re-packs the tree for
# each step rank's step size: a node larger than a step takes whole steps and its remainder
# joins the rest, which fill steps first-fit decreasing, and each rerandomization fuse, the
# list's last two nodes, is its own step. At step rank 13 over Pasta no two action circuits
# share a step and the merge rides with the fee step; at step rank 16 every circuit of two
# tachyactions fits one step. The circuits were measured on 2026-12-01 through Ragu's
# synthesis analysis of each step as `ragu_pcd`'s adapter makes a circuit of it
# (scripts/tachyon-gates, with scripts/patches/ragu), at Tachyon's header size of 9 over
# its stage of 5 values. They are Pasta gates with Poseidon, a gate being one multiplication
# with free linear constraints, and all are within the 2,048 of step rank 13. In the other
# arithmetizations the transaction is Tachyon's circuits as they are: a pre-quantum protocol
# proven in a post-quantum proof system. That is not a useful deployment, which Zoodles is,
# but it compares the proof systems on the same application. The Poseidon permutations, two
# gates per S-box of degree 5 and 192 per permutation, are hashed under the page's policy.
# A fixed-base scalar multiplication of N bits in W = ceil(N / 3) windows is N + 2W + 3
# gates (Ragu's `FixedBase::mul`): two for each window's selection, which cost the bits'
# four monomials in any other unit, since the limbs' selections are then linear; and three
# for each window's point addition, which are Pallas base-field multiplications, as are the
# two gates of each opening of a polynomial at the challenge. The remaining gates are the
# scalars' bit checks, the range comparisons, and the step's glue, priced as bit operations,
# one gate, AND gate or committed bit each, which understates any among them that multiply
# field elements; `bits_as_mults` prices them as multiplications instead, for the prose's
# bound. Tachyon's windows are 85 for a 254-bit scalar and 17 for a 51-bit amount. Per-note
# steps (NoteSeed, NullifierDerive, the spendable and anchor-span steps) run in the background
# and are not counted, as in the benchmarks.
#
# A circuit adapted to another proof system may be optimized again for it, so long as it
# proves the same statement. So in Kishu's arithmetizations, and in the Boolean circuits of
# the Flock configurations and BitZ, a step's fixed-base multiplications take wide windows, evenly
# divided, in the number of least cost for the scalar's length, as the recovery circuit's
# do (`tachyon_windows`). Each window's addition stays an incomplete one, three
# multiplications, as in Tachyon, whose argument that the points added are never equal or
# opposite carries over to any window width: a window's entries are offset so that the
# running sum stays below the point being added. The arithmetizations whose witness
# values are field elements keep Tachyon's three-bit windows.
TACHYON_STEPS = {  # Pasta gates at header 9 and stage 5; Poseidon permutations; the bits of each fixed-base scalar; openings
    # the nullifier pair; the value and the blind
    "SpendBind": (1614, 2, (51, 254), 0),
    # the payment key, the randomizer, and two for the action digest; the randomizer
    "SpendAction": (1872, 4, (254,), 2),
    # the note commitment and the padding tachygram; the value and the blind
    "OutputBind": (1452, 2, (51, 254), 0),
    # the randomizer and two for the action digest; the randomizer
    "OutputAction": (1569, 3, (254,), 2),
    "ActionMerge": (17, 0, (), 6),
    # the fee blind, the change commitment, and the fee digest; the slack and the blind
    "FeeFuse": (1849, 3, (51, 254), 4),
    "Rerandomize": (20, 0, (), 0),
}
TACHYON_WINDOW_BITS = 3
POSEIDON_RAGU_GATES = 192
WINDOW_SELECTION_GATES = 2  # Ragu's gates selecting a window's point among eight
WINDOW_SELECTION_OFF_PASTA = 4  # the three bits' four monomials, in any other unit
WINDOW_ADDITION_GATES = 3  # Ragu's gates adding a window's point, field multiplications
OPENING_GATES = 2  # Ragu's gates opening a polynomial at zeta, field multiplications
BIT_GATE_OFF_PASTA = 1  # a bit check or a comparison's bit: one gate, AND gate or committed bit
BIT_CHECK_PIOP = (1, 2, 0)  # b² = b in Kishu's PIOP: one product term, two small nonzeros
# Tachyon's other gates stay priced as bits in Kishu too, since the measured counts do not
# separate its scalars' bit checks, which are bits, from its comparisons, which word digits
# would serve; Zoodles' range checks and sums, whose widths are known, take word digits.


def range_digits(field, bits):
    """A `bits`-bit range check or comparison in the unit of `field`'s arithmetization: the
    value's tribits in Kishu, a committed bit or a gate per bit elsewhere."""
    return word_digits(bits) if field in KISHU_ARITHS else bits * BIT_GATE_OFF_PASTA


def range_check_piop(bits):
    """A range check in Kishu's PIOP: one linear constraint over the value's digits, and the
    range check's products beyond one a digit."""
    return piop_sum((1, (1, word_digits(bits), 0)), (1, word_range_piop(bits)))


TACHYON_TRANSACTIONS = {
    2: (1, 1),
    4: (2, 2),
    8: (4, 4),
    16: (8, 8),
}  # tachyactions: spends, outputs


def tachyon_nodes(spends, outputs):
    return (
        ["SpendBind", "SpendAction"] * spends
        + ["OutputBind", "OutputAction"] * outputs
        + ["ActionMerge"] * (spends + outputs - 1)
        + ["FeeFuse", "Rerandomize", "Rerandomize"]
    )


def tachyon_step_parts(node):
    """A step's gates, permutations, scalars, and openings, with Tachyon's own windows and
    the gates that are none of those: the bit checks, the comparisons, and the glue."""
    gates, perms, scalars, openings = TACHYON_STEPS[node]
    windows = sum(ceil_div(bits, TACHYON_WINDOW_BITS) for bits in scalars)
    other = (
        gates
        - perms * POSEIDON_RAGU_GATES
        - windows * (WINDOW_SELECTION_GATES + WINDOW_ADDITION_GATES)
        - openings * OPENING_GATES
    )
    assert other >= 0, node
    return perms, scalars, openings, windows, other


def tachyon_windows(field, bits, mult=None):
    """A step's fixed-base windows at the digit price in force (tachyon_windows_at)."""
    return tachyon_windows_at(field, bits, mult, DIGIT_PRICE if field in KISHU_ARITHS else 0)


@functools.lru_cache(maxsize=None)
def tachyon_windows_at(field, bits, mult, price):
    """The windows of a step's fixed-base multiplication of `bits` bits as `field`'s
    arithmetization takes them, a count for each width: the number of least cost, evenly
    divided, in Kishu's arithmetizations (by doodads with zero knowledge, plus `price` doodads
    for each digit) and in the Boolean
    circuits (by `mult`, a Pallas multiplication in the field's unit), and None elsewhere,
    for Tachyon's own."""
    candidates = range(ceil_div(bits, MAX_WINDOW_BITS), bits + 1)
    if field in KISHU_ARITHS:
        mult_digits, mult_piop = MULT_ROUTES[kishu_route(field)]

        def cost(windows):
            widths = fixed_base_widths(bits, windows)
            additions = windows * WINDOW_ADDITION_GATES
            digits = additions * mult_digits + sum(n * selection(w)[0] for w, n in widths.items())
            piop = piop_sum(
                (additions, mult_piop), *((n, selection(w)[1]) for w, n in widths.items())
            )
            return doodads(digits, piop, True) + price * digits

    elif field in AND_LOGIC_ARITHS:

        def cost(windows):
            widths = fixed_base_widths(bits, windows)
            return windows * WINDOW_ADDITION_GATES * mult + sum(
                n * and_selection(w) for w, n in widths.items()
            )

    else:
        return None
    return fixed_base_widths(bits, min(candidates, key=cost))


def tachyon_node_cost(field, hp, node, bits_as_mults=False):
    """One proof-tree node's circuit in the unit of `field`'s arithmetization: its Poseidon
    permutations under policy `hp` where the field has a Poseidon, by BLAKE3 otherwise, its
    window selections, its window additions and openings as Pallas multiplications, and its
    other gates as bit operations, or as multiplications too under `bits_as_mults`. The
    windows are the field's own where it optimizes them (`tachyon_windows`), and otherwise
    Tachyon's, a selection being the three bits' four monomials off Pasta."""
    perms, scalars, openings, windows, other = tachyon_step_parts(node)
    unit = logic_unit(field)
    if field == Arithmetization.PASTA:
        mult = 1
    elif field == Arithmetization.BOOLEAN:
        mult = (1 + BOOL_REDUCTION) * mult_ands(255)
    else:
        mult = RECOVERY_MULT[field]
    if hp == HashPolicy.POSEIDON and field == Arithmetization.PASTA:
        permutation = POSEIDON_RAGU_GATES
    elif hp == HashPolicy.POSEIDON and field in RECOVERY_PATH_POSEIDON:
        permutation = RECOVERY_PATH_POSEIDON[field] / 33
    else:
        permutation = study_cost(field, hp, "node")
    select = (
        (lambda w: selection(w)[0])
        if field in KISHU_ARITHS
        else and_selection
        if field in AND_LOGIC_ARITHS
        else None
    )
    if select:
        widths = [tachyon_windows(field, bits, mult) for bits in scalars]
        windows = sum(sum(w.values()) for w in widths)
        selections = sum(n * select(w) for ws in widths for w, n in ws.items())
    else:
        selections = windows * (
            WINDOW_SELECTION_GATES if field == Arithmetization.PASTA else WINDOW_SELECTION_OFF_PASTA
        )
    mults = windows * WINDOW_ADDITION_GATES + openings * OPENING_GATES
    bit = mult if bits_as_mults else BIT_GATE_OFF_PASTA
    return perms * permutation + selections + mults * mult + other * bit


# ---- The circuits of the statements, priced from their operations -------------------------
# A reduction is a sixth of what the estimate has for the recovery circuit's six, with its
# multiplexing and its linking.
RECOVERY_REDUCTIONS_DIGITS = 4_000
# The estimate's Pasta gates for an operation of bit logic. Over the 64-bit field a 64-bit
# addition is two halves, and the reductions take more.
ESTIMATE_BLAKE2B_GATES, ESTIMATE_BLAKE3_GATES, ESTIMATE_CHUNK_GATES = 51_600, 14_900, 1_013
OP_UNITS = {
    CostUnit.PASTA: {
        Op.BLAKE2B: ESTIMATE_BLAKE2B_GATES,
        Op.BLAKE3: ESTIMATE_BLAKE3_GATES,
        Op.SHA256: SHA256_GATES,
        Op.BLAKE2S: BLAKE2S_BITS,
        Op.CHACHA20: CHACHA20_BITS,
        Op.CHUNK: ESTIMATE_CHUNK_GATES,
        Op.REDUCTION: RECOVERY_REDUCTIONS_DIGITS / RECOVERY[Op.REDUCTION],
    },
    CostUnit.FIELD64: {
        Op.BLAKE2B: 52_000,
        Op.BLAKE3: ESTIMATE_BLAKE3_GATES,
        Op.SHA256: SHA256_GATES,
        Op.BLAKE2S: BLAKE2S_BITS,
        Op.CHACHA20: CHACHA20_BITS,
        Op.CHUNK: ESTIMATE_CHUNK_GATES,
        Op.REDUCTION: 6_000 / RECOVERY[Op.REDUCTION],
    },
    CostUnit.BOOLEAN: {
        Op.BLAKE2B: BLAKE2B_ANDS,
        Op.BLAKE3: BLAKE3_ANDS,
        Op.SHA256: SHA256_ANDS,
        Op.BLAKE2S: BLAKE2S_ANDS,
        Op.CHACHA20: CHACHA20_ANDS,
        Op.CHUNK: 162_000 / 160,
        Op.REDUCTION: RECOVERY_REDUCTIONS_DIGITS / RECOVERY[Op.REDUCTION],
    },
    CostUnit.BITS_KISHU: {
        Op.BLAKE2B: BLAKE2B_BITS_KISHU,
        Op.BLAKE3: BLAKE3_BITS,
        Op.SHA256: SHA256_BITS,
        Op.BLAKE2S: BLAKE2S_BITS,
        Op.CHACHA20: CHACHA20_BITS,
        Op.CHUNK: SINSEMILLA_CHUNK_DIGITS_KISHU,
        Op.REDUCTION: RECOVERY_REDUCTIONS_DIGITS / RECOVERY[Op.REDUCTION],
    },
}
OP_UNITS[CostUnit.FIELD128] = OP_UNITS[CostUnit.PASTA]
OP_PIOPS = {
    Op.BLAKE2B: (1, BLAKE2B_PIOP),
    Op.BLAKE3: (1, BLAKE3_PIOP),
    Op.SHA256: (1, SHA256_PIOP),
    Op.BLAKE2S: (1, BLAKE2S_PIOP),
    Op.CHACHA20: (1, CHACHA20_PIOP),
    Op.CHUNK: (1, SINSEMILLA_CHUNK_PIOP),
    Op.REDUCTION: (1 / RECOVERY[Op.REDUCTION], REDUCTIONS_PIOP),
}
IRONWOOD_VALUE_BITS = 64


def and_logic_widths(field):
    """The windows of one full-width fixed-base multiplication in `field`, as a count for each
    width."""
    return {
        w: n // RECOVERY_FIXED_BASE_MULTIPLICATIONS for w, n in and_logic_windows(field).items()
    }


def ops_kishu(part, route, hp):
    """A part's digits and constraint counts in Kishu, by multiplication route, with its
    paths at the trees' hash for `hp`."""
    hp = tree_policy(hp)
    field = KISHU_ARITH[route]
    widths = curve_counts("fixed_base_full", route)[1]
    # A multiplication over Jubjub's base field is priced as one over Pallas's: each is the
    # emulation of a prime of 255 bits.
    mults = ops_field_mults(part, sum(widths.values()), False) + ops_jubjub_mults(
        part, sum(widths.values()), False, route == KishuMulRoute.LIMBS
    )
    mult_digits, mult_piop = MULT_ROUTES[route]
    fixed = part.get(Op.FIXED_BASE, 0) + part.get(Op.FIXED_BASE_JUBJUB, 0)
    chunks, leaves = part.get(Op.PEDERSEN_CHUNK, 0), part.get(Op.CIPHERTEXT_LEAF, 0)
    rho_leaves = part.get(Op.CIPHERTEXT_RHO_LEAF, 0)
    frozen, live = part.get(Op.FROZEN_PATH, 0), part.get(Op.LIVE_PATH, 0)
    bare = part.get(Op.FROZEN_PATH_BARE, 0)
    values, elements = part.get(Op.RANGE_VALUE, 0), part.get(Op.RANGE_FIELD, 0)
    cap = kishu_cap_levels(hp)
    digits = (
        sum(part.get(op, 0) * units for op, units in OP_UNITS[CostUnit.BITS_KISHU].items())
        + mults * mult_digits
        + fixed * sum(n * selection(w)[0] for w, n in widths.items())
        + chunks * selection(PEDERSEN_CHUNK_BITS)[0]
        + (leaves * study_cost(field, hp, "ciphertext_leaf") if leaves else 0)
        + (rho_leaves * study_cost(field, hp, "ciphertext_rho_leaf") if rho_leaves else 0)
        + (frozen * recovery_path(field, hp) if frozen else 0)
        + (bare * recovery_path(field, hp, False) if bare else 0)
        + (live * ironwood_joinsplit_path(field, hp) if live else 0)
        + values * range_digits(field, IRONWOOD_VALUE_BITS)
        + elements * range_digits(field, BITS_PER_VALUE)
    )
    piop = piop_sum(
        *((part.get(op, 0) * times, counts) for op, (times, counts) in OP_PIOPS.items()),
        (mults, mult_piop),
        *((fixed * n, selection(w)[1]) for w, n in widths.items()),
        (chunks, selection(PEDERSEN_CHUNK_BITS)[1]),
        study_piop(hp, "ciphertext_leaf", times=leaves),
        study_piop(hp, "ciphertext_rho_leaf", times=rho_leaves),
        (
            frozen * (RECOVERY_PATH_HASHES - cap)
            + bare * (RECOVERY_PATH_HASHES - 1 - cap)
            + live * (IRONWOOD_JOINSPLIT_TREE_HEIGHT + 1),
            HASH_PIOPS[STUDY_HASH[hp]],
        ),
        (frozen + bare, kishu_cap_piop(cap, cap_limbs(hp))),
        (values, range_check_piop(IRONWOOD_VALUE_BITS)),
        (elements, range_check_piop(BITS_PER_VALUE)),
    )
    return digits, piop


# The hash of a rehashed commitment tree of an existing pool, which the statements' circuits
# open paths in, is BLAKE3 at every security level (the user, 2026-12-13). A longer digest
# would protect nothing that the leaves can use: a leaf is a note commitment of 256 bits or of
# a field element, so the pools' own collision resistance is already bounded there. And every
# hash in the trees is keyed by its pool, its layer, and its position, so the number of
# targets is not multiplied across positions. The transcript's hash is still
# the level's, so the proof system is the same as for any other statement. The arithmetic
# hash stays an option where a field has one.
def tree_policy(hp):
    """The policy under which a circuit's commitment trees are hashed, for a configuration
    priced under `hp`."""
    return hp if hp in HASH_POLICIES else HashPolicy.BLAKE3


def jubjub_mult(field):
    """A multiplication over Jubjub's base field in `field`'s unit, off Kishu. Where Pallas's
    field is emulated, Jubjub's costs the same. Over Pasta, Pallas's field is the circuit's
    own and Jubjub's is not: it is charged as the 128-bit field's emulation of a prime of that
    size, which is an assumption with no figure behind it."""
    return recovery_mult(Arithmetization.FIELD128 if field == Arithmetization.PASTA else field)


def ops_units(part, field, hp):
    """A part's cost in the unit of `field`'s arithmetization, with its paths at the trees'
    hash for `hp`."""
    hp = tree_policy(hp)
    if field in KISHU_ARITHS:
        return ops_kishu(part, kishu_route(field), hp)[0]
    fixed = part.get(Op.FIXED_BASE, 0) + part.get(Op.FIXED_BASE_JUBJUB, 0)
    chunks, leaves = part.get(Op.PEDERSEN_CHUNK, 0), part.get(Op.CIPHERTEXT_LEAF, 0)
    rho_leaves = part.get(Op.CIPHERTEXT_RHO_LEAF, 0)
    if field in AND_LOGIC_ARITHS:
        widths = and_logic_widths(field)
        selections = fixed * sum(
            n * and_selection(w) for w, n in widths.items()
        ) + chunks * and_selection(PEDERSEN_CHUNK_BITS)
        windows = sum(widths.values())
    else:
        # A prime field keeps the estimate's windows, whose selections are in its gates for a
        # multiplication.
        selections, windows = 0, RECOVERY_ESTIMATE_WINDOWS
    frozen, live = part.get(Op.FROZEN_PATH, 0), part.get(Op.LIVE_PATH, 0)
    bare = part.get(Op.FROZEN_PATH_BARE, 0)
    return (
        sum(part.get(op, 0) * units for op, units in OP_UNITS[logic_unit(field)].items())
        + ops_field_mults(part, windows, False) * recovery_mult(field)
        # BitZ tests a relation as an integer, as the fingerprint route does; the others
        # reduce a multiple by the curve's constant first.
        + ops_jubjub_mults(
            part, windows, field not in AND_LOGIC_ARITHS, field != Arithmetization.BITZ
        )
        * jubjub_mult(field)
        + selections
        + (leaves * study_cost(field, hp, "ciphertext_leaf") if leaves else 0)
        + (rho_leaves * study_cost(field, hp, "ciphertext_rho_leaf") if rho_leaves else 0)
        + (frozen * recovery_path(field, hp) if frozen else 0)
        + (bare * recovery_path(field, hp, False) if bare else 0)
        + (live * ironwood_joinsplit_path(field, hp) if live else 0)
        + part.get(Op.RANGE_VALUE, 0) * range_digits(field, IRONWOOD_VALUE_BITS)
        + part.get(Op.RANGE_FIELD, 0) * range_digits(field, BITS_PER_VALUE)
    )


def recovery_kishu_mults(route):
    """The recovery circuit's multiplications over Pallas's base field in Kishu, at the
    route's windows."""
    return ops_field_mults(RECOVERY, sum(curve_counts("fixed_base_full", route)[1].values()), False)


def and_logic_recovery_mults(field):
    """The same in an arithmetization whose bit logic is AND gates, at its windows."""
    return ops_field_mults(RECOVERY, sum(and_logic_widths(field).values()), False)


def recovery_cost(field, hp):
    """The recovery circuit in the unit of `field`'s arithmetization, its Merkle path under
    policy `hp` where the field has a Poseidon; the bit arithmetizations hash it with BLAKE3
    under either."""
    return ops_units(RECOVERY, field, hp)


def recovery_piop(route, hp=HashPolicy.BLAKE3):
    """The recovery circuit's constraint counts in Kishu's PIOP, by multiplication route."""
    return ops_kishu(RECOVERY, route, hp)[1]


def recovery_key_part(route):
    """The key's part of the recovery circuit in Kishu: its digits and constraint counts. It
    has no path, so no policy changes it."""
    return ops_kishu(RECOVERY_KEY, route, HashPolicy.BLAKE3)


def recovery_note_piop(route, hp=HashPolicy.BLAKE3):
    """A note's part of the recovery circuit's constraint counts in Kishu."""
    return ops_kishu(RECOVERY_NOTE, route, hp)[1]


def recovery_shared_cost(field, hp, notes):
    """A recovery of `notes` notes under one incoming viewing key, the key's part once."""
    return ops_units(ops_sum((1, RECOVERY_KEY), (notes, RECOVERY_NOTE)), field, hp)


# The IronwoodJoinSplit circuit: a transfer within the Ironwood pool by the Recovery Statement,
# shaped as Sprout's JoinSplit is, two notes in and two notes out (the user, 2026-12-05). The
# two inputs share their keys up to (ak, nk, rivk_ext), and that part is proved once. Sharing an
# incoming viewing key would force both inputs to one scope, external or internal, so that a
# received note could not be spent with the wallet's own change. So the circuit commits to
# both incoming viewing keys, once each, and each input takes one (the user, 2026-12-05).
# The two commitments hash the same message, ak and nk, and differ only in their randomness,
# rivk. So the second costs its fixed-base multiplication [rivk] R and no chunks, with no
# further BLAKE2b compression, since the internal rivk is computed already. Each input has its
# Merkle path to a shared anchor. Each output is a new Ironwood note's commitment:
# NoteCommit's Sinsemilla chunks with their additions, and the fixed-base multiplication
# [rcm] R. An output's rho is an input's nullifier, which the circuit has already. Its psi
# and rcm are derived from its rseed in the circuit, as an input's are: three BLAKE2b
# compressions and two reductions. ZIP 2005 has no statement for outputs, since it takes
# notes to be made while discrete logarithms are hard. This circuit makes notes at a time when
# they may no longer be hard, and a commitment whose randomness is free could then be opened to another
# note (the user, 2026-12-06). Balance is checked in the proof against one public value, the
# signed net value that leaves the pool (the user, 2026-12-06), so that there are no value
# commitments and no binding signature. Each of the five values is charged a range check of
# its width.
#
# The keys are derived from sk, as where ZIP 2005 has use_qsk = false (the user, 2026-12-06).
# An auxiliary input, `derivation`, takes the place of use_qsk (the user, 2026-12-28), and
# this statement is its case SK. RedDSA rests on discrete logarithms, so the circuit has no rk
# and no alpha: knowledge of sk, with SigHash a public input, authorizes the spend. Against
# the recovery circuit the key's part has no BLAKE3
# compression of H^qk, and an input has neither [alpha] G nor its addition to ak. An input or an output may be a dummy
# note of value zero, as in Sprout: an input's Merkle path is checked only if its value is
# not zero, at one field multiplication an input. An output proves nothing about its address
# but that g_d and pk_d are points of the curve, g_d not the identity (the user, 2026-12-06),
# as an input's g_d is: three field multiplications a point, for y^2 = x^3 + 5. As in ZIP
# 2005, ak is not the identity, at one multiplication, and an input's rho is given by its
# canonical encoding, at a range check of a field element's width.
POINT_CHECK_MULTS = 3
IRONWOOD_JOINSPLIT_INPUTS, IRONWOOD_JOINSPLIT_OUTPUTS = 2, 2
IRONWOOD_RANGED_VALUES = 5  # two inputs', two outputs', and the public net value
# The circuit's parts, each with how many times the circuit has it, in the order of its
# statement's table.
IRONWOOD_JOINSPLIT_PARTS = {
    "keys": (1, {Op.BLAKE2B: 4, Op.CHUNK: 51, Op.FIXED_BASE: 2, Op.REDUCTION: 4}),
    "second_ivk": (1, {Op.FIXED_BASE: 1}),  # Commit^ivk again: [rivk] R alone
    "input": (
        IRONWOOD_JOINSPLIT_INPUTS,
        {
            Op.BLAKE2B: 3,
            Op.CHUNK: 109,
            Op.FIXED_BASE: 2,  # [rcm] R, and the nullifier's
            Op.VARIABLE_BASE: 1,
            Op.POSEIDON_PALLAS: 1,
            Op.ADDITION: 1,  # of cm, in the nullifier
            Op.REDUCTION: 2,
        },
    ),
    "input_path": (IRONWOOD_JOINSPLIT_INPUTS, {Op.LIVE_PATH: 1}),
    "output": (
        IRONWOOD_JOINSPLIT_OUTPUTS,
        {Op.BLAKE2B: 3, Op.CHUNK: 109, Op.FIXED_BASE: 1, Op.REDUCTION: 2},
    ),
    "balance": (1, {Op.RANGE_VALUE: IRONWOOD_RANGED_VALUES}),
    "checks": (
        1,
        {
            # ak; each input's dummy path and its g_d; each output's g_d and pk_d
            Op.FIELD_MULT: 1
            + IRONWOOD_JOINSPLIT_INPUTS * (1 + POINT_CHECK_MULTS)
            + IRONWOOD_JOINSPLIT_OUTPUTS * 2 * POINT_CHECK_MULTS,
            Op.RANGE_FIELD: IRONWOOD_JOINSPLIT_INPUTS,  # each input's canonical rho
        },
    ),
}
IRONWOOD_JOINSPLIT = ops_sum(*IRONWOOD_JOINSPLIT_PARTS.values())
# Which operations a part's are, for its row of the statement's table.
IRONWOOD_JOINSPLIT_PART_NOTES = {
    "keys": {
        Op.BLAKE2B: r"$\mathsf{H^{ask}}$, $\mathsf{H^{nk}}$, $\mathsf{H^{rivk\_legacy}}$, $\mathsf{H^{rivk\_int}}$",
        Op.FIXED_BASE: r"$[\mathsf{ask}]\, \mathcal{G}$ and $\mathsf{Commit^{ivk}}$'s randomness",
    },
    "second_ivk": {},
    "input": {
        Op.BLAKE2B: r"$\text{ψ}$, and two for $\mathsf{rcm}$",
        Op.FIXED_BASE: r"$\mathsf{NoteCommit}$'s randomness and the nullifier's",
        Op.VARIABLE_BASE: r"$[\mathsf{ivk}]\, \mathsf{g_d}$",
        Op.ADDITION: r"of $\mathsf{cm}$, in the nullifier",
    },
    "output": {
        Op.BLAKE2B: r"$\text{ψ}$, and two for $\mathsf{rcm}$",
        Op.FIXED_BASE: r"$\mathsf{NoteCommit}$'s randomness",
    },
}
OP_NOUNS = {  # an operation in a table's cell: one of it, and several
    Op.BLAKE2B: ("BLAKE2b compression", "BLAKE2b compressions"),
    Op.SHA256: ("SHA-256 compression", "SHA-256 compressions"),
    Op.BLAKE2S: ("BLAKE2s compression", "BLAKE2s compressions"),
    Op.CHACHA20: ("ChaCha20 block", "ChaCha20 blocks"),
    Op.CHUNK: ("Sinsemilla chunk", "Sinsemilla chunks"),
    Op.FIXED_BASE: ("fixed-base multiplication", "fixed-base multiplications"),
    Op.VARIABLE_BASE: ("variable-base multiplication", "variable-base multiplications"),
    Op.POSEIDON_PALLAS: (
        "Poseidon over Pallas's base field, the nullifier's",
        "Poseidons over Pallas's base field",
    ),
    Op.ADDITION: ("complete addition", "complete additions"),
    Op.REDUCTION: ("reduction of a hash output", "reductions of hash outputs"),
    Op.FIELD_MULT: (
        "other multiplication over Pallas's base field",
        "other multiplications over Pallas's base field",
    ),
    Op.FIXED_BASE_JUBJUB: (
        "fixed-base multiplication on Jubjub",
        "fixed-base multiplications on Jubjub",
    ),
    Op.VARIABLE_BASE_JUBJUB: (
        "variable-base multiplication on Jubjub",
        "variable-base multiplications on Jubjub",
    ),
    Op.PEDERSEN_CHUNK: ("Pedersen chunk", "Pedersen chunks"),
    Op.JUBJUB_ADDITION: ("single addition on Jubjub", "single additions on Jubjub"),
    Op.JUBJUB_DOUBLING: ("single doubling on Jubjub", "single doublings on Jubjub"),
    Op.JUBJUB_MULT: (
        "other multiplication over Jubjub's base field",
        "other multiplications over Jubjub's base field",
    ),
    Op.RANGE_FIELD: ("field element's bits", "field elements' bits"),
    Op.CIPHERTEXT_LEAF: ("hash of the leaf", "hashes of leaves"),
    Op.CIPHERTEXT_RHO_LEAF: ("hash of the leaf", "hashes of leaves"),
}
NUMBER_WORDS = (
    "no",
    "one",
    "two",
    "three",
    "four",
    "five",
    "six",
    "seven",
    "eight",
    "nine",
    "ten",
    "eleven",
    "twelve",
    "thirteen",
)


def ops_text(part, notes):
    """A part's operations as a table's cell: each kind with its count, in words where the
    count is small, and which ones they are where `notes` says."""
    assert set(part) <= set(OP_NOUNS), part
    phrases = []
    for op, (one, several) in OP_NOUNS.items():
        n = part.get(op, 0)
        if n == 0:
            continue
        count = NUMBER_WORDS[n] if n < len(NUMBER_WORDS) else fmt(n)
        phrase = f"{count} {one if n == 1 else several}"
        phrases.append(phrase + (f" ({notes[op]})" if op in notes else ""))
    return "; ".join(phrases)


IRONWOOD_JOINSPLIT_CHECK_MULTS = IRONWOOD_JOINSPLIT_PARTS["checks"][1][Op.FIELD_MULT]
# An input and a note of the recovery circuit differ in [alpha] G and its addition, and in
# their trees; an output is NoteCommit with psi and rcm derived.
assert IRONWOOD_JOINSPLIT_PARTS["output"][1][Op.CHUNK] == RECOVERY_NOTE[Op.CHUNK]
assert (
    ops_sum(
        (1, IRONWOOD_JOINSPLIT_PARTS["input"][1]),
        (1, {Op.FIXED_BASE: 1, Op.ADDITION: 1, Op.FROZEN_PATH: 1}),
    )
    == RECOVERY_NOTE
)


def ironwood_joinsplit_part(name, field, hp):
    """One of the IronwoodJoinSplit's parts, once, in the unit of `field`'s arithmetization."""
    return ops_units(IRONWOOD_JOINSPLIT_PARTS[name][1], field, hp)


def ironwood_output_part(route):
    """An Ironwood output note in Kishu: NoteCommit, and psi and rcm derived from rseed."""
    return ops_kishu(IRONWOOD_JOINSPLIT_PARTS["output"][1], route, HashPolicy.BLAKE3)


def ironwood_joinsplit_cost(field, hp):
    """The IronwoodJoinSplit circuit in the unit of `field`'s arithmetization."""
    return ops_units(IRONWOOD_JOINSPLIT, field, hp)


def ironwood_joinsplit_piop(route, hp=HashPolicy.BLAKE3):
    """The IronwoodJoinSplit circuit's constraint counts in Kishu. Its inputs' paths are in a
    tree that is not frozen: every level is hashed, and there is no cap."""
    return ops_kishu(IRONWOOD_JOINSPLIT, route, hp)[1]


# The SproutRecovery circuit: two Sprout notes in, and no outputs. An input is
# the JoinSplit statement's conditions for an old note, which are all SHA-256: the paying key
# from the spending key and the nullifier are a compression each, and the note commitment is
# two, its message being 840 bits. Its path is in the Sprout pool's rehashed tree, charged as
# the model's frozen tree without a hash of the leaf, which is the note commitment itself:
# RECOVERY_TREE_HEIGHT levels for now (the user, 2026-12-13), though the Sprout tree's
# commitments, not yet counted, might need fewer. The inputs share no key. Balance is a range
# check of each input's value and of the public value that leaves the pool, and the checks are
# a dummy input's path.
SPROUT_RECOVERY_INPUTS = 2
SPROUT_RECOVERY_PARTS = {
    "input": (SPROUT_RECOVERY_INPUTS, {Op.SHA256: 4}),
    "input_path": (SPROUT_RECOVERY_INPUTS, {Op.FROZEN_PATH_BARE: 1}),
    # each input's value, and the public value that leaves the pool
    "balance": (1, {Op.RANGE_VALUE: SPROUT_RECOVERY_INPUTS + 1}),
    "checks": (1, {Op.FIELD_MULT: SPROUT_RECOVERY_INPUTS}),  # each input's dummy path
}
SPROUT_RECOVERY = ops_sum(*SPROUT_RECOVERY_PARTS.values())
SPROUT_RECOVERY_PART_NOTES = {
    "input": {
        Op.SHA256: r"$\mathsf{PRF^{addr}}$, $\mathsf{PRF^{nfSprout}}$, and two for $\mathsf{NoteCommit^{Sprout}}$"
    },
}


def sprout_recovery_part(name, field, hp):
    """One of the SproutRecovery circuit's parts, once, in the unit of `field`'s
    arithmetization."""
    return ops_units(SPROUT_RECOVERY_PARTS[name][1], field, hp)


def sprout_recovery_cost(field, hp):
    """The SproutRecovery circuit in the unit of `field`'s arithmetization."""
    return ops_units(SPROUT_RECOVERY, field, hp)


# The SaplingRecovery circuit: two Sapling notes in, and no outputs.
#
# The keys, once, are ask and ak. The statement derives ask from a spending key, as the
# specification's § 4.2.2 has it, or by one ZIP 32 step from a parent's key. Each derivation
# has one call of
# PRF^expand for ask, and the circuit shares that call between the derivations. The selection
# between the derivations is not counted. The count is:
#
# - PRF^expand for I, with a message of 165 bytes, which is two BLAKE2b compressions;
# - PRF^expand for ask, a compression, with its reduction;
# - [ask] G; and
# - the encoding of ak, a field element's bits.
#
# An input has its own nk and ivk. nk is the multiple by the cofactor of a witnessed point,
# and ivk is CRH^ivk of ak and nk, a BLAKE2s compression. The input decrypts its ciphertext
# and opens its commitment:
#
# - the shared secret [ivk] epk and the transmission key [ivk] g_d;
# - KDF^Sapling and PRF^expand for rcm, a BLAKE2b compression each, with rcm's reduction;
# - a ChaCha20 block;
# - DiversifyHash, a BLAKE2s compression after its constant first block, and the nullifier's
#   PRF, another;
# - NoteCommit's Pedersen hash of 582 bits, 194 chunks, and its randomness [rcm] R;
# - nine single doublings, for the cofactor on nk's witnessed point, on the shared secret,
#   and in DiversifyHash;
# - single additions:
#   - of each of the Pedersen hash's four segments;
#   - of NoteCommit's two parts; and
#   - in the mixing hash, [pos] J in eleven windows and its addition to the commitment;
# - other multiplications over Jubjub's base field, counted by hand:
#   - three checks that a point is on the curve, of nk's witnessed point, of epk, and of
#     DiversifyHash's;
#   - each segment's conversion from the Montgomery form;
#   - that g_d is not of small order;
#   - that ivk is not zero; and
#   - the dummy note's condition;
# - eight values as a field element's bits:
#   - the encodings of nk, epk, the shared secret, g_d, pk_d, and the nullifier's point;
#   - DiversifyHash's decoding; and
#   - the commitment's coordinate in the leaf; and
# - the leaf's hash. The leaf holds the commitment, the ephemeral key, and 52 bytes, and its
#   hash is a message of the tree's hash, with as many compressions as that hash needs.
#
# The path is the model's frozen tree from that leaf.
#
# An input of value zero reveals the nullifier's hash under another personalization. That
# selection is not counted: it sets constant bits of the hash's initial state from one bit.
SAPLING_NOTE_COMMIT_BITS = 6 + 2 * 256 + 64
SAPLING_PEDERSEN_CHUNKS = ceil_div(SAPLING_NOTE_COMMIT_BITS, PEDERSEN_CHUNK_BITS)
SAPLING_PEDERSEN_SEGMENTS = ceil_div(SAPLING_PEDERSEN_CHUNKS, 63)
SAPLING_POSITION_WINDOWS = ceil_div(32, 3)
SAPLING_INPUT_ADDITIONS = SAPLING_PEDERSEN_SEGMENTS + 1 + SAPLING_POSITION_WINDOWS + 1
SAPLING_INPUT_DOUBLINGS = 3 * 3  # the cofactor, three times
# three points on the curve, each segment's conversion, g_d's order, that ivk is not zero, and
# the dummy note
SAPLING_INPUT_OTHER_MULTS = 3 * 4 + SAPLING_PEDERSEN_SEGMENTS * 2 + 2 + 2 + 1
SAPLING_RECOVERY_INPUTS = 2
SAPLING_RECOVERY_PARTS = {
    "keys": (
        1,
        {
            Op.BLAKE2B: 3,
            Op.FIXED_BASE_JUBJUB: 1,
            Op.REDUCTION: 1,
            Op.RANGE_FIELD: 1,
        },
    ),
    "input": (
        SAPLING_RECOVERY_INPUTS,
        {
            Op.BLAKE2B: 2,
            Op.BLAKE2S: 3,
            Op.CHACHA20: 1,
            Op.FIXED_BASE_JUBJUB: 1,
            Op.VARIABLE_BASE_JUBJUB: 2,
            Op.PEDERSEN_CHUNK: SAPLING_PEDERSEN_CHUNKS,
            Op.JUBJUB_ADDITION: SAPLING_INPUT_ADDITIONS,
            Op.JUBJUB_DOUBLING: SAPLING_INPUT_DOUBLINGS,
            Op.JUBJUB_MULT: SAPLING_INPUT_OTHER_MULTS,
            Op.REDUCTION: 1,
            Op.RANGE_FIELD: 8,
            Op.CIPHERTEXT_LEAF: 1,
        },
    ),
    "input_path": (SAPLING_RECOVERY_INPUTS, {Op.FROZEN_PATH_BARE: 1}),
    # each input's value, and the public value that leaves the pool
    "balance": (1, {Op.RANGE_VALUE: SAPLING_RECOVERY_INPUTS + 1}),
    # The pre-quantum spend limit: a range check of the limit, the comparison of the value that
    # leaves the pool with it, and the witnessed ask as a field element's bits. The selection of
    # whether ask has to be derived is not counted, as the selection between the derivations
    # is not.
    "limit": (1, {Op.RANGE_VALUE: 2, Op.RANGE_FIELD: 1}),
}
SAPLING_RECOVERY = ops_sum(*SAPLING_RECOVERY_PARTS.values())
SAPLING_RECOVERY_PART_NOTES = {
    "keys": {
        Op.BLAKE2B: r"two for $I$, and one for $\mathsf{ask}$",
        Op.FIXED_BASE_JUBJUB: r"$[\mathsf{ask}]\, \mathcal{G}$",
        Op.RANGE_FIELD: r"the encoding of $\mathsf{ak}$",
    },
    "input": {
        Op.BLAKE2B: r"$\mathsf{KDF^{Sapling}}$, and $\mathsf{rcm}$'s",
        Op.BLAKE2S: r"$\mathsf{CRH^{ivk}}$, $\mathsf{DiversifyHash}$'s, and the nullifier's",
        Op.FIXED_BASE_JUBJUB: r"$\mathsf{NoteCommit}$'s randomness",
        Op.VARIABLE_BASE_JUBJUB: r"$[\mathsf{ivk}]\, \mathsf{epk}$ and $[\mathsf{ivk}]\, \mathsf{g_d}$",
        Op.PEDERSEN_CHUNK: r"$\mathsf{NoteCommit}$'s",
        Op.RANGE_FIELD: r"seven points' encodings or decodings, and the commitment's coordinate",
    },
}


def sapling_recovery_part(name, field, hp):
    """One of the SaplingRecovery circuit's parts, once, in the unit of `field`'s
    arithmetization."""
    return ops_units(SAPLING_RECOVERY_PARTS[name][1], field, hp)


def sapling_recovery_cost(field, hp):
    """The SaplingRecovery circuit in the unit of `field`'s arithmetization."""
    return ops_units(SAPLING_RECOVERY, field, hp)


def sapling_recovery_piop(route, hp=HashPolicy.BLAKE3):
    """The SaplingRecovery circuit's constraint counts in Kishu."""
    return ops_kishu(SAPLING_RECOVERY, route, hp)[1]


# DiversifyHash^Orchard in a circuit: the group hash into Pallas of a diversifier. Its hash to
# the field is three BLAKE2b compressions after the constant first block, for the digest and
# the two elements, with their reductions. Each element is mapped to a point of iso-Pallas and
# taken through the isogeny, and the two points are added. A map with its isogeny is
# DIVERSIFY_HASH_MAP_MULTS multiplications over Pallas's base field. They are counted by hand
# from the specification's algorithm, with every multiplication by a constant included, since
# an emulated one still needs a reduction:
#   - 20 for the simplified SWU map's two candidates and g at each;
#   - 9 to choose the candidate and check that g there is a square;
#   - 2 for the division;
#   - 8 for the isogeny's x-coordinate;
#   - 13 for a y-coordinate, its passage through the isogeny, and its sign.
# Two more are for the result's not being the identity. This is an estimate until a gadget is
# written.
DIVERSIFY_HASH_MAP_MULTS = 20 + 9 + 2 + 8 + 13
DIVERSIFY_HASH = {
    Op.BLAKE2B: 3,
    Op.REDUCTION: 2,
    Op.FIELD_MULT: 2 * DIVERSIFY_HASH_MAP_MULTS + 2,
    Op.ADDITION: 1,
}

# The OrchardRecovery circuit, in its form with the ciphertext and with the diversified base
# pinned by DiversifyHash (the user, 2026-12-12): two Orchard notes in, and no outputs. Its
# keys are the IronwoodJoinSplit's, both incoming viewing keys. An input has Orchard's
# derivations, the decryption, and DiversifyHash:
#   - psi and rcm, a BLAKE2b compression each, where the IronwoodJoinSplit's rcm takes two,
#     with their reductions;
#   - NoteCommit's chunks and its randomness, the transmission key [ivk] g_d, and the
#     nullifier with its Poseidon, its fixed-base multiplication, and its addition of the
#     commitment, as the IronwoodJoinSplit's input has them;
#   - the shared secret [ivk] epk, KDF^Orchard's BLAKE2b compression, and a ChaCha20 block;
#   - DiversifyHash of the decrypted diversifier;
#   - three values as a field element's bits: the encodings of the ephemeral key and of the
#     shared secret, and the commitment's coordinate in the leaf;
#   - the hash of the leaf, which holds the note's rho as well as what a Sapling leaf holds,
#     and the path from it in the model's frozen tree.
# The checks are that ak is not the identity; for each input, the dummy note's condition and
# that the ephemeral key is a point of the curve and not the identity; and each input's
# canonical rho.
#
# An input of value zero reveals the coordinate of [psi] K in place of a nullifier. That
# selection is not counted.
ORCHARD_RECOVERY_INPUTS = 2
ORCHARD_RECOVERY_PARTS = {
    "keys": IRONWOOD_JOINSPLIT_PARTS["keys"],
    "second_ivk": IRONWOOD_JOINSPLIT_PARTS["second_ivk"],
    "input": (
        ORCHARD_RECOVERY_INPUTS,
        ops_sum(
            (
                1,
                {
                    Op.BLAKE2B: 3,  # psi, rcm, and the ciphertext's key
                    Op.CHACHA20: 1,
                    Op.CHUNK: 109,
                    Op.FIXED_BASE: 2,  # [rcm] R, and the nullifier's
                    Op.VARIABLE_BASE: 2,  # [ivk] g_d and [ivk] epk
                    Op.POSEIDON_PALLAS: 1,
                    Op.ADDITION: 1,  # of cm, in the nullifier
                    Op.REDUCTION: 2,
                    Op.RANGE_FIELD: 3,
                    Op.CIPHERTEXT_RHO_LEAF: 1,
                },
            ),
            (1, DIVERSIFY_HASH),
        ),
    ),
    "input_path": (ORCHARD_RECOVERY_INPUTS, {Op.FROZEN_PATH_BARE: 1}),
    # each input's value, and the public value that leaves the pool
    "balance": (1, {Op.RANGE_VALUE: ORCHARD_RECOVERY_INPUTS + 1}),
    "checks": (
        1,
        {
            Op.FIELD_MULT: 1 + ORCHARD_RECOVERY_INPUTS * (1 + POINT_CHECK_MULTS + 1),
            Op.RANGE_FIELD: ORCHARD_RECOVERY_INPUTS,  # each input's canonical rho
        },
    ),
}
ORCHARD_RECOVERY = ops_sum(*ORCHARD_RECOVERY_PARTS.values())
ORCHARD_RECOVERY_PART_NOTES = {
    "input": {
        Op.BLAKE2B: r"$\text{ψ}$, $\mathsf{rcm}$, the ciphertext's key, and three for $\mathsf{DiversifyHash}$",
        Op.FIXED_BASE: r"$\mathsf{NoteCommit}$'s randomness and the nullifier's",
        Op.VARIABLE_BASE: r"$[\mathsf{ivk}]\, \mathsf{g_d}$ and $[\mathsf{ivk}]\, \mathsf{epk}$",
        Op.ADDITION: r"of $\mathsf{cm}$ in the nullifier, and in $\mathsf{DiversifyHash}$",
        Op.FIELD_MULT: r"$\mathsf{DiversifyHash}$'s two maps and isogenies",
        Op.RANGE_FIELD: r"two points' encodings, and the commitment's coordinate",
    },
}


def orchard_recovery_part(name, field, hp):
    """One of the OrchardRecovery circuit's parts, once, in the unit of `field`'s
    arithmetization."""
    return ops_units(ORCHARD_RECOVERY_PARTS[name][1], field, hp)


def orchard_recovery_cost(field, hp):
    """The OrchardRecovery circuit in the unit of `field`'s arithmetization."""
    return ops_units(ORCHARD_RECOVERY, field, hp)


def orchard_recovery_piop(route, hp=HashPolicy.BLAKE3):
    """The OrchardRecovery circuit's constraint counts in Kishu."""
    return ops_kishu(ORCHARD_RECOVERY, route, hp)[1]


def sprout_recovery_piop(route, hp=HashPolicy.BLAKE3):
    """The SproutRecovery circuit's constraint counts in Kishu."""
    return ops_kishu(SPROUT_RECOVERY, route, hp)[1]


def path_piop(hp=HashPolicy.BLAKE3):
    return piop_sum(study_piop(hp, "node", times=PATH_HASHES))


def tachyon_node_piop(route, node, hp=HashPolicy.BLAKE3):
    perms, scalars, openings, _, other = tachyon_step_parts(node)
    widths = [tachyon_windows(KISHU_ARITH[route], bits) for bits in scalars]
    windows = sum(sum(w.values()) for w in widths)
    mults = windows * WINDOW_ADDITION_GATES + openings * OPENING_GATES
    return piop_sum(
        study_piop(hp, "node", times=perms),
        *((n, selection(w)[1]) for ws in widths for w, n in ws.items()),
        (mults, MULT_ROUTES[route][1]),
        (other, BIT_CHECK_PIOP),
    )


# AND gates per field multiplication in a Boolean circuit, a carry-less product of the field's
# width: Karatsuba at 128 and 256 bits, where its halving is exact; at 192 bits Toom-3 in
# characteristic 2 (Bodrato, WAIFI 2007), five products in place of a three-limb Karatsuba's
# six: three of 64 bits at the points 0, 1 and infinity, and two at x and x + 1, where a
# three-piece operand evaluates to 66 bits, a 64-bit product plus the cross terms of the two
# extra bits. Toom's other points are polynomials in x, which lengthen the pieces by their
# degree times k - 1, so larger k gains nothing at these widths and nothing at powers of two.
# Here, before the applications, since Zoodles prices its set bookkeeping with it.
CLMUL_ANDS = {
    128: 3**7,
    191: 3 * 3**6 + 2 * (3**6 + 2 * 2 * 64 + 4),
    192: 3 * 3**6 + 2 * (3**6 + 2 * 2 * 64 + 4),
    256: 3**8,
}


# ---- Zoodles, a spend protocol without Pasta arithmetic ------------------------------------
# A sketch (2026-11-21) of a shielded protocol with no curve arithmetic at all, named for the
# pasta-free noodle. It keeps Tachyon's architecture: the proof tree above without the
# rerandomization, and a note's membership and unspentness attested by a background lineage
# over the chain's anchors rather than by a Merkle path in the spend. The published tachygrams,
# a spend's two epoch nullifiers, an output's commitment and padding, and the fee step's change
# commitment, are roots of set polynomials that the merges multiply at the challenge. In Tachyon
# the set polynomials are Pedersen vector commitments and the bridge hash a Pedersen hash onto
# Pallas; here they are the proof system's own committed vectors with evaluation claims, and
# the bridge hash a BLAKE3 hash of the commitment, computed natively. A tachygram is an element
# of a 256-bit extension of the checking field (Pasta's own field; a quadratic extension of a
# 128-bit field or of Kishu's E; a quartic one of Goldilocks), so a root costs one
# multiplication there by Karatsuba, and an opening one more evaluation claim, absorbed by the
# merge above and folded by CLAIM_GATES multiplications. The curve goes. Amounts are
# range-checked and summed in the PCD headers in place of value commitments and the binding
# signature. Spend authorization is one of two methods per input. The first is a Sprout-like
# preimage check: the payment key is the BLAKE3 hash of the nullifier key and the quantum key,
# and the spend proves the quantum key's derivation from the quantum spending key too, two
# compressions where Tachyon's spend step derives the payment key alone. The second is a
# leanSPHINCS signature with one of LEANSPHINCS_VERIFY's hashes over a transaction digest
# (ZOODLES_SIGHASH_BYTES below), verified in the circuit with the public key as a witness,
# since the zero-knowledge fold hides it. The fee step fixes the fee last and hashes the change note,
# the maximum-fee note's value less the fee, as Tachyon's does. Every hash is BLAKE3 under
# either policy. The lineage's steps run in the background and are not in the transaction, as
# Tachyon's are not; `zoodles_epoch` below prices one epoch of them. The simpler variant
# `zoodles_merkle` proves a 32-level Merkle path under the page's policy in each spend
# instead, opening the note and deriving one nullifier there, with no set polynomials.
# Per node: BLAKE3 compressions, roots or products of set polynomials, openings at the
# challenge, and bits of range checks and header sums. A spend's bind step derives the two
# nullifiers and range-checks the epoch and the amount; its action step opens the payment key,
# under the preimage method derives the quantum key as well, and roots the nullifiers; an output's bind step hashes the commitment and the padding and
# range-checks the amount; its action step roots them; a merge multiplies the two sets and sums
# the amounts; the fee step hashes the change note, range-checks the slack, the fee and the
# change, and roots the change commitment.
ZOODLES_INPUTS = 2
ZOODLES_OUTPUTS = 2
ZOODLES_NOTE_COMPRESSIONS = 2
ZOODLES_AMOUNT_BITS = 51
# Tachyon's EPOCH_MAX + 1 is 2^32 block heights over epochs of 4,096 (constants.rs).
ZOODLES_EPOCH_BITS = 20
ZOODLES_SUM_BITS = 64
# A preimage check needs no transaction digest: it is proved inside the spend step, which the
# tree binds to the rest of the transaction, directly and through the PCD headers. A signature
# is made outside the proof, so its message must bind the transaction's effecting data: each
# spend's two epoch nullifiers, each output's commitment, the change commitment, the fee and
# the epoch (ZOODLES_SIGHASH_BYTES). An output's padding tachygram need not be in it, since
# the digest is never visible outside the step. The digest is a PCD header value: each spend
# verifies its signature over it, and the fee step recomputes it from the nullifiers and
# commitments that its children's headers carry, which a small transaction's headers hold
# (the user's design, 2026-11-21). The Merkle variant's digest is the same over its one
# nullifier a spend.
ZOODLES_TACHYGRAM_BITS = 256
ZOODLES_SIGHASH_BYTES = (
    (2 * ZOODLES_INPUTS + ZOODLES_OUTPUTS + 1) * ZOODLES_TACHYGRAM_BITS // 8
    + ZOODLES_SUM_BITS // 8
    + ceil_div(ZOODLES_EPOCH_BITS, 8)
)
ZOODLES_SIGHASH_COMPRESSIONS = blake3_compressions(ZOODLES_SIGHASH_BYTES)
ZOODLES_MERKLE_SIGHASH_BYTES = (
    (ZOODLES_INPUTS + ZOODLES_OUTPUTS + 1) * ZOODLES_TACHYGRAM_BITS // 8
    + ZOODLES_SUM_BITS // 8
    + ceil_div(ZOODLES_EPOCH_BITS, 8)
)
ZOODLES_MERKLE_SIGHASH_COMPRESSIONS = blake3_compressions(ZOODLES_MERKLE_SIGHASH_BYTES)
# SLH-DSA at NIST's 192-bit level (FIPS 205, SLH-DSA-SHAKE-192s), as a spend authorization for
# illustration only (the user, 2026-11-26): a signature scheme at that level compounds its
# cost with the proof system's. Its parameters: n, the hypertree's height and layers, a
# layer's height, and FORS's tree height and count.
SLHDSA_192S = dict(n=24, h=63, d=7, hp=9, a=14, k=17, lg_w=4)
# The same level's parameter set for fast signing, for the comparison that explains the choice
# of the other: its 22 hypertree layers each cost the verifier a WOTS+ public key.
SLHDSA_192F = dict(n=24, h=66, d=22, hp=3, a=8, k=33, lg_w=4)
SHAKE256_RATE = 136
SLHDSA_ADRS_BYTES = 32


def slhdsa_chains(params):
    """The chains of a WOTS+ key: the digest's digits to the base w, and their checksum's."""
    w = 2 ** params["lg_w"]
    len1 = ceil_div(8 * params["n"], params["lg_w"])
    return len1 + math.floor(math.log2(len1 * (w - 1)) / params["lg_w"]) + 1


def slhdsa_shake(params, message_bytes):
    """(Keccak permutations to verify, signature bytes) of SLH-DSA with SHAKE256 for the
    parameter set, on a message of `message_bytes`: the message digest, FORS's k leaves with
    their paths and the roots' compression, and for each hypertree layer a WOTS+ public key
    from its signature, len chains at half their w - 1 steps expected, its compression, and
    the layer's path. Each call absorbs the public seed, an address, and its input."""
    n, w = params["n"], 2 ** params["lg_w"]
    perms = lambda input_bytes: ceil_div(n + SLHDSA_ADRS_BYTES + input_bytes + 1, SHAKE256_RATE)
    chain_step, node = perms(n), perms(2 * n)
    chains = slhdsa_chains(params)
    layer = chains * (w - 1) / 2 * chain_step + perms(chains * n) + params["hp"] * node
    fors = params["k"] * (chain_step + params["a"] * node) + perms(params["k"] * n)
    digest = ceil_div(3 * n + message_bytes + 1, SHAKE256_RATE)
    signature = (1 + params["k"] * (1 + params["a"]) + params["h"] + params["d"] * chains) * n
    return round(digest + fors + params["d"] * layer), signature


SLHDSA_192S_VERIFY, SLHDSA_192S_SIG_BYTES = slhdsa_shake(SLHDSA_192S, 32)
SLHDSA_192F_VERIFY, SLHDSA_192F_SIG_BYTES = slhdsa_shake(SLHDSA_192F, 32)
# FIPS 205, Table 2
assert (SLHDSA_192S_SIG_BYTES, SLHDSA_192F_SIG_BYTES) == (16_224, 35_664)
# BLINCS (BLINCS-BLAKE3-q40-7-7-7-7-14, PID 0x56), from its specification at
# servil-software-factory/blincs-paper, revision BLINCS_REVISION: a stateless hash-based
# signature over keyed BLAKE3 with 128-bit nodes, a budget of 2^40 signatures, a FORS of 15
# trees of height 12, and a hypertree of five layers of heights 7, 7, 7, 7, and 14 whose
# one-time signatures are checksummed Winternitz chains of 63 steps, 24 to a layer. Every
# public hash is one compression. A verification is 370 compressions, the message's, and the
# chain steps (the specification's section "Exact BLAKE3 Compression Counts"). The steps of a
# layer depend on the signed value, from 60 to 1,386. A circuit's size cannot depend on a
# private signature, so the verifier in a circuit is costed at the largest count (the user,
# 2026-12-04); routing the steps to their chains is not charged. The message is a
# transaction's digest, one compression.
BLINCS_REVISION = "e5e72bd"
BLINCS_VERIFY_FIXED = 370
BLINCS_LAYERS = 5
BLINCS_LAYER_STEPS_MAX = 1386
BLINCS_LAYER_STEPS_MEAN = 90279 / 128
BLINCS_VERIFY_MAX = BLINCS_VERIFY_FIXED + 1 + BLINCS_LAYERS * BLINCS_LAYER_STEPS_MAX
BLINCS_VERIFY_MEAN = BLINCS_VERIFY_FIXED + 1 + BLINCS_LAYERS * BLINCS_LAYER_STEPS_MEAN
BLINCS_SIG_BYTES = 5760
assert BLINCS_VERIFY_MAX == 7301 and round(BLINCS_VERIFY_MEAN, 1) == 3897.5  # its table
# Bonsai (ZPQ-SHA2-160), from its specification at valargroup/bonsai, revision
# BONSAI_REVISION: a stateless hash-based signature with nodes of 160 bits, a FORS of 18 trees
# of height 10, and a hypertree of three layers, 32 levels in all, whose one-time signatures
# are 53 chains of seven steps with a fixed sum of digits (WOTS+C). Its hashes are SHA-256,
# for a chain step, a FORS leaf, and a layer's digit hash, and SHA-512, for a tree's parent,
# the hash of the FORS roots, a one-time public key, and the message digest's two stages,
# each truncated to 20 bytes but for the digest. The fixed sum makes the verifier's work the
# same for every signature: 53 x 7 - 232 chain steps a layer. Which chain each step is in
# depends on the digits; assigning the steps is not charged, as it is not for leanSPHINCS.
#
# A chain step or a tree parent begins with the public seed padded to a whole block, so that
# block's compression is done once for each hash, and each call after it is the blocks of an
# address of 22 bytes and its nodes. The seed is a witness in a circuit, so the two first
# blocks are compressions there. A call's last compression outputs the words that its
# truncated digest takes: five of SHA-256's eight, and three of SHA-512's. The message is a
# transaction's digest, 32 bytes, after a label, the randomizer, and the public key, 80 bytes.
BONSAI_REVISION = "1459046"
BONSAI_SIG_BYTES = 7812
BONSAI_NODE, BONSAI_ADDRESS = 20, 22
BONSAI_LAYERS, BONSAI_TREE_LEVELS = 3, 32
BONSAI_CHAINS, BONSAI_CHAIN_STEPS, BONSAI_DIGIT_SUM = 53, 7, 232
BONSAI_LAYER_STEPS = BONSAI_CHAINS * BONSAI_CHAIN_STEPS - BONSAI_DIGIT_SUM
BONSAI_FORS_TREES, BONSAI_FORS_HEIGHT = 18, 10
BONSAI_DIGIT_HASH_BYTES = 86  # a label, the seed, an address, the signed node, and a counter
BONSAI_DIGEST_PREFIX_BYTES = 80  # a label, the randomizer, and the public key
BONSAI_DIGEST_SECOND_BYTES = 128  # a label, the randomizer, the seed, the first stage, zeros
BONSAI_DIGEST_WORDS = 4  # of the second stage's eight: 18 indices of 10 bits and a position of 32


def sha2_blocks(bytes_, block, padding):
    """The compressions of a SHA-2 message of `bytes_`, with its padding."""
    return ceil_div(bytes_ + padding, block)


def blake2_blocks(bytes_, block):
    """The compressions of a BLAKE2 message of `bytes_`, which has no padding of its own."""
    return max(1, ceil_div(bytes_, block))


def bonsai_sha256(blocks=lambda n: sha2_blocks(n, SHA256_BLOCK, SHA256_PADDING)):
    """Bonsai's SHA-256 compressions in one verification, by the words output: a call's last
    compression at its digest's five, and a compression within a message at all eight.
    `blocks` gives a message's compressions, for another hash of 32-bit words in its place."""
    steps = BONSAI_LAYERS * BONSAI_LAYER_STEPS + BONSAI_FORS_TREES  # each after the seed's block
    assert blocks(BONSAI_ADDRESS + BONSAI_NODE) == 1
    digit = blocks(BONSAI_DIGIT_HASH_BYTES)
    return {5: steps + BONSAI_LAYERS, SHA2_STATE_WORDS: 1 + BONSAI_LAYERS * (digit - 1)}


def bonsai_sha512(blocks=lambda n: sha2_blocks(n, SHA512_BLOCK, SHA512_PADDING)):
    """Bonsai's SHA-512 compressions in one verification, by the words output; `blocks` as
    for bonsai_sha256, for another hash of 64-bit words."""

    def after_seed(nodes):
        return blocks(BONSAI_ADDRESS + nodes * BONSAI_NODE)

    parents = BONSAI_FORS_TREES * BONSAI_FORS_HEIGHT + BONSAI_TREE_LEVELS
    assert after_seed(2) == 1
    roots, key = after_seed(BONSAI_FORS_TREES), after_seed(BONSAI_CHAINS)
    first = blocks(BONSAI_DIGEST_PREFIX_BYTES + 32)
    second = blocks(BONSAI_DIGEST_SECOND_BYTES)
    within = 1 + (roots - 1) + BONSAI_LAYERS * (key - 1) + (first - 1) + (second - 1)
    return {
        3: parents + 1 + BONSAI_LAYERS,  # a parent, the FORS roots' hash, a one-time key
        SHA2_STATE_WORDS: within + 1,  # within a message, and the digest's first stage
        BONSAI_DIGEST_WORDS: 1,  # the digest's second stage
    }


BONSAI_SHA256, BONSAI_SHA512 = bonsai_sha256(), bonsai_sha512()
assert sum(BONSAI_SHA256.values()) == 442 and sum(BONSAI_SHA512.values()) == 248
# The preferred candidate for Bonsai has BLAKE2s in place of SHA-256 and BLAKE2b-512 in place
# of SHA-512 (the user, 2026-12-06), and is what the model costs as Bonsai. The model takes
# every message as the specification has it. BLAKE2 pads no length into a message, so the
# digest's two stages and the hash of the FORS roots take a compression fewer each than with
# SHA-512. Three variants are costed against it: the specification's SHA-256 and SHA-512;
# BLAKE3 as the narrow hash, whose compressions are counted as BLAKE2s's are, since no
# message here passes one chunk; and BLAKE2b as the narrow hash too, its digest three 64-bit
# words, with which a layer's digit hash fits one block.
BONSAI_VARIANTS = {
    "bonsai": "blake2s",
    "bonsai_sha2": "sha2",
    "bonsai_blake3": "blake3",
    "bonsai_blake2b": "blake2b",
}
BONSAI_BLAKE2S = bonsai_sha256(lambda n: blake2_blocks(n, BLAKE2S_BLOCK))
BONSAI_BLAKE2B = bonsai_sha512(lambda n: blake2_blocks(n, BLAKE2B_BLOCK))
assert sum(BONSAI_BLAKE2S.values()) == 442 and sum(BONSAI_BLAKE2B.values()) == 245
BONSAI_BLAKE2B_NARROW = {
    (3 if words == 5 else words): n
    for words, n in bonsai_sha256(lambda n: blake2_blocks(n, BLAKE2B_BLOCK)).items()
}
assert sum(BONSAI_BLAKE2B_NARROW.values()) == 439
# Bonsai Lite is an experimental profile of Bonsai with nodes of 18 bytes, which Hinoki's
# prototype verifies in a circuit. It is counted as its own first release has it, the tag
# below, and its messages are that release's specification's, which personalizes BLAKE2 where
# the revision above labels. F, a chain step or a FORS leaf, and H, a parent, are BLAKE2s-256
# after the padded seed's block. T, of the FORS roots and of a one-time key's chain ends, is
# BLAKE2b-512 after the padded seed's block. The digit hash is personalized BLAKE2s-256, and
# the digest's two stages are personalized BLAKE2b-512. A chain has one step, so a layer's
# remaining steps are its chains less the digit sum. The message is a transaction's digest
# under the prototype's context.
#
# An earlier form was released in Bonsai's own package, at the second tag below. It had 18
# FORS trees, a top layer of height 11, six bits of the digest that had to be zero, and
# signatures of 9,134 bytes. Its keys and signatures do not verify under this one.
BONSAI_LITE_RELEASE = "zpq-blake2-144-v0.1.0-alpha.1"
BONSAI_LITE_EARLIER_RELEASE = "zpq-blake2-160-v0.5.0-alpha.1"
BONSAI_LITE_NODE = 18
BONSAI_LITE_HEIGHTS = (9, 12)  # the hypertree's layers, bottom first
BONSAI_LITE_CHAINS, BONSAI_LITE_DIGIT_SUM = 144, 91
BONSAI_LITE_LAYER_STEPS = BONSAI_LITE_CHAINS - BONSAI_LITE_DIGIT_SUM
BONSAI_LITE_FORS_TREES, BONSAI_LITE_FORS_HEIGHT = 17, 10
# The digest's bits choose a leaf of each FORS tree and then the position in the hypertree.
# The bits after those have to be zero. All are within the one output of BLAKE2b-512.
BONSAI_LITE_ZERO_BITS = 5
assert (
    BONSAI_LITE_FORS_TREES * BONSAI_LITE_FORS_HEIGHT
    + sum(BONSAI_LITE_HEIGHTS)
    + BONSAI_LITE_ZERO_BITS
    <= 512
)
BONSAI_LITE_COUNTER_BYTES = 4
# A signature is the randomizer, each FORS tree's secret and path, each layer's chain values
# and path, and each layer's counter.
BONSAI_LITE_SIG_BYTES = (
    BONSAI_LITE_NODE
    * (
        1
        + BONSAI_LITE_FORS_TREES * (1 + BONSAI_LITE_FORS_HEIGHT)
        + len(BONSAI_LITE_HEIGHTS) * BONSAI_LITE_CHAINS
        + sum(BONSAI_LITE_HEIGHTS)
    )
    + len(BONSAI_LITE_HEIGHTS) * BONSAI_LITE_COUNTER_BYTES
)
assert BONSAI_LITE_SIG_BYTES == 8954
BONSAI_LITE_CONTEXT_BYTES, BONSAI_LITE_MESSAGE_BYTES = 23, 32
BONSAI_APPS = (*BONSAI_VARIANTS, "bonsai_lite")


def bonsai_lite_calls(wide_seed_block=True):
    """Bonsai Lite's compressions in one verification, of BLAKE2s and of BLAKE2b, each by the
    words output: a call's last compression at its truncated digest's words, and a compression
    within a message, or the digest's first stage, at all eight. Without
    `wide_seed_block`, the count leaves out the block of the padded seed that starts the
    wide hash, for a statement that has that compression in its own record."""
    node, address, layers = BONSAI_LITE_NODE, BONSAI_ADDRESS, len(BONSAI_LITE_HEIGHTS)
    narrow = lambda n: blake2_blocks(n, BLAKE2S_BLOCK)
    wide = lambda n: blake2_blocks(n, BLAKE2B_BLOCK)
    # After the seed's block, a chain step or a leaf is one block, and so is a parent. The
    # digit hash has no seed's block: it is the seed, an address, a node, and a counter.
    assert narrow(address + node) == narrow(address + 2 * node) == 1
    assert narrow(node + address + node + BONSAI_LITE_COUNTER_BYTES) == 1
    steps = BONSAI_LITE_FORS_TREES + layers * BONSAI_LITE_LAYER_STEPS
    parents = BONSAI_LITE_FORS_TREES * BONSAI_LITE_FORS_HEIGHT + sum(BONSAI_LITE_HEIGHTS)
    roots = wide(address + BONSAI_LITE_FORS_TREES * node)
    key = wide(address + BONSAI_LITE_CHAINS * node)
    # The first stage is over the randomizer, the public key, and the framed message: a zero
    # byte, the context's length, the context, and the message. The second is over the
    # randomizer, the seed, and the first stage's 64 bytes.
    first = wide(3 * node + 2 + BONSAI_LITE_CONTEXT_BYTES + BONSAI_LITE_MESSAGE_BYTES)
    second = wide(2 * node + 64)
    assert first == second == 1
    return (
        {
            ceil_div(8 * node, 32): steps + parents + layers,  # with each layer's digit hash
            BLAKE2OR3_OUTPUT_WORDS: 1,  # the padded seed's block
        },
        {
            ceil_div(8 * node, 64): 1 + layers,  # the FORS roots' hash, and a one-time key
            BLAKE2OR3_OUTPUT_WORDS: (1 if wide_seed_block else 0)
            + (roots - 1)
            + layers * (key - 1)
            + first,
            BONSAI_DIGEST_WORDS: second,
        },
    )


BONSAI_LITE_BLAKE2S, BONSAI_LITE_BLAKE2B = bonsai_lite_calls()
assert sum(BONSAI_LITE_BLAKE2S.values()) == 317 and sum(BONSAI_LITE_BLAKE2B.values()) == 48
BONSAI_LITE_BLAKE2B_SHARED = bonsai_lite_calls(wide_seed_block=False)[1]
assert sum(BONSAI_LITE_BLAKE2B_SHARED.values()) == 47


def bonsai_lite_call_table():
    """Bonsai Lite's hash calls in one verification, as its page's table has them: for each
    kind of call its hash, how many there are, and the compressions of one. They sum to the
    compressions that bonsai_lite_calls counts."""
    node, address, layers = BONSAI_LITE_NODE, BONSAI_ADDRESS, len(BONSAI_LITE_HEIGHTS)
    table = {
        "chain_step": ("blake2s", layers * BONSAI_LITE_LAYER_STEPS, 1),
        "fors_leaf": ("blake2s", BONSAI_LITE_FORS_TREES, 1),
        "digit_hash": ("blake2s", layers, 1),
        "parent": (
            "blake2s",
            BONSAI_LITE_FORS_TREES * BONSAI_LITE_FORS_HEIGHT + sum(BONSAI_LITE_HEIGHTS),
            1,
        ),
        "fors_roots": (
            "blake2b",
            1,
            blake2_blocks(address + BONSAI_LITE_FORS_TREES * node, BLAKE2B_BLOCK),
        ),
        "one_time_key": (
            "blake2b",
            layers,
            blake2_blocks(address + BONSAI_LITE_CHAINS * node, BLAKE2B_BLOCK),
        ),
        "digest_stage": ("blake2b", 2, 1),
        "narrow_seed_block": ("blake2s", 1, 1),
        "wide_seed_block": ("blake2b", 1, 1),
    }
    for hash_name, counted in (("blake2s", BONSAI_LITE_BLAKE2S), ("blake2b", BONSAI_LITE_BLAKE2B)):
        compressions = sum(n * each for h, n, each in table.values() if h == hash_name)
        assert compressions == sum(counted.values()), (hash_name, compressions)
    return table


BONSAI_LITE_CALLS = bonsai_lite_call_table()


def bonsai_narrow_calls(narrow):
    """A variant's compressions of its narrow hash, by the words output."""
    return BONSAI_BLAKE2B_NARROW if narrow == "blake2b" else BONSAI_BLAKE2S


def blake_units(kind, hash_, words):
    """A compression of "blake2b", "blake2s", or "blake3" that outputs `words` words, in a
    hash unit, as HASH_UNITS has them at their whole outputs. All eight words are a
    compression within a message, which for BLAKE3 is a chaining value."""
    if hash_ == "blake3":
        if kind != HashUnit.BITS:
            return BLAKE3_ANDS if kind == HashUnit.BOOLEAN else BLAKE3_GATES
        if words == BLAKE2OR3_OUTPUT_WORDS:
            return BLAKE3_CHAINED_BITS
        return blake2or3_bits(7, 32, 33, 34, words)
    if kind == HashUnit.BOOLEAN:
        return BLAKE2B_ANDS if hash_ == "blake2b" else BLAKE2S_ANDS
    if hash_ == "blake2s":
        return blake2or3_bits(BLAKE2S_ROUNDS, 32, 33, 34, words)
    if kind == HashUnit.GATES:
        return BLAKE2B_G_GATES + 64 * words
    return blake2or3_bits(12, 64, 66, 68, words)


def blake_piop(hash_, words):
    """The same compression's constraint counts in Kishu's PIOP."""
    if hash_ == "blake3":
        if words == BLAKE2OR3_OUTPUT_WORDS:
            return BLAKE3_CHAINED_PIOP
        return blake2or3_piop(7, 32, ("blake3", words))
    if hash_ == "blake2s":
        return blake2or3_piop(BLAKE2S_ROUNDS, 32, ("blake2", words))
    return blake2or3_piop(12, 64, ("blake2", words))


def bonsai_cost(field, narrow="blake2s"):
    """Bonsai's verifier and its signature in the unit of `field`'s arithmetization, with
    `narrow` as its narrow hash. The signature's bytes are tribits in Kishu, since BLAKE2's
    and BLAKE3's message words are addends. With SHA-2 they are bits: its message schedule
    XORs its message words."""
    kind = HASH_UNIT.get(logic_unit(field), HashUnit.GATES)
    if narrow != "sha2":
        bits = 8 * BONSAI_SIG_BYTES
        inputs = (
            0
            if field == Arithmetization.BOOLEAN
            else word_digits(bits)
            if field in KISHU_ARITHS
            else bits
        )
        return (
            sum(
                n * blake_units(kind, narrow, words)
                for words, n in bonsai_narrow_calls(narrow).items()
            )
            + sum(n * blake_units(kind, "blake2b", words) for words, n in BONSAI_BLAKE2B.items())
            + inputs
        )
    one = {
        HashUnit.BITS: lambda rounds, bits, halves, words: sha2_bits(rounds, bits, halves, words),
        HashUnit.BOOLEAN: lambda rounds, bits, halves, words: sha2_ands(rounds, bits, words),
        HashUnit.GATES: lambda rounds, bits, halves, words: sha2_gates(rounds, bits, words),
    }[kind]
    inputs = 0 if field == Arithmetization.BOOLEAN else 8 * BONSAI_SIG_BYTES
    return (
        sum(calls * one(64, 32, 1, words) for words, calls in BONSAI_SHA256.items())
        + sum(calls * one(80, 64, 2, words) for words, calls in BONSAI_SHA512.items())
        + inputs
    )


def bonsai_piop(narrow="blake2s"):
    """Bonsai's verifier in Kishu's PIOP."""
    if narrow != "sha2":
        return piop_sum(
            *((n, blake_piop(narrow, w)) for w, n in bonsai_narrow_calls(narrow).items()),
            *((n, blake_piop("blake2b", w)) for w, n in BONSAI_BLAKE2B.items()),
            (1, word_range_piop(8 * BONSAI_SIG_BYTES)),
        )
    return piop_sum(
        *((calls, sha2_piop(64, 32, 1, words)) for words, calls in BONSAI_SHA256.items()),
        *((calls, sha2_piop(80, 64, 2, words)) for words, calls in BONSAI_SHA512.items()),
    )


def bonsai_lite_cost(field, blake2b=BONSAI_LITE_BLAKE2B):
    """Bonsai Lite's verifier and its signature in the unit of `field`'s arithmetization, as
    bonsai_cost has Bonsai's with BLAKE2s, with `blake2b` as its compressions of BLAKE2b."""
    kind = HASH_UNIT.get(logic_unit(field), HashUnit.GATES)
    bits = 8 * BONSAI_LITE_SIG_BYTES
    inputs = (
        0
        if field == Arithmetization.BOOLEAN
        else word_digits(bits)
        if field in KISHU_ARITHS
        else bits
    )
    return (
        sum(n * blake_units(kind, "blake2s", words) for words, n in BONSAI_LITE_BLAKE2S.items())
        + sum(n * blake_units(kind, "blake2b", words) for words, n in blake2b.items())
        + inputs
    )


def bonsai_lite_piop(blake2b=BONSAI_LITE_BLAKE2B):
    """The same in Kishu's PIOP."""
    return piop_sum(
        *((n, blake_piop("blake2s", w)) for w, n in BONSAI_LITE_BLAKE2S.items()),
        *((n, blake_piop("blake2b", w)) for w, n in blake2b.items()),
        (1, word_range_piop(8 * BONSAI_LITE_SIG_BYTES)),
    )


# The IronwoodJoinSplit at other sizes, and with Bonsai Lite auth.
#
# The IronwoodJoinSplit with Bonsai Lite auth is one statement that either a spending key or a
# Bonsai Lite signature authorizes (the user, 2026-12-27). An auxiliary input, `derivation`,
# chooses which: SK or BONSAI_LITE, with QSK reserved and not planned to be implemented
# initially (the user, 2026-12-28). It is priced as one bit, which the comments below call the
# choice's bit. A spend of either kind is then the same statement, which improves privacy, and
# allowing the spending key costs little beside the signature's verifier. What follows is a
# design to price it by. Hinoki's prototype has a statement that allows either authorization,
# which it calls its payment statement, and this design is not that circuit.
#
# In this statement ak and nk are witnesses, each checked to be canonical. With the spending
# key they have to equal the keys that are derived from it: ak by H^ask and [ask] G, and nk by
# H^nk. With the signature, qk is a hash of the Bonsai Lite public key, and the external rivk
# is a hash of ak and nk under qk. The signature verifies under the public key.
#
# The signature is over SigHash and a half-open range of the transaction's Ironwood input
# indices, each end a uint16 (the user, 2026-12-28). SigHash commits to the nullifiers in their
# positions, so the range stands for those inputs. A proof has its starting index as a public
# input and the range as a witness, and it checks that the range covers all of its inputs. So
# a signature authorizes the inputs in its range and no others, and several proofs can share
# it.
#
# Each of the spending key's three hashes is one BLAKE2b compression. It shares that
# compression with a hash that only the signature needs, which is one compression too:
#   - H^ask shares with the hash of the public key to qk. Their messages start with the same
#     32 bytes of the witness: the spending key, or the start of the public key. The next four
#     bytes are selected: the hash's domain byte, or the rest of the public key.
#   - H^nk shares with the block of the padded seed, which starts Bonsai Lite's wide hash. The
#     seed is the public key's first 18 bytes, so the messages start with the same bytes
#     again. The spending key's other 14 bytes are gated.
#   - H^rivk_legacy shares with the hash of ak and nk under qk. Both are PRF^expand. The key
#     is selected, the spending key or qk, and ak and nk are gated. Either way the output is
#     reduced to the external rivk, so the reduction is shared as well. PRF^expand's first
#     byte is a constant of each derivation (the user, 2026-12-28), so that this hash pins the
#     derivation.
# A shared compression's initial state, its counter, and its last-block flag are constants of
# each use. A selection between two constants is linear in the choice's bit, so it costs
# nothing in any arithmetization.
#
# With the spending key, three of the verifier's compressions hash other messages, so the
# signature cannot verify. The verifier's checks are gated by the choice: its root against the
# public key's, the digest's bits that have to be zero, and each layer's digit sum.
#
# So the statement is priced as four parts:
#   - the IronwoodJoinSplit's record, with a range check of each of ak and nk;
#   - the selection;
#   - the signed range; and
#   - Bonsai Lite's verifier, without the block of its padded seed.
IJS_VARIANT_NOTES = (5, 7)  # beside the statement's own two
IJS_VARIANTS = {  # a variant: its notes, in as out, and whether it has Bonsai Lite auth
    **{f"ironwood_joinsplit_{n}x{n}": (n, False) for n in IJS_VARIANT_NOTES},
    "ijs_with_bonsai_lite": (IRONWOOD_JOINSPLIT_INPUTS, True),
    **{f"ijs_with_bonsai_lite_{n}x{n}": (n, True) for n in IJS_VARIANT_NOTES},
}
IJS_VARIANT_TITLES = {
    app: "An IronwoodJoinSplit"
    + (" with Bonsai Lite auth" if bonsai_lite_auth else "")
    + f": {notes} Ironwood notes in under one key, {notes} out"
    for app, (notes, bonsai_lite_auth) in IJS_VARIANTS.items()
}
BLAKE2B_ROUNDS = 12
SPENDING_KEY_BYTES = 32
# What the choice selects or gates in each shared compression's message: its bits, and the
# 64-bit message words that hold them.
IJS_AUTH_MESSAGE_SELECTS = {
    # the public key's bytes beyond the spending key's length
    "ask_or_qk": (8 * (2 * BONSAI_LITE_NODE - SPENDING_KEY_BYTES), 1),
    # the spending key's bytes beyond the seed's length
    "nk_or_seed": (8 * (SPENDING_KEY_BYTES - BONSAI_LITE_NODE), 2),
    # the key, in four words; then ak and nk, from the 34th byte, in nine
    "rivk": (8 * SPENDING_KEY_BYTES + 2 * BITS_PER_VALUE, 4 + 9),
}
# The bits of each value that the choice gates outside the messages. They are ak and nk
# against the derived keys, the verifier's root, the digest's bits that have to be zero, and
# each layer's digit sum.
IJS_AUTH_GATED_BITS = (
    BITS_PER_VALUE,
    BITS_PER_VALUE,
    8 * BONSAI_LITE_NODE,
    BONSAI_LITE_ZERO_BITS,
    *(BONSAI_LITE_CHAINS.bit_length() for _ in BONSAI_LITE_HEIGHTS),
)
# The witness that the statement adds is the choice's bit and the public key's last four
# bytes. These are the bits of those bytes.
IJS_AUTH_KEY_BITS = 8 * (2 * BONSAI_LITE_NODE - SPENDING_KEY_BYTES)
# The bits of a value that one field element holds, for a product that selects or gates the
# element whole. A Pasta value is one element over Pasta. Elsewhere an element holds what stays
# below its modulus.
SELECT_ELEMENT_BITS = {
    Arithmetization.PASTA: BITS_PER_VALUE,
    Arithmetization.FIELD128: 127,
    Arithmetization.FIELD64: 63,
    **{a: 63 for a in KISHU_ARITHS},
}


def select_products(field, bits):
    """The products that select or gate a value of `bits` bits by a bit: an AND gate for each
    bit where bit logic is AND gates, and elsewhere a product for each field element that the
    value takes."""
    if field in AND_LOGIC_ARITHS:
        return bits
    return ceil_div(bits, SELECT_ELEMENT_BITS[field])


def ijs_auth_selection_units(field):
    """What the choice between the authorizations takes in the unit of `field`'s
    arithmetization: the selection and its witness. Where bit logic is AND gates, a selected
    bit is a gate. In a prime field, a selected message word or a gated value is a gate for
    each element that it takes. In Kishu the selection's products are terms of constraints
    (ijs_auth_selection_piop), so only the witness has digits."""
    if field in KISHU_ARITHS:
        return 1 + word_digits(IJS_AUTH_KEY_BITS)
    products = sum(
        bits if field in AND_LOGIC_ARITHS else words * select_products(field, 64)
        for bits, words in IJS_AUTH_MESSAGE_SELECTS.values()
    ) + sum(select_products(field, bits) for bits in IJS_AUTH_GATED_BITS)
    return products + (0 if field == Arithmetization.BOOLEAN else 1 + IJS_AUTH_KEY_BITS)


# In Kishu a message word is an addend of one addition in each round, which is in two halves.
# A selected word enters each as the choice's bit times a difference of two words: a product
# term for each half of each use, and no digit. A gated value is a term for each element.
SELECT_TERM_PIOP = (1, 3, 0)  # the bit, and the two entries of the difference


def ijs_auth_selection_terms():
    """The selection's product terms in Kishu's PIOP."""
    kishu = KISHU_ARITHS[0]
    words = sum(words for _, words in IJS_AUTH_MESSAGE_SELECTS.values())
    return words * BLAKE2B_ROUNDS * select_products(kishu, 64) + sum(
        select_products(kishu, bits) for bits in IJS_AUTH_GATED_BITS
    )


def ijs_auth_selection_piop():
    """The selection's constraint counts in Kishu's PIOP, with its witness's range check."""
    return piop_sum(
        (ijs_auth_selection_terms(), SELECT_TERM_PIOP), (1, word_range_piop(IJS_AUTH_KEY_BITS))
    )


# The signed range. The check that it covers a proof's inputs is two comparisons. The range's
# start is at most the proof's starting index, and the index after the proof's last input is
# at most the range's end. Each is an addition of a difference that is a uint16. So the
# witness gains four uint16s: the range's two ends, and the two differences.
IJS_AUTH_INDEX_BITS = 16
IJS_AUTH_RANGE_WORDS = 4
IJS_AUTH_RANGE_ADDITIONS = 2
# The digest's first stage holds the range after SigHash. Its context is "Zcash ZIP XXXX
# Bonsai Lite auth", with the number of the ZIP that defines it. It is still one compression.
IJS_AUTH_CONTEXT_BYTES = len("Zcash ZIP XXXX Bonsai Lite auth")
IJS_AUTH_FIRST_STAGE_BYTES = (
    3 * BONSAI_LITE_NODE
    + 2
    + IJS_AUTH_CONTEXT_BYTES
    + BONSAI_LITE_MESSAGE_BYTES
    + 2 * IJS_AUTH_INDEX_BITS // 8
)
assert blake2_blocks(IJS_AUTH_FIRST_STAGE_BYTES, BLAKE2B_BLOCK) == 1


def ijs_auth_range_units(field):
    """What the signed range takes in the unit of `field`'s arithmetization: its witness, and
    where bit logic is AND gates, a gate for each bit of the two additions that compare. An
    addition is linear elsewhere."""
    if field in KISHU_ARITHS:
        return IJS_AUTH_RANGE_WORDS * word_digits(IJS_AUTH_INDEX_BITS)
    additions = IJS_AUTH_RANGE_ADDITIONS * IJS_AUTH_INDEX_BITS if field in AND_LOGIC_ARITHS else 0
    witness = IJS_AUTH_RANGE_WORDS * IJS_AUTH_INDEX_BITS
    return additions + (0 if field == Arithmetization.BOOLEAN else witness)


def ijs_auth_range_piop():
    """The signed range's constraint counts in Kishu's PIOP: its witness's range checks."""
    return piop_sum((IJS_AUTH_RANGE_WORDS, word_range_piop(IJS_AUTH_INDEX_BITS)))


def ironwood_joinsplit_sized(notes, bonsai_lite_auth=False):
    """The record of an IronwoodJoinSplit of `notes` inputs and as many outputs:
    IRONWOOD_JOINSPLIT_PARTS with each input's and each output's part taken `notes` times,
    and a range check of each note's value and of the net value. With `bonsai_lite_auth`, ak
    and nk are witnesses with a range check each. The selection, the signed range, and the
    verifier are not operations of the record: ijs_variant_cost adds them."""
    parts = dict(IRONWOOD_JOINSPLIT_PARTS)
    for name in ("input", "input_path", "output"):
        parts[name] = (notes, parts[name][1])
    parts["balance"] = (1, {Op.RANGE_VALUE: 2 * notes + 1})
    parts["checks"] = (
        1,
        {
            # ak; each input's dummy path and its g_d; each output's g_d and pk_d
            Op.FIELD_MULT: 1 + notes * (1 + POINT_CHECK_MULTS) + notes * 2 * POINT_CHECK_MULTS,
            # each input's canonical rho, and ak and nk where they are witnesses
            Op.RANGE_FIELD: notes + (2 if bonsai_lite_auth else 0),
        },
    )
    return ops_sum(*parts.values())


assert IRONWOOD_JOINSPLIT_INPUTS == IRONWOOD_JOINSPLIT_OUTPUTS
assert ironwood_joinsplit_sized(IRONWOOD_JOINSPLIT_INPUTS) == IRONWOOD_JOINSPLIT


def ijs_variant_cost(field, hp, notes, bonsai_lite_auth):
    """A variant of the IronwoodJoinSplit in the unit of `field`'s arithmetization. One Bonsai
    Lite signature authorizes every input in its range, so the selection, the range, and the
    verifier are added once."""
    units = ops_units(ironwood_joinsplit_sized(notes, bonsai_lite_auth), field, hp)
    if not bonsai_lite_auth:
        return units
    return (
        units
        + ijs_auth_selection_units(field)
        + ijs_auth_range_units(field)
        + bonsai_lite_cost(field, BONSAI_LITE_BLAKE2B_SHARED)
    )


def ijs_variant_piop(route, hp, notes, bonsai_lite_auth):
    """The same variant's constraint counts in Kishu."""
    piop = ops_kishu(ironwood_joinsplit_sized(notes, bonsai_lite_auth), route, hp)[1]
    if not bonsai_lite_auth:
        return piop
    return piop_sum(
        (1, piop),
        (1, ijs_auth_selection_piop()),
        (1, ijs_auth_range_piop()),
        (1, bonsai_lite_piop(BONSAI_LITE_BLAKE2B_SHARED)),
    )


def signature_cost(field, auth):
    """A signature authorization's verifier in the unit of `field`'s arithmetization."""
    if auth == "bonsai":
        return bonsai_cost(field)
    return hash_app_cost(field, *SIGNATURE_AUTHS[auth])


def signature_piop(auth):
    """The same in Kishu's PIOP."""
    return bonsai_piop() if auth == "bonsai" else hash_app_piop(*SIGNATURE_AUTHS[auth])


# The signature authorizations, as (hash, calls to verify, signature bytes); Bonsai has two
# hashes and is costed by bonsai_cost.
SIGNATURE_AUTHS = (
    {
        f"leansphincs_{h.value}": (h, calls, LEANSPHINCS_SIG_BYTES)
        for h, calls in LEANSPHINCS_VERIFY.items()
    }
    | {"bonsai": None}
    | {"blincs": (ApplicationHash.BLAKE3, BLINCS_VERIFY_MAX, BLINCS_SIG_BYTES)}
    | {"slhdsa192s": (ApplicationHash.KECCAK, SLHDSA_192S_VERIFY, SLHDSA_192S_SIG_BYTES)}
)
# The spend authorizations: the preimage check, a leanSPHINCS signature with each hash, and
# the illustrative SLH-DSA one.
ZOODLES_AUTHS = ("preimage", *SIGNATURE_AUTHS)
# The signatures whose verifiers are thousands of hash calls, so that their transactions are
# tens of millions of digits or more.
LARGE_SIGNATURE_AUTHS = ("blincs", "slhdsa192s")


# The spending keys that the page's transaction of ZOODLES_INPUTS inputs spends from: one, a
# wallet's notes sharing a key. A spend is authorized once for each distinct key, not once an
# input (the user, 2026-11-27). The authorization is a node of its own, which proves knowledge
# of a signature under a key over the transaction's digest, or of the preimage of a quantum key,
# and which every spend from that key uses. So the proof is a directed acyclic graph, as
# proof-carrying data is defined ([CT10], Definition 3), and not a tree. A zero-knowledge proof can share an
# authorization without showing that two inputs have one key. Tachyon signs each action
# outside the proof under a key randomized for that action, and has nothing to share. The
# control logic that lets a step reuse a child node is not costed. Nor is the check that
# several signers need: an authorization node's header says which inputs it authorizes, and
# the root node checks that every input is covered by some authorization node.
ZOODLES_SIGNING_KEYS = 1
ZOODLES_NODES = {  # compressions, roots, openings, and the widths of the range checks and sums
    "SpendAuth": (0, 0, 0, ()),
    "SpendBind": (2, 0, 0, (ZOODLES_EPOCH_BITS, ZOODLES_AMOUNT_BITS)),
    "SpendAction": (1, 2, 1, ()),
    "OutputBind": (2 * ZOODLES_NOTE_COMPRESSIONS, 0, 0, (ZOODLES_AMOUNT_BITS,)),
    "OutputAction": (0, 2, 1, ()),
    "ActionMerge": (0, 1, 3, (ZOODLES_SUM_BITS,)),
    "FeeFuse": (ZOODLES_NOTE_COMPRESSIONS, 1, 2, 3 * (ZOODLES_AMOUNT_BITS,) + (ZOODLES_SUM_BITS,)),
}
# Multiplications in the checking field for one in its 256-bit extension, where the field is not
# itself 256 bits wide; three elsewhere.
ZOODLES_ROOT_MULTS = {
    Arithmetization.PASTA: 1,
    Arithmetization.FIELD128: 3,
    Arithmetization.FIELD64: 9,
}
# The same for a tachygram of 384 bits, under a policy whose hash matches the 170-bit floor: a
# quadratic extension of Pasta's field, a cubic one of a 128-bit field, a sextic one of a
# 64-bit field as a quadratic over a cubic, each by Karatsuba; three elsewhere, where the
# checking field is 192 bits.
ZOODLES_ROOT_MULTS_384 = {
    Arithmetization.PASTA: 3,
    Arithmetization.FIELD128: 6,
    Arithmetization.FIELD64: 18,
}
# What each node hashes with the study's hash (MESSAGES): a spend's bind step its two epoch
# nullifiers, its action step the payment key, an output's bind step the commitment and the
# padding, each a note's hash, and the fee step the change note.
ZOODLES_NODE_MESSAGES = {
    "SpendAuth": (),
    "SpendBind": ("nullifier", "nullifier"),
    "SpendAction": ("payment_key",),
    "OutputBind": ("note", "note"),
    "OutputAction": (),
    "ActionMerge": (),
    "FeeFuse": ("note",),
}
assert all(
    study_calls(HashPolicy.BLAKE3, *ZOODLES_NODE_MESSAGES[node]) == ZOODLES_NODES[node][0]
    for node in ZOODLES_NODES
)


def zoodles_sighash_calls(hp, merkle=False):
    """Calls of the study's hash over the transaction digest's message: a tachygram for each
    nullifier and commitment, a digest wide, the fee and the epoch."""
    tachygrams = (1 if merkle else 2) * ZOODLES_INPUTS + ZOODLES_OUTPUTS + 1
    bytes_ = tachygrams * digest_bytes(hp) + ZOODLES_SUM_BITS // 8 + ceil_div(ZOODLES_EPOCH_BITS, 8)
    return hash_calls(STUDY_HASH[hp], bytes_)


assert zoodles_sighash_calls(HashPolicy.BLAKE3) == ZOODLES_SIGHASH_COMPRESSIONS
assert zoodles_sighash_calls(HashPolicy.BLAKE3, True) == ZOODLES_MERKLE_SIGHASH_COMPRESSIONS


def zoodles_nodes(spends, outputs):
    """Tachyon's tree without the two rerandomization fuses, and an authorization node for each
    spending key; the fee circuit is the root and is packed into a step with the rest, as the
    others are."""
    return tachyon_nodes(spends, outputs)[:-2] + ["SpendAuth"] * ZOODLES_SIGNING_KEYS


BITZ_CLAIM_MULT_BITS = 128  # a product in BitZ's 128-bit field as committed bits


def claim_mult_cost(field, hp=HashPolicy.BLAKE3):
    """One multiplication in the checking field in the unit of `field`'s arithmetization: a
    native gate in a prime field, a carry-less Karatsuba product in a Boolean circuit, the
    product's F_q values as tribits in Kishu, and its bits in BitZ."""
    if field == Arithmetization.BOOLEAN:
        return CLMUL_ANDS[128]
    if field in KISHU_ARITHS:
        return e_mult_digits(hp) if hp in LEVEL3_MATCHING else E_MULT_DIGITS
    if bits_unit(field) == CostUnit.BITS:
        return BITZ_CLAIM_MULT_BITS
    return 1


def zoodles_root_cost(field, hp=HashPolicy.BLAKE3):
    mults = ZOODLES_ROOT_MULTS_384 if hp in LEVEL3_MATCHING else ZOODLES_ROOT_MULTS
    return mults.get(field, 3) * claim_mult_cost(field, hp)


# The Akita variant whose claim's bytes a prime-field arithmetization's opening absorbs.
CLAIM_VARIANT = {
    Arithmetization.PASTA: LatticeVariant.PASTA,
    Arithmetization.FIELD64: LatticeVariant.FP64,
    Arithmetization.FIELD128: LatticeVariant.FP128,
}


def zoodles_opening_cost(field, hp):
    """One more evaluation claim: its bytes absorbed by the merge above, under the policy where
    the field has a Poseidon and by BLAKE3 otherwise, and CLAIM_GATES multiplications folding
    it."""
    fold = CLAIM_GATES * claim_mult_cost(field, hp)
    if hp in LEVEL3_MATCHING:
        # The claim is the floor's, and the merge above absorbs it by the floor's hash.
        if field in KISHU_ARITHS:
            return absorb_digits(claim_bytes(LatticeVariant.KISHU, hp), hp) + fold
        bytes_ = claim_bytes(CLAIM_VARIANT[field], hp)
        return hash_app_cost(field, STUDY_HASH[hp], 1) * bytes_ / HASH_BLOCK[STUDY_HASH[hp]] + fold
    if field == Arithmetization.BITZ:
        return transcript_compressions(BITZ_CLAIM_BYTES, False) * boolean_ands() + fold
    if field in KISHU_ARITHS:
        bytes_ = CLAIM_BYTES[LatticeVariant.KISHU]
        return absorb_digits(bytes_, hp) + fold
    if field == Arithmetization.BOOLEAN:
        return (
            transcript_compressions(CLAIM_BYTES[LatticeVariant.FP128], False) * boolean_ands()
            + fold
        )
    if hp == HashPolicy.POSEIDON:
        return RECOVERY_PATH_POSEIDON[field] / 33 + fold
    return transcript_compressions(CLAIM_BYTES[CLAIM_VARIANT[field]], False) * BLAKE3_GATES + fold


def zoodles_join_piop(roots, openings, hp):
    """A node's roots and openings in Kishu's PIOP: the multiplications in the checking field,
    and each opening's claim absorbed. Under a policy whose hash matches the 170-bit floor the
    field, the claim, and the hash are that floor's."""
    if hp in LEVEL3_MATCHING:
        return (
            (3 * roots + CLAIM_GATES * openings, e_mult_piop(hp)),
            (openings, absorb_piop(claim_bytes(LatticeVariant.KISHU, hp), hp)),
        )
    return (
        (3 * roots + CLAIM_GATES * openings, E_MULT_PIOP),
        (openings, absorb_piop(CLAIM_BYTES[LatticeVariant.KISHU], HashPolicy.BLAKE3)),
    )


def quantum_key_hash(hp):
    """The hash of qk = H^qk(qsk), which Zoodles' authorization by preimage computes. It is
    BLAKE3 by definition, as ZIP 2005 has it, so a policy with BLAKE2s as its conventional hash
    does not change it (the user, 2026-12-31). Under a hash that matches the 170-bit floor it is
    priced as the study's own hashes are."""
    hash_ = STUDY_HASH[hp]
    return ApplicationHash.BLAKE3 if hash_ == ApplicationHash.BLAKE2S else hash_


def quantum_key_calls(hp):
    return hash_calls(quantum_key_hash(hp), message_bytes("quantum_key", hp))


def quantum_key_cost(field, hp):
    """That hash in the unit of `field`'s arithmetization."""
    return messages_cost(field, quantum_key_hash(hp), quantum_key_calls(hp), 1)


def quantum_key_piop(hp):
    """The same in Kishu's PIOP."""
    return messages_piop(quantum_key_hash(hp), quantum_key_calls(hp), 1)


def zoodles_node_cost(field, hp, node, auth):
    """One Zoodles node in the unit of `field`'s arithmetization: its BLAKE3 compressions, its
    roots and openings, its bits, and the authorization in its own node: the preimage's one
    compression, or the signature's verifier, with the transaction digest in the fee step."""
    _, roots, openings, widths = ZOODLES_NODES[node]
    calls = study_calls(hp, *ZOODLES_NODE_MESSAGES[node])
    messages = len(ZOODLES_NODE_MESSAGES[node])
    verifier = 0
    if auth == "preimage" and node == "SpendAuth":
        # qk = H^qk(qsk); the spend opens its payment key to (nk, qk)
        verifier = quantum_key_cost(field, hp)
    if auth in SIGNATURE_AUTHS:
        if node == "SpendAuth":
            verifier = signature_cost(field, auth)
        if node == "FeeFuse":
            calls += zoodles_sighash_calls(hp)
            messages += 1
    return (
        messages_cost(field, STUDY_HASH[hp], calls, messages)
        + roots * zoodles_root_cost(field, hp)
        + openings * zoodles_opening_cost(field, hp)
        + sum(range_digits(field, bits) for bits in widths)
        + verifier
    )


def zoodles_node_piop(node, auth, hp=HashPolicy.BLAKE3):
    _, roots, openings, widths = ZOODLES_NODES[node]
    calls = study_calls(hp, *ZOODLES_NODE_MESSAGES[node])
    messages = len(ZOODLES_NODE_MESSAGES[node])
    parts = []
    if auth == "preimage" and node == "SpendAuth":
        parts.append((1, quantum_key_piop(hp)))
    if auth in SIGNATURE_AUTHS:
        if node == "SpendAuth":
            parts.append((1, signature_piop(auth)))
        if node == "FeeFuse":
            calls += zoodles_sighash_calls(hp)
            messages += 1
    return piop_sum(
        *parts,
        (1, messages_piop(STUDY_HASH[hp], calls, messages)),
        *zoodles_join_piop(roots, openings, hp),
        *((1, range_check_piop(bits)) for bits in widths),
    )


def zoodles_merkle_cost(field, hp, auth):
    """The Merkle-path variant's transaction: each spend opens its note, derives one nullifier
    and the payment key and proves its path under the policy, and under the signature
    authorization verifies its leanSPHINCS signature over the transaction digest; each output
    hashes its note; the fee step hashes the change note; the amounts are range-checked and
    summed."""
    amount = range_digits(field, ZOODLES_AMOUNT_BITS)
    total = range_digits(field, ZOODLES_SUM_BITS)
    spend = (
        path_cost(field, hp) + study_cost(field, hp, "note", "nullifier", "payment_key") + amount
    )
    # The authorization, once for each spending key.
    sighash = 0
    authorization = quantum_key_cost(field, hp) if auth == "preimage" else 0
    if auth in SIGNATURE_AUTHS:
        authorization = signature_cost(field, auth)
        sighash = messages_cost(field, STUDY_HASH[hp], zoodles_sighash_calls(hp, True), 1)
    output = study_cost(field, hp, "note") + amount
    fee = study_cost(field, hp, "note") + 3 * amount + total
    sums = (ZOODLES_INPUTS + ZOODLES_OUTPUTS - 1) * total
    return (
        ZOODLES_INPUTS * spend
        + ZOODLES_SIGNING_KEYS * authorization
        + ZOODLES_OUTPUTS * output
        + fee
        + sighash
        + sums
    )


def zoodles_merkle_piop(auth, hp=HashPolicy.BLAKE3):
    calls = ZOODLES_INPUTS * study_calls(hp, "note", "nullifier", "payment_key") + (
        ZOODLES_OUTPUTS + 1
    ) * study_calls(hp, "note")
    messages = ZOODLES_INPUTS * 3 + ZOODLES_OUTPUTS + 1
    parts = [
        (ZOODLES_INPUTS, path_piop(hp)),
        (1, messages_piop(STUDY_HASH[hp], calls, messages)),
        (ZOODLES_INPUTS + ZOODLES_OUTPUTS + 3, range_check_piop(ZOODLES_AMOUNT_BITS)),
        (ZOODLES_INPUTS + ZOODLES_OUTPUTS, range_check_piop(ZOODLES_SUM_BITS)),
    ]
    if auth == "preimage":
        parts.append((ZOODLES_SIGNING_KEYS, quantum_key_piop(hp)))
    if auth in SIGNATURE_AUTHS:
        parts.append((ZOODLES_SIGNING_KEYS, signature_piop(auth)))
        sighash = zoodles_sighash_calls(hp, True)
        parts.append((1, messages_piop(STUDY_HASH[hp], sighash, 1)))
    return piop_sum(*parts)


# ---- Zoodles' lineage: one note advanced one epoch ------------------------------------------
# The wallet's witness update, the shape of Tachyon's UnspentLift (stamp/proof/pool.rs): one
# step per epoch of ZOODLES_EPOCH_BLOCKS blocks, proving that the note's nullifier for the epoch
# is not among the epoch's published tachygrams. Tachyon attests that with a bucket, one
# residue profile's share of the epoch's tachygrams down to at most 2^ZOODLES_BUCKET_LOG members
# (its online polynomial slot), folded as a set polynomial that the step opens at the
# nullifier. Over Pedersen a commitment folds in one scalar multiplication; over digits the
# bucket's tachygrams would enter the wallet's accumulator element by element
# (ZOODLES_BUCKET_DIGITS, kept as the comparison), so Zoodles uses a sorted Merkle tree instead.
# The builder sorts the epoch's tachygrams once for everyone and hashes consecutive pairs into
# the leaves, so an exclusion proof is one leaf, the nullifier's two neighbours, with its path.
# The step derives the epoch's nullifier (one BLAKE3 compression), hashes the leaf and proves
# the path (ZOODLES_EPOCH_LOG + 1 hashes, under the page's policy as the Merkle variant's path
# is), compares the nullifier with both neighbours (two 256-bit comparisons as bits) and
# range-checks the epoch. The tree's size is the user's choice (2026-11-22): 2^ZOODLES_EPOCH_LOG
# tachygrams an epoch, 256 a block at Tachyon's epoch, between the bucket's 2^13 and a busy
# chain's 2^24; a doubling adds one hash to the step, and a shorter epoch adds steps a day. The
# bind, lift and fuse steps that close a segment run once per spend, not per epoch, and are
# left out.
ZOODLES_BUCKET_LOG = 13
ZOODLES_BUCKET_DIGITS = 2**ZOODLES_BUCKET_LOG * ZOODLES_TACHYGRAM_BITS
# Tachyon's EPOCH_SIZE, at the chain's 25-second target spacing since NU7.
ZOODLES_EPOCH_BLOCKS = 4096
ZOODLES_BLOCK_SECONDS = 25
ZOODLES_EPOCH_LOG = 20


def tree_path_cost(field, hp, levels):
    """A Merkle path of `levels` levels and its leaf in the unit of `field`'s arithmetization,
    hashed under policy `hp` where the field has a Poseidon and by BLAKE3 otherwise: the
    32-level path's cost per hash, each level being one hash of two children."""
    return path_cost(field, hp) * (levels + 1) / 33


# A bucketed table for an epoch's tachygram set, the non-membership accumulator of
# zcash/zcash#4062, priced beside the sorted tree on the epoch-set page: m tachygrams of
# ZOODLES_TACHYGRAM_BITS go to 2^B buckets by prefix, a bucket holding up to K suffixes, and an
# honest note is lost when its bucket overflows, so K is the least that bounds the overflow
# probability below 2^-lambda, by a union bound over the buckets of the Poisson tail of a
# bucket's load (its mean m / 2^B). The exclusion proof is the B path hashes and the bucket's
# contents at BLAKE3's block.
BUCKET_TABLE_ROWS = ((20, 16), (20, 18), (20, 20), (34, 32), (34, 34))  # (log2 m, B)
BUCKET_TABLE_LAMBDAS = (64, 128)


def log2_poisson_tail(mu, k):
    """log2 of P[Poisson(mu) >= k], the terms summed in log space."""
    first = (-mu + k * math.log(mu) - math.lgamma(k + 1)) / math.log(2)
    total, term, j = 0.0, 1.0, k
    while term > 1e-30:
        total += term
        j += 1
        term *= mu / j
    return first + math.log2(total)


def bucket_capacity(log_m, B, lam):
    """The least bucket capacity K with 2^B * P[load >= K + 1] <= 2^-lam."""
    mu = 2**log_m / 2**B
    K = max(1, int(mu))
    while B + log2_poisson_tail(mu, K + 1) > -lam:
        K += 1
    return K


def bucket_proof_hashes(B, K, tag_bits=None):
    """The exclusion proof's hashes: the path and the bucket's K entries, full suffixes or
    `tag_bits`-bit tags, hashed by BLAKE3."""
    bits = K * (tag_bits if tag_bits else ZOODLES_TACHYGRAM_BITS - B)
    return B + blake3_compressions(ceil_div(bits, 8))


def bucket_tag_bits(log_m, B, lam):
    """Tags of T bits add a within-bucket collision term of about m * mu / 2^(T + 1)."""
    return log_m + (log_m - B) - 1 + lam


def zoodles_epoch_cost(field, hp):
    """The lineage step in the unit of `field`'s arithmetization."""
    return (
        study_cost(field, hp, "nullifier")
        + tree_path_cost(field, hp, ZOODLES_EPOCH_LOG)
        + 2 * range_digits(field, 8 * digest_bytes(hp))
        + range_digits(field, ZOODLES_EPOCH_BITS)
    )


def zoodles_epoch_piop(hp=HashPolicy.BLAKE3):
    return piop_sum(
        study_piop(hp, "nullifier"),
        study_piop(hp, "node", times=ZOODLES_EPOCH_LOG + 1),
        (2, range_check_piop(8 * digest_bytes(hp))),
        (1, range_check_piop(ZOODLES_EPOCH_BITS)),
    )


# ---- Migration: recovery spends from an older pool with a Zoodles output ---------------------
# What a post-quantum proof system proves for the older pools is a migration: recovery spends
# of Tachyon or Ironwood notes and one Zoodles output, in Zoodles' proof tree with a recovery
# node in place of each spend's two steps. The transactions offered spend MIGRATION_INPUTS
# notes of one pool.
#   - An Ironwood input is the Ironwood recovery circuit (recovery_cost), ZIP 2005's Recovery
#     Statement.
#   - A Tachyon input is the recovery spend of the Recovery from Tachyon page, with the payment
#     key changed as that page suggests. It proves:
#       - H^qk(qsk) = qk, one BLAKE3 compression, and qk's reduction modulo p, a 256-bit range
#         check;
#       - four Poseidon permutations over Pallas (TACHYON_RECOVERY_PERMUTATIONS), by Tachyon's
#         key and nullifier definitions: the payment key, the note's master key, the note
#         commitment, and the nullifier group's sponge;
#       - the commitment's path in a hash-based tree over Tachyon's published commitments,
#         MIGRATION_TREE_LEVELS levels and a leaf under the page's policy;
#       - the nullifier's exclusion from a sorted tree over Tachyon's published nullifiers, of
#         the same depth and policy, with its two 256-bit comparisons as the lineage step has
#         them; and
#       - the amount's and the epoch's range checks.
#     One nullifier is derived and excluded here. A note's nullifiers for the other epochs it
#     has lived through are a lineage in the background, as Zoodles' own is, and are not
#     counted.
# Poseidon over Pallas is native over Pasta, POSEIDON_RAGU_GATES a permutation. In any other
# unit a permutation's POSEIDON_PALLAS_SBOXES S-boxes of degree five are three Pallas
# multiplications each, and one more reduces each S-box's input, a linear combination of
# earlier reduced values with constants of the field's size, whose relation is linear in the
# witness but needs its own quotient and result.
# Each recovery node joins the action tree as a spend's action step does, with that step's
# roots and openings. The output, the merges, and the fee step are Zoodles' own.
MIGRATION_INPUTS = (1, 4)
MIGRATION_POOLS = ("tachyon", "ironwood")
MIGRATION_TREE_LEVELS = 32
POSEIDON_PALLAS_SBOXES = POSEIDON_RAGU_GATES // 2
POSEIDON_PALLAS_MULTS = 4 * POSEIDON_PALLAS_SBOXES
TACHYON_RECOVERY_PERMUTATIONS = 4
TACHYON_RECOVERY_RANGES = 3 * (256,) + (ZOODLES_AMOUNT_BITS, ZOODLES_EPOCH_BITS)
MIGRATION_RECOVERY_NODES = {"tachyon": "TachyonRecovery", "ironwood": "IronwoodRecovery"}


def migration_nodes(pool, inputs):
    """Zoodles' tree for `inputs` recovery spends from `pool` and one output: a recovery node
    for each input, the output's two steps, a merge per action after the first, and the fee
    step."""
    recoveries = [MIGRATION_RECOVERY_NODES[pool]] * inputs
    if pool == "ironwood":
        # The inputs are taken to be under one incoming viewing key, whose authorization the
        # first input's node proves; the others prove a note's part (recovery_key_part).
        recoveries[1:] = ["IronwoodRecoveryNote"] * (inputs - 1)
    return recoveries + ["OutputBind", "OutputAction"] + ["ActionMerge"] * inputs + ["FeeFuse"]


def pallas_mult_cost(field):
    """One Pallas base-field multiplication in the unit of `field`'s arithmetization."""
    if field == Arithmetization.PASTA:
        return 1
    if field == Arithmetization.BOOLEAN:
        return (1 + BOOL_REDUCTION) * mult_ands(255)
    return RECOVERY_MULT[field]


def poseidon_pallas_cost(field):
    """One Poseidon permutation over Pallas, which a recovery spend must open as Tachyon
    computed it, whatever the page's hash policy."""
    if field == Arithmetization.PASTA:
        return POSEIDON_RAGU_GATES
    return POSEIDON_PALLAS_MULTS * pallas_mult_cost(field)


def tachyon_recovery_cost(field, hp):
    """One Tachyon recovery spend in the unit of `field`'s arithmetization."""
    return (
        study_cost(field, hp, "node")
        + TACHYON_RECOVERY_PERMUTATIONS * poseidon_pallas_cost(field)
        + 2 * tree_path_cost(field, hp, MIGRATION_TREE_LEVELS)
        + sum(range_digits(field, bits) for bits in TACHYON_RECOVERY_RANGES)
    )


def migration_node_cost(field, hp, node):
    _, roots, openings, _ = ZOODLES_NODES["SpendAction"]
    join = roots * zoodles_root_cost(field, hp) + openings * zoodles_opening_cost(field, hp)
    if node == "TachyonRecovery":
        return tachyon_recovery_cost(field, hp) + join
    if node == "IronwoodRecovery":
        return recovery_cost(field, hp) + join
    if node == "IronwoodRecoveryNote":
        return ops_units(RECOVERY_NOTE, field, hp) + join
    return zoodles_node_cost(field, hp, node, "preimage")


def migration_node_piop(route, node, hp=HashPolicy.BLAKE3):
    if node not in (*MIGRATION_RECOVERY_NODES.values(), "IronwoodRecoveryNote"):
        return zoodles_node_piop(node, "preimage", hp)
    _, roots, openings, _ = ZOODLES_NODES["SpendAction"]
    join = zoodles_join_piop(roots, openings, hp)
    if node == "IronwoodRecovery":
        return piop_sum((1, recovery_piop(route, hp)), *join)
    if node == "IronwoodRecoveryNote":
        return piop_sum((1, recovery_note_piop(route, hp)), *join)
    return piop_sum(
        study_piop(hp, "node", times=1 + 2 * (MIGRATION_TREE_LEVELS + 1)),
        (TACHYON_RECOVERY_PERMUTATIONS * POSEIDON_PALLAS_MULTS, MULT_ROUTES[route][1]),
        *((1, range_check_piop(bits)) for bits in TACHYON_RECOVERY_RANGES),
        *join,
    )


MIGRATIONS = {f"{pool}_zoodles{n}": (pool, n) for pool in MIGRATION_POOLS for n in MIGRATION_INPUTS}


ARITHS = (
    Arithmetization.PASTA,
    Arithmetization.FIELD64,
    Arithmetization.FIELD128,
    Arithmetization.BOOLEAN,
    Arithmetization.BITZ,
    *KISHU_ARITHS,
)
# The arithmetizations of the families that have configurations at the 170-bit floor, whose
# applications are costed under that floor's matching policies too.
LEVEL3_ARITHS = (
    Arithmetization.PASTA,
    Arithmetization.FIELD64,
    Arithmetization.FIELD128,
    *KISHU_ARITHS,
)


def statement_policies(a):
    return STATEMENT_POLICIES if a in LEVEL3_ARITHS else HASH_POLICIES


APPLICATIONS = {  # the page's transaction applications, in each arithmetization's unit under each policy
    "recovery": {
        a: {hp: round(recovery_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS
    },
    "path": {a: {hp: round(path_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS},
    # The hardware wallet's part of the Recovery Statement: the device's statement, and a
    # leanSPHINCS verifier with each of the three hashes; their hash is the scheme's under
    # either policy.
    "qk": {
        a: {hp: round(hash_app_cost(a, ApplicationHash.BLAKE3, 1)) for hp in statement_policies(a)}
        for a in ARITHS
    },
    **{
        f"leansphincs_{h.value}": {
            a: {
                hp: round(hash_app_cost(a, h, n, LEANSPHINCS_SIG_BYTES))
                for hp in statement_policies(a)
            }
            for a in ARITHS
        }
        for h, n in LEANSPHINCS_VERIFY.items()
    },
    # A Zoodles transaction is its proof tree's nodes, each in the unit, in order, by spend
    # authorization; the Merkle-path variant is one circuit.
    **{
        f"zoodles_{auth}": {
            a: {
                hp: [
                    round(zoodles_node_cost(a, hp, node, auth))
                    for node in zoodles_nodes(ZOODLES_INPUTS, ZOODLES_OUTPUTS)
                ]
                for hp in statement_policies(a)
            }
            for a in ARITHS
        }
        for auth in ZOODLES_AUTHS
    },
    **{
        f"zoodles_merkle_{auth}": {
            a: {hp: round(zoodles_merkle_cost(a, hp, auth)) for hp in statement_policies(a)}
            for a in ARITHS
        }
        for auth in ZOODLES_AUTHS
    },
    # One Zoodles note's lineage advanced one epoch.
    "zoodles_epoch": {
        a: {hp: round(zoodles_epoch_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS
    },
    # A Tachyon transaction is its proof tree's nodes, each in the unit, in order.
    **{
        f"tachyon{n}": {
            a: {
                hp: [round(tachyon_node_cost(a, hp, node)) for node in tachyon_nodes(s, o)]
                for hp in statement_policies(a)
            }
            for a in ARITHS
        }
        for n, (s, o) in TACHYON_TRANSACTIONS.items()
    },
    # A migration is Zoodles' tree with a recovery node for each input.
    **{
        app: {
            a: {
                hp: [round(migration_node_cost(a, hp, node)) for node in migration_nodes(pool, n)]
                for hp in statement_policies(a)
            }
            for a in ARITHS
        }
        for app, (pool, n) in MIGRATIONS.items()
    },
}


# The work of Kishu's constraint PIOP per application, by multiplication route, which the
# transaction measure adds to its configurations (DATA.piop); the other families' PIOPs are inside
# their measured or modelled provers.
class StatementWork(dict):
    """A Kishu application's constraint work by arithmetization and policy, with the work of
    a verifier that evaluates those constraints itself (`verifier`) in the same shape."""


def by_statement(work):
    """A Kishu application's constraint work for each route and each policy that applications
    are costed under: `work(route, hp)` is its constraint counts."""
    table = StatementWork(
        {
            a: {hp: round(piop_word_mults(work(kishu_route(a), hp))) for hp in STATEMENT_POLICIES}
            for a in KISHU_ARITHS
        }
    )
    # The same counts in the forms that a design with no range check needs (Tanuki): the
    # constraints' work less the range checks' products, and the tribits among the digits.
    counts = {a: {hp: work(kishu_route(a), hp) for hp in STATEMENT_POLICIES} for a in KISHU_ARITHS}
    table.constraints = {
        a: {hp: piop_word_mults(c) - piop_range_word_mults(c) for hp, c in by.items()}
        for a, by in counts.items()
    }
    table.tribits = {
        a: {hp: (c[3] if len(c) > 3 else 0) / (RANGE_PRODUCTS[3] - 1) for hp, c in by.items()}
        for a, by in counts.items()
    }
    # What a verifier of one proof adds to its decider for the application (VERIFIER_WORK).
    table.verifier = {
        a: {
            hp: round(piop_verifier_word_mults(work(kishu_route(a), hp)))
            for hp in STATEMENT_POLICIES
        }
        for a in KISHU_ARITHS
    }
    return table


PIOP_WORK = {
    "recovery": by_statement(recovery_piop),
    "path": by_statement(lambda route, hp: path_piop(hp)),
    "qk": by_statement(lambda route, hp: hash_app_piop(ApplicationHash.BLAKE3, 1)),
    **{
        f"leansphincs_{h.value}": by_statement(
            lambda route, hp, h=h, n=n: hash_app_piop(h, n, LEANSPHINCS_SIG_BYTES)
        )
        for h, n in LEANSPHINCS_VERIFY.items()
    },
    **{
        f"zoodles_{auth}": by_statement(
            lambda route, hp, auth=auth: piop_sum(
                *(
                    (1, zoodles_node_piop(node, auth, hp))
                    for node in zoodles_nodes(ZOODLES_INPUTS, ZOODLES_OUTPUTS)
                )
            )
        )
        for auth in ZOODLES_AUTHS
    },
    **{
        f"zoodles_merkle_{auth}": by_statement(
            lambda route, hp, auth=auth: zoodles_merkle_piop(auth, hp)
        )
        for auth in ZOODLES_AUTHS
    },
    "zoodles_epoch": by_statement(lambda route, hp: zoodles_epoch_piop(hp)),
    **{
        f"tachyon{n}": by_statement(
            lambda route, hp, s=s, o=o: piop_sum(
                *((1, tachyon_node_piop(route, node, hp)) for node in tachyon_nodes(s, o))
            )
        )
        for n, (s, o) in TACHYON_TRANSACTIONS.items()
    },
    **{
        app: by_statement(
            lambda route, hp, pool=pool, n=n: piop_sum(
                *((1, migration_node_piop(route, node, hp)) for node in migration_nodes(pool, n))
            )
        )
        for app, (pool, n) in MIGRATIONS.items()
    },
}

# Whether an application has Pasta multiplications, which is when Kishu's fingerprint route
# pays its per-step cost (DATA.has_mults).
APPLICATION_MULTS = (
    {"recovery": True, "path": False, "qk": False}
    | {f"leansphincs_{h.value}": False for h in LEANSPHINCS_VERIFY}
    | {f"zoodles_{auth}": False for auth in ZOODLES_AUTHS}
    | {f"zoodles_merkle_{auth}": False for auth in ZOODLES_AUTHS}
    | {"zoodles_epoch": False}
    | {f"tachyon{n}": True for n in TACHYON_TRANSACTIONS}
    | {app: True for app in MIGRATIONS}
)
# The proof trees whose last node, Ragu's rerandomization, is a step of its own when the tree
# is re-packed into steps (DATA.own_last_steps), and how many such nodes end the list: two for
# Ragu's two-pass rerandomization. Zoodles has no such node.
OWN_LAST_STEPS = {f"tachyon{n}": 2 for n in TACHYON_TRANSACTIONS}
# Ironwood recovery transactions of several notes under one incoming viewing key, with the
# key's part of the circuit proved once (recovery_key_part).
APPLICATIONS["recovery_wallet"] = APPLICATIONS["recovery"]
PIOP_WORK["recovery_wallet"] = PIOP_WORK["recovery"]
APPLICATION_MULTS["recovery_wallet"] = True
RECOVERY_SHARED_NOTES = (2, 4)
for _notes in RECOVERY_SHARED_NOTES:
    APPLICATIONS[f"recovery_shared{_notes}"] = {
        a: {hp: round(recovery_shared_cost(a, hp, _notes)) for hp in statement_policies(a)}
        for a in ARITHS
    }
    PIOP_WORK[f"recovery_shared{_notes}"] = by_statement(
        lambda route, hp, notes=_notes: piop_sum(
            (1, recovery_key_part(route)[1]), (notes, recovery_note_piop(route, hp))
        )
    )
    APPLICATION_MULTS[f"recovery_shared{_notes}"] = True
APPLICATIONS["ironwood_joinsplit"] = {
    a: {hp: round(ironwood_joinsplit_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS
}
PIOP_WORK["ironwood_joinsplit"] = by_statement(ironwood_joinsplit_piop)
APPLICATION_MULTS["ironwood_joinsplit"] = True
APPLICATIONS["sprout_recovery"] = {
    a: {hp: round(sprout_recovery_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS
}
PIOP_WORK["sprout_recovery"] = by_statement(sprout_recovery_piop)
APPLICATION_MULTS["sprout_recovery"] = True
APPLICATIONS["sapling_recovery"] = {
    a: {hp: round(sapling_recovery_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS
}
PIOP_WORK["sapling_recovery"] = by_statement(sapling_recovery_piop)
APPLICATION_MULTS["sapling_recovery"] = True
APPLICATIONS["orchard_recovery"] = {
    a: {hp: round(orchard_recovery_cost(a, hp)) for hp in statement_policies(a)} for a in ARITHS
}
PIOP_WORK["orchard_recovery"] = by_statement(orchard_recovery_piop)
APPLICATION_MULTS["orchard_recovery"] = True
# A Bonsai verifier alone, as specified and in its variants: its hashes are the scheme's
# under every policy.
for _app, _narrow in BONSAI_VARIANTS.items():
    APPLICATIONS[_app] = {
        a: {hp: round(bonsai_cost(a, _narrow)) for hp in statement_policies(a)} for a in ARITHS
    }
    PIOP_WORK[_app] = by_statement(lambda route, hp, _narrow=_narrow: bonsai_piop(_narrow))
    APPLICATION_MULTS[_app] = False
# A Bonsai Lite verifier alone.
APPLICATIONS["bonsai_lite"] = {
    a: {hp: round(bonsai_lite_cost(a)) for hp in statement_policies(a)} for a in ARITHS
}
PIOP_WORK["bonsai_lite"] = by_statement(lambda route, hp: bonsai_lite_piop())
APPLICATION_MULTS["bonsai_lite"] = False
# The IronwoodJoinSplit at other sizes, and with Bonsai Lite auth at each size.
for _app, _variant in IJS_VARIANTS.items():
    APPLICATIONS[_app] = {
        a: {hp: round(ijs_variant_cost(a, hp, *_variant)) for hp in statement_policies(a)}
        for a in ARITHS
    }
    PIOP_WORK[_app] = by_statement(
        lambda route, hp, _variant=_variant: ijs_variant_piop(route, hp, *_variant)
    )
    APPLICATION_MULTS[_app] = True
# The applications whose user hands over a bare leaf without a fuse of their own, so that the
# masking fold covers the leaf's 2^(step rank) digits rather than a chain's accumulator, and the merge
# that folds the leaf is the host's (DATA.leaf_handoff; the hardware-wallets chapter). Every
# other application's user chain has merges, and its last accumulator is what the fold masks.
LEAF_HANDOFF = {"qk"}
# The applications that take in such a leaf beside a circuit of their own: the transaction
# that a hardware wallet's user makes, the host's Recovery Statement with the wallet's leaf
# folded in (DATA.wallet_handoff). The wallet proves the quantum key's BLAKE3 compression and
# the host the rest, so the circuit's units are the recovery circuit's, charged whoever proves
# them. What the handoff adds is a step of its own, which holds only the merge that takes in
# the wallet's leaf with the circuit's accumulator, and the handoff's fold beside the host's
# own. (A merge in the circuit's first step instead would lengthen the step that the mask
# covers, and costs more.) The added step has no multiplications, so the fingerprint route's
# per-step work is not charged for it. The handoff's fold is taken over a whole step's
# digits, as the device statement's is, which is more than the wallet's vector: an upper
# estimate.
WALLET_HANDOFF = {"recovery_wallet"}


def sized_application(app, a, hp):
    """(units, PIOP work) of an application with Pasta multiplications in a Kishu
    arithmetization, at the digit price in force. At price 0 these are APPLICATIONS' and
    PIOP_WORK's entries, which is asserted below."""
    route = kishu_route(a)
    work = lambda *piops: round(sum(piop_word_mults(piop) for piop in piops))
    if app in ("recovery", "recovery_wallet"):
        return round(recovery_cost(a, hp)), work(recovery_piop(route, hp))
    if app.startswith("recovery_shared"):
        notes = int(app.removeprefix("recovery_shared"))
        return (
            round(recovery_shared_cost(a, hp, notes)),
            work(
                piop_sum((1, recovery_key_part(route)[1]), (notes, recovery_note_piop(route, hp)))
            ),
        )
    if app == "ironwood_joinsplit":
        return round(ironwood_joinsplit_cost(a, hp)), work(ironwood_joinsplit_piop(route, hp))
    if app == "sprout_recovery":
        return round(sprout_recovery_cost(a, hp)), work(sprout_recovery_piop(route, hp))
    if app == "orchard_recovery":
        return round(orchard_recovery_cost(a, hp)), work(orchard_recovery_piop(route, hp))
    if app == "sapling_recovery":
        return round(sapling_recovery_cost(a, hp)), work(sapling_recovery_piop(route, hp))
    if app in IJS_VARIANTS:
        return (
            round(ijs_variant_cost(a, hp, *IJS_VARIANTS[app])),
            work(ijs_variant_piop(route, hp, *IJS_VARIANTS[app])),
        )
    if app in MIGRATIONS:
        nodes = migration_nodes(*MIGRATIONS[app])
        return (
            [round(migration_node_cost(a, hp, node)) for node in nodes],
            work(piop_sum(*((1, migration_node_piop(route, node, hp)) for node in nodes))),
        )
    nodes = tachyon_nodes(*TACHYON_TRANSACTIONS[int(app.removeprefix("tachyon"))])
    return (
        [round(tachyon_node_cost(a, hp, node)) for node in nodes],
        work(piop_sum(*((1, tachyon_node_piop(route, node, hp)) for node in nodes))),
    )


def application_alternatives():
    """{application: {arithmetization: {policy: [(units, PIOP work), ...]}}}: the distinct
    sizings of each application with Pasta multiplications in Kishu's arithmetizations, over
    the digit prices in order, so in decreasing order of digits; the first is the default."""
    table = {}
    for app, has_mults in APPLICATION_MULTS.items():
        if not has_mults:
            continue
        for a in KISHU_ARITHS:
            for hp in STATEMENT_POLICIES:
                sizings = []
                for price in DIGIT_PRICES:
                    with digit_price(price):
                        sizing = sized_application(app, a, hp)
                    if sizing not in sizings:
                        sizings.append(sizing)
                assert sizings[0] == (APPLICATIONS[app][a][hp], PIOP_WORK[app][a][hp]), (app, a, hp)
                table.setdefault(app, {}).setdefault(a, {})[hp] = sizings
    return table


ALTERNATIVES = application_alternatives()

# The arithmetization of each family's application circuit, for `step_gates`; Kishu's configurations
# set theirs by multiplication route.
FIELD = {
    Family.RAGU_PEDERSEN: Arithmetization.PASTA,
    Family.AKITA_FP128: Arithmetization.FIELD128,
    Family.AKITA_FP64: Arithmetization.FIELD64,
    Family.AKITA_PASTA_Q64: Arithmetization.PASTA,
    Family.AKITA_PASTA_SIS: Arithmetization.PASTA,
    Family.AKITA_PASTA: Arithmetization.PASTA,
    Family.WHIR_PASTA_ARC: Arithmetization.PASTA,
    Family.WHIR_GOLD_ARC: Arithmetization.FIELD64,
    Family.WHIR_PASTA_GOLD_ARC: Arithmetization.PASTA,
    Family.PLONKY3_GOLD_ARC: Arithmetization.FIELD64,
    Family.FLOCK_ARC: Arithmetization.BOOLEAN,
    Family.WHIR_PASTA_REC: Arithmetization.PASTA,
    Family.WHIR_GOLD_REC: Arithmetization.FIELD64,
    Family.WHIR_PASTA_GOLD_REC: Arithmetization.PASTA,
    Family.PLONKY3_GOLD_REC: Arithmetization.FIELD64,
    Family.FLOCK_REC: Arithmetization.BOOLEAN,
    Family.BITZ_ARC: Arithmetization.BITZ,
    Family.BITZ_REC: Arithmetization.BITZ,
    Family.KISHU_FP64_CONVENTIONAL: Arithmetization.KISHU_LIMBS,
    Family.KISHU_FP64_POSEIDON: Arithmetization.KISHU_LIMBS,
}

points = []

# Header sizes for the Pedersen-IPA configurations: 2 and 4 as the study priced them, and 9,
# Tachyon's HEADER_SIZE (tachyon-zcash/tachyon, crates/tachyon/src/stamp/proof.rs). The post-quantum
# configurations are priced at 2 and 4 and the page shows them at 2.
TACHYON_HEADER = 9
# One header element in the proof: a packed Pasta element in each of the left and right
# child's copies, for every scheme alike.
HEADER_ELEMENT_BYTES = 2 * 32
PCD_HEADERS = (
    2,
    4,
    TACHYON_HEADER,
)  # the header sizes the page offers; a Tachyon or recovery transaction forces 9

# Pedersen-IPA: the checked-in cycle design, over the configurations the circuit budget
# allows at each step rank, with the fixed circuits as today or packed into the step rank's budget.
for step_rank in STEP_RANKS:
    if _model["challenges_per_binder"](step_rank) < 1 or max_endoscalings(step_rank) < 1:
        continue  # a step rank-12 circuit holds no binder challenge and no endoscaling point
    for packing in (False, True):
        Fn, Fm = fixed_counts(step_rank, packing)
        if packing and (Fn, Fm) == fixed_counts(step_rank, False):
            continue
        Emax = max_endoscalings(step_rank)
        for E in sorted({e for e in (4, 6, 8, 12, 16, 24, 32, Emax) if e <= Emax}):
            for binders in range(min_binders(step_rank), 5):
                r = size(Fn, Fm, binders, E, E, step_rank, 0)
                if r is None:
                    continue
                total, nat, nes = r
                commitments = nat + 2 + nes + 2
                # Rank and endoscalings per step are constants in the code; a
                # binder that binds more than two challenges, or merged fixed circuits,
                # are code changes within the protocol.
                change = "code" if (packing or binders < 4) else "none"
                # Shown at the 128-bit floor only: about 126 classical bits, no post-quantum
                # security (see the security-floor section below).
                points.append(
                    dict(
                        family=Family.RAGU_PEDERSEN,
                        pq=False,
                        step_rank=step_rank,
                        E=E,
                        binders=binders,
                        floor=128,
                        groups=None,
                        packing=packing,
                        circuits=nat + nes,
                        change=change,
                        zk=None,
                        hashes=HashPolicy.POSEIDON,
                        bytes=total,
                        prover=round(
                            commitments * 2**step_rank * pedersen_per_coefficient(step_rank)
                        ),
                        step_prover=round(2**step_rank * pedersen_per_coefficient(step_rank)),
                        fold=0,
                        memory=commitments * 2**step_rank * 32,
                        accumulation=2 * (nat + nes + 5),  # base-field atoms absorbed per merge
                        gates=gates_per_merge(binders, E, E, nat, nes),
                        verify=pedersen_verify(step_rank, nat, nes),
                        folded=nat + nes + 5,
                        label=f"step rank {step_rank}, {E} endoscalings/step, {binders} binder{'s' if binders != 1 else ''}"
                        + (", packed" if packing else ""),
                    )
                )

# The calibration's check: the checked-in configuration's step and merge are the measured fuse.
_checked_in = next(
    p
    for p in points
    if p["family"] == Family.RAGU_PEDERSEN
    and p["step_rank"] == PEDERSEN_FUSE_STEP_RANK
    and p["E"] == 4
    and p["binders"] == 4
    and not p["packing"]
)
assert _checked_in["circuits"] + 5 == PEDERSEN_FUSE_COMMITMENTS, _checked_in["circuits"]
assert (
    abs(
        (_checked_in["step_prover"] + _checked_in["prover"]) / (1000 * WORD_MULTS_PER_MS)
        - PEDERSEN_FUSE_SECONDS
    )
    < 0.005
)

# ---- Security floor ----------------------------------------------------------------
# Akita's catalog and ARC's openings are sized at a 128-bit floor, under the ADPS16 quantum
# core-SVP model.
#
# The higher floor is 147 bits. That is the most that Akita's shipped compression chain
# allows at the catalog's geometry: its first map, at ring dimension 16 and width 4,096,
# certifies at 147.3 bits. A 150-bit floor was tried first (2026-10-15 to 2026-11-12) and
# stopped there. A higher floor needs another chain, as the 170-bit floor has.
#
# At 147 bits the openings in AKITA[147] are planned. Akita's own planner re-planned the
# catalog in a checkout whose single policy, runtime width tables, and compression cells are
# retargeted to that floor (2026-11-12).
#
# The planner leaves two quantities unspecified: the prover's rows term, and the verifier's
# inner-image share. Both are scaled by the growth of the Module-SIS ranks, MODULE_RANK_SCALE, which
# scripts/rank-scale.py computes as follows.
#
# - The instances are the weakest Module-SIS instance of each schedule in the shipped
#   catalog's security report: 115 schedules, of which 79 are fp128, 17 fp64, and 19 fp32.
# - An instance's rank at a floor is the smallest module rank whose maximum secure width
#   covers the instance's width, in the width tables regenerated at that floor.
# - The instance is looked up under the modulus that the variant commits over.
# - The factor is the summed ranks at the floor over the summed ranks at 128 bits.
#
# MODULE_RANK_SUMS_147 holds, for each mapping, the summed ranks at 128 bits and at 147 bits, and the
# number of instances that move up a rank. The mappings are: the catalog's own mix of q128,
# q64, and q32 cells; the 64-bit modulus, from the Goldilocks table, which is identical to
# q64's for these cells; and Pallas, where all the instances but one sit at the width cap at
# both floors. The tables were regenerated on 2026-11-12, and Pallas's on 2026-11-15.
#
# WHIR's proofs measure 18% larger at 150 bits over both fields, taken as 16% at 147. ARC's
# openings scale with the floor.
#
# Pedersen-IPA over Pasta has about 126 classical bits (Pollard rho on a group of order near
# 2^254) and no post-quantum security. So it is shown at the 128-bit floor only, as the
# conventional pre-quantum baseline, and drops out at 147 bits.
MODULE_RANK_INSTANCES = 115
MODULE_RANK_SUMS_147 = {
    RankMapping.OWN: (121, 150, 29),
    RankMapping.Q64: (185, 211, 26),
    RankMapping.PALLAS: (117, 118, 1),
}
MODULE_RANK_MAPPING = {
    LatticeVariant.FP128: RankMapping.OWN,
    LatticeVariant.FP64: RankMapping.Q64,
    LatticeVariant.PASTA_Q64: RankMapping.Q64,
    LatticeVariant.PASTA_SIS: RankMapping.PALLAS,
    LatticeVariant.PASTA: RankMapping.PALLAS,
}
MODULE_RANK_SCALE_147 = {
    v: round(MODULE_RANK_SUMS_147[m][1] / MODULE_RANK_SUMS_147[m][0], 2)
    for v, m in MODULE_RANK_MAPPING.items()
}
assert MODULE_RANK_SCALE_147 == {
    LatticeVariant.FP128: 1.24,
    LatticeVariant.FP64: 1.14,
    LatticeVariant.PASTA_Q64: 1.14,
    LatticeVariant.PASTA_SIS: 1.01,
    LatticeVariant.PASTA: 1.01,
}
MODULE_RANK_SCALE = {128: {v: 1.0 for v in MODULE_RANK_SCALE_147}, 147: MODULE_RANK_SCALE_147}
# At the 170-bit floor the catalog's own mapping is computed as at 147 bits, from the
# width tables regenerated at 170 bits: 39 instances move up a rank. The estimator has not been
# run at that floor for the 64-bit modulus at every cell or for Pallas, so those two mappings'
# sums are on the line through their 128- and 147-bit values.
MODULE_RANK_SUMS_170 = {
    RankMapping.OWN: 160,
    RankMapping.Q64: extrapolate_floor(*MODULE_RANK_SUMS_147[RankMapping.Q64][:2]),
    RankMapping.PALLAS: extrapolate_floor(*MODULE_RANK_SUMS_147[RankMapping.PALLAS][:2]),
}
MODULE_RANK_SCALE[LEVEL3_FLOOR] = {
    v: round(MODULE_RANK_SUMS_170[m] / MODULE_RANK_SUMS_147[m][0], 2)
    for v, m in MODULE_RANK_MAPPING.items()
}
# WHIR at the higher floor: the reference implementation (WizardOfMenlo/whir at afec1fa) at
# 2^17 variables over both fields and rates 1/2 to 1/8, 20 bits of proof of work, the Johnson
# regime, at 128 and 147 bits (2026-11-15; scripts/whir-sweep-147.sh): proof KiB and verifier
# hashes in thousands at each floor. The proofs grow with the floor through the query count,
# independently of any lattice instance; the mean ratios are the page's factors.
WHIR_147 = {  # (field, rate): (KiB at 128, KiB at 147, khashes at 128, khashes at 147)
    ("Field256", "1/2"): (244.3, 284.3, 2.7, 3.1),
    ("Field256", "1/4"): (154.6, 178.7, 2.0, 2.2),
    ("Field256", "1/8"): (122.7, 142.4, 1.7, 1.9),
    ("Goldilocks3", "1/2"): (134.9, 155.7, 2.7, 3.0),
    ("Goldilocks3", "1/4"): (99.4, 114.4, 2.0, 2.2),
    ("Goldilocks3", "1/8"): (84.0, 96.8, 1.7, 1.9),
}
WHIR_SCALE = {128: 1.0, 147: round(statistics.mean(b / a for a, b, _, _ in WHIR_147.values()), 2)}
WHIR_HASHES_SCALE = {
    128: 1.0,
    147: round(statistics.mean(d / c for _, _, c, d in WHIR_147.values()), 2),
}
assert WHIR_SCALE[147] == 1.16 and WHIR_HASHES_SCALE[147] == 1.12
ARC_FLOOR_PCT = round(100 * (147 / 128 - 1))  # ARC's openings per input grow with the floor
# How far the maximum secure widths shrink from 128 to 147 bits, per modulus and ring
# dimension: the median of width_128 / width_147 over the cells the floor binds (neither width
# at the estimator's search cap, the 147-bit width strictly smaller), with the cell count, from
# the production table's policy audit at 128 bits and the regenerated audit at 147 for the
# shipped moduli, and the estimator's CSV tables for Pallas and Goldilocks (scripts/width-shrink.py,
# 2026-11-15). The 32-bit modulus shrinks least; the few cells at the largest dimensions, where
# the 147-bit width is still finite, shrink about 36-fold.
WIDTH_SHRINK_147 = {
    Modulus.Q128: {
        8: (2.7, 18),
        16: (2.8, 9),
        32: (3.0, 5),
        64: (10.0, 465),
        128: (12.3, 209),
        256: (12.9, 150),
        512: (14.0, 78),
        1024: (36.2, 36),
    },
    Modulus.Q64: {
        16: (2.8, 19),
        32: (2.9, 10),
        64: (4.9, 560),
        128: (11.6, 412),
        256: (13.3, 294),
        512: (15.3, 173),
        1024: (14.7, 91),
        2048: (36.1, 44),
    },
    Modulus.Q32: {
        32: (2.8, 20),
        64: (4.4, 421),
        128: (4.5, 140),
        256: (5.3, 98),
        512: (6.1, 41),
        1024: (6.3, 33),
    },
    Modulus.PALLAS: {
        8: (2.8, 9),
        16: (3.0, 5),
        32: (3.0, 2),
        64: (9.7, 236),
        128: (12.5, 102),
        256: (13.1, 65),
        512: (35.8, 29),
    },
    Modulus.GOLDILOCKS: {
        8: (2.1, 20),
        16: (2.8, 19),
        32: (2.9, 10),
        64: (5.3, 605),
        128: (11.5, 414),
        256: (13.1, 306),
        512: (14.7, 177),
        1024: (14.7, 91),
        2048: (36.1, 44),
    },
}
# The two lower floors, at which every family that reaches them has configurations, and all
# three: the 170-bit floor is a floor too, for the lattice-based families alone.
LOWER_FLOORS = (128, 147)
FLOORS = (*LOWER_FLOORS, LEVEL3_FLOOR)
assert DEFAULT_FLOOR in LOWER_FLOORS
# Core-SVP's exponents per BKZ block size under each cost model, and the block size at each
# floor: the catalog's own check reports 128.26 bits at block 484 (its instances land at 484 to
# 486), and its rank-one compression maps certify at 147.3 bits, block 556 (the margin section).
CORE_SVP_EXPONENTS = {"classical": 0.292, "quantum": 0.265, "paranoid": 0.2075}
BLOCK_SIZES = {128: 484, 147: 556, LEVEL3_FLOOR: 642}
# The share of the opening, and of the verifier's work, that scales with the commitment rank:
# the terminal's clear inner images t_i, n_A d_A coordinates per block, 1,344 at the shipped
# 2^14 geometry (seven blocks of rank 3 over ring dimension 64; pasta-proof-size.md §6.1). The
# bits of t are set by Module-SIS, so at a 64-bit modulus twice the coordinates at half the
# width cost the same bytes, and the variant with Pasta images at SIS size prices them at 128
# bits; the "Pasta for everything" variant reveals them as 32-byte field elements. The
# non-terminal images are compressed to 128 bytes and do not scale. The verifier's work is
# taken to divide as the message does. Over the opening at K = 0: 33% at the 128-bit field,
# 35% at the 64-bit field, 30% over Pasta with commitments modulo 2^64 - 59, 26% with Pasta images
# at SIS size, and 42%
# with Pasta for everything.
IMAGE_COORDS = 1344
IMAGE_COORD_BYTES = {
    LatticeVariant.FP128: 16,
    LatticeVariant.FP64: 16,
    LatticeVariant.PASTA_Q64: 16,
    LatticeVariant.PASTA_SIS: 16,
    LatticeVariant.PASTA: 32,
}
IMAGE_SHARE = {v: IMAGE_COORDS * IMAGE_COORD_BYTES[v] / AKITA[128][v][0] for v in IMAGE_COORD_BYTES}


def module_rank_factor_share(variant, factor):
    """The multiplier on the opening, or on the verifier's work, when the rank grows by `factor`."""
    return 1 + IMAGE_SHARE[variant] * (factor - 1)


def floor_label(floor):
    return {147: ", 147‑bit", LEVEL3_FLOOR: ", 170‑bit"}.get(floor, "")


def application_policy(hashes, policy):
    """The hash policy that an application's own hashing is counted under for a configuration: the
    page's policy for a configuration that has no hashing of its own; at the 170-bit floor, the
    configuration's own policy where its hash matches the floor, so that the study's hashes in
    the application are that hash too, and BLAKE2s's count under the level's BLAKE2s policy."""
    if hashes == HashPolicy.ANY:
        return policy
    if hashes in LEVEL3_MATCHING:
        return hashes
    return HashPolicy.BLAKE2S if hashes in LEVEL3_POLICIES else hashes


def floor_policies(floor):
    """The hash policies that configurations exist under at a floor: at the 170-bit floor its two
    readings of the transcript's hash, and no Poseidon, whose instances are at 128 bits."""
    return LEVEL3_POLICIES if floor == LEVEL3_FLOOR else HASH_POLICIES


# The user's handoff merge under the note's §5.8 deferral: its circuit derives the challenge
# from the mask's K commitment images and the mask's evaluations at the claims' points, checks
# the commitment identity on the K images, and folds the claims. The decomposition of the
# response and the range and norm proofs are the aggregator's first fold's, which the
# zero-knowledge-layer merge that the accumulation prover prices already carries. The circuit
# takes whole step circuits of the step rank at the masked rank's commitment rate.
def handoff_merge_gates(variant, K, circuits, hp):
    if hp == HashPolicy.POSEIDON:
        hashing = HASH_GATES_PER_ATOM * (K * ATOMS_PER_COMMITMENT[variant] + circuits)
    else:
        hashing = conventional_hash_gates(
            K * image_bytes(hp) + circuits * claim_bytes(variant, hp), hp
        )
    return (
        hashing + K * FOLD_GATES_PER_IMAGE * image_bytes(hp) // IMAGE_BYTES + circuits * CLAIM_GATES
    )


def handoff_merge_cost(variant, K, circuits, step_rank, hp, floor, log_n):
    steps = math.ceil(handoff_merge_gates(variant, K, circuits, hp) / gate_budget(step_rank))
    return steps * 2**step_rank * ajtai_per_coefficient(variant, True, floor, log_n=log_n)


# Akita: no cycle, so endoscalings and binders do not exist. The committed groups are the
# stages plus one batch of every step circuit's witness; the number of step circuits follows
# from the merge circuit's gate estimate and the step rank's budget.
for variant, hp in itertools.product(
    (
        LatticeVariant.FP128,
        LatticeVariant.FP64,
        LatticeVariant.PASTA_Q64,
        LatticeVariant.PASTA_SIS,
        LatticeVariant.PASTA,
    ),
    (*HASH_POLICIES, *LEVEL3_POLICIES),
):
    K = STAGES + 1
    for floor in FLOORS:
        if hp not in floor_policies(floor):
            continue
        for zk in (False, True):
            for step_rank in STEP_RANKS:
                circuits = akita_circuits(variant, K, step_rank, zk, hp)
                if circuits is None:
                    continue  # the per-circuit claim's hashing exceeds this step rank's budget
                gates = akita_merge_gates(variant, K, circuits, zk, hp)
                atoms = akita_atoms(variant, K, circuits, zk)
                log_len = step_rank + math.log2(
                    circuits
                )  # the decider's accumulator is at the ordinary length, masked or not
                module_rank_scale = MODULE_RANK_SCALE[floor][variant]
                # The opening is the floor's own plan; the floor's rank growth over the
                # catalog's own matrices enters the verifier through the inner images' share.
                # The accumulation matrix is the floor's ℓ∞ table's, masked or not
                # (ajtai_per_coefficient); the terminal's images are under the terminal's own
                # matrix.
                opening = akita_bytes(variant, K - 1, log_len, floor)
                instance = (
                    K * image_bytes(hp) + 2 * K * 32 + 4 + circuits * claim_bytes(variant, hp)
                )
                accumulator = accumulator_coefficients(variant, step_rank, circuits)
                # The bounds' N is this configuration's accumulator in digits, and the mask's
                # coordinates are stored at their own width.
                log_n = math.log2(accumulator * DIGITS[variant])
                mask_bits = mask_coordinate_bits(log_n=log_n)
                mask_sumcheck_atoms(mask_length(log_n=log_n))
                per_coefficient = ajtai_per_coefficient(variant, zk, floor, log_n=log_n)
                # The 128-bit and Goldilocks variants are Akita's published parameter sets;
                # the Pasta variants need a modulus profile Akita lacks, and the variant with
                # commitments modulo 2^64 - 59 a decoupled commitment modulus.
                change = (
                    "none" if variant in (LatticeVariant.FP128, LatticeVariant.FP64) else "design"
                )
                points.append(
                    dict(
                        family=AKITA_FAMILY[variant],
                        pq=True,
                        step_rank=step_rank,
                        E=None,
                        binders=None,
                        floor=floor,
                        hashes=hp,
                        groups=K,
                        packing=None,
                        circuits=circuits,
                        change=change,
                        zk=zk,
                        bytes=round(opening + instance),
                        prover=round(circuits * 2**step_rank * per_coefficient),
                        accumulation_prover=round(
                            circuits * 2**step_rank * per_coefficient
                            + sumcheck_factor(variant, hp)
                            * accumulation_sumchecks(variant, accumulator)
                        ),
                        memory=accumulator_bytes(variant, accumulator),
                        peak_memory=round(
                            peak_fuse_bytes(
                                accumulator_bytes(variant, accumulator),
                                accumulator * DIGITS[variant],
                                CLAIM_BYTES[variant],
                                zk,
                                mask_bits,
                            )
                        ),
                        step_prover=round(2**step_rank * per_coefficient),
                        fold=round(
                            mask_fold(variant, accumulator, floor)
                            + handoff_merge_cost(variant, K, circuits, step_rank, hp, floor, log_n)
                        )
                        if zk
                        else 0,
                        fold_leaf=round(
                            mask_fold(variant, 2**step_rank, floor)
                            + handoff_merge_cost(variant, K, circuits, step_rank, hp, floor, log_n)
                        )
                        if zk
                        else 0,
                        accumulation=atoms,
                        gates=gates,
                        **(
                            dict(opening=opening_work(variant, accumulator, floor, zk))
                            if variant in OPENING_FIELD
                            else {}
                        ),
                        verify=akita_verify(
                            variant,
                            log_len,
                            zk,
                            module_rank_factor_share(variant, module_rank_scale),
                        ),
                        folded=K,
                        label=f"step rank {step_rank}, {circuits} circuit{'s' if circuits != 1 else ''}, {K} groups"
                        + claim_field_label(variant, hp)
                        + HASH_LABEL[hp]
                        + (", ZK" if zk else "")
                        + floor_label(floor),
                    )
                )

# WHIR (ePrint 2024/1586), hash-based, over a 255-bit field such as Pasta's, which is FFT
# friendly. Measured with the reference implementation (WizardOfMenlo/whir at afec1fa; the
# rows are in estimates/whir-sweep.tsv): 128-bit security in the proven Johnson regime;
# 20 bits of grinding; folding factor 4. Per rate: proof bytes at 2^17, the growth per
# doubling of the witness, the verifier's hashes at 2^17, and the queries over all rounds,
# which is also the growth in hashes per doubling, one more Merkle level per query.
# The measurements are in estimates/whir-sweep-grind.tsv (2026-10-21, the same binary, --reps
# 3): both fields, rates 1/2 to 1/64, and a maximum proof-of-work of 0, 16, 20 or 24 bits in
# the query phase, at 2^17 and 2^18. The rate-1/8, 20-bit rows reproduce the earlier sweep
# (122.7 and 128.0 KiB over the 256-bit field). Over Goldilocks the claims are in its cubic
# extension, which 128-bit security needs under the correlated-agreement bound, where the
# quadratic extension is left at about 87 bits. Under BEEP the quadratic one serves (the next
# table).
# On the regime: the conjectures up to capacity were refuted over large fields in late 2025
# (Crites and Stewart, ePrint 2025/2046; ePrint 2026/1367 §5.4). Between the Johnson bound and
# capacity the question is open: proximity gaps beyond Johnson have been proved for
# Reed-Solomon codes in large characteristic and for adequate parameters (Dao, Kominers and
# Thaler, ePrint 2026/2056), and refuted over binary fields (ePrint 2026/2424). Every
# configuration's query counts are for a proximity parameter within the Johnson bound, the
# configurations derived from BEEP included: BEEP needs only list decodability, which every code has
# up to that bound. The ones used in practice also have efficient list decoding algorithms, needed
# to prove knowledge soundness by an efficient reduction.
RATES = ("1/2", "1/4", "1/8", "1/16", "1/32", "1/64")
GRIND_DEFAULT = 16  # the default of the functions below; the page picks per configuration
WHIR_MEAS = {}
# estimates/whir-sweep-beep.tsv is the same grid over Goldilocks's quadratic extension, by
# scripts/whir-sweep-beep.sh, under the diagnostic switch of scripts/patches/whir/, which takes
# the fold's error as BEEP's with affine folding challenges, 2/|F| (ePrint 2026/2930, Theorem
# 5.3). The reference implementation's own proximity-gap term is about 87 bits in that field,
# and it would grind for the rest. Its other terms stay and cost 7 to 21 bits of proof of
# work. The query counts are those of the cubic extension.
for table in ("whir-sweep-grind.tsv", "whir-sweep-beep.tsv"):
    rows = (HERE / "estimates" / table).read_text().rstrip("\n").split("\n")
    header = rows[0].split("\t")
    for line in rows[1:]:
        row = dict(zip(header, line.split("\t")))
        key = (WhirField(row["field"]), int(row["pow_max"]), row["rate"])
        WHIR_MEAS.setdefault(key, {})[int(row["log2_size"])] = dict(
            bytes=float(row["proof_KiB"]) * 1024,
            hashes=float(row["verifier_khashes"]) * 1000,
            queries=int(row["queries"]),
            first=int(row["first_samples"]),
        )

# The grinding settings are the ones measured for both fields at 2^17 and 2^20.
GRINDS = tuple(
    sorted(
        {
            g
            for (s, g, r), m in WHIR_MEAS.items()
            if 17 in m and 20 in m
            if all(
                (s2, g, r2) in WHIR_MEAS and 20 in WHIR_MEAS[(s2, g, r2)]
                for s2 in (WhirField.FIELD256, WhirField.GOLDILOCKS3)
                for r2 in RATES
            )
        }
    )
)


def whir_meas(sizes, grind, rate):
    """(bytes at 2^17, bytes per doubling, verifier hashes at 2^17, queries over all rounds).
    The slope is taken over the three doublings to 2^20, since the page extrapolates up to
    seven doublings and a one-doubling slope carries its measurement noise into every
    configuration."""
    m = WHIR_MEAS[(sizes, grind, rate)]
    m17 = m[17]
    far, span = (m[20], 3) if 20 in m else (m[18], 1)
    return m17["bytes"], (far["bytes"] - m17["bytes"]) / span, m17["hashes"], m17["queries"]


# Three hash-based variants. Pasta: the witness, the trees and the merge circuit all over the
# 255-bit field, Poseidon at 288 gates and 35,000 word multiplications per permutation, a leaf
# of 16 elements in four permutations. Goldilocks: everything over the 64-bit field, with a
# width-12 Poseidon of rate 8 at about 480 gates (118 x^7 boxes of four multiplications) and
# 7,200 word multiplications (the matrix multiplications included), a leaf of 16 elements in
# two permutations, and multiplications at 1.5 words. Hybrid: a Pasta witness committed as
# four 64-bit limbs per coefficient and tested over Goldilocks, with the merge circuit over
# Pasta, so the trees use Pasta's Poseidon over limbs packed three to an element, 16 limbs to
# a leaf in two permutations; a Goldilocks Poseidon verified non-natively in a Pasta circuit
# would cost about 75 times more per node.
# Plonky3 is a STARK toolkit whose commitment layer is univariate FRI over a small prime
# field (BabyBear, KoalaBear, Mersenne31 or Goldilocks) with Poseidon2 hashing. It is priced
# here over Goldilocks for comparability, under the same ARC accumulation, with Poseidon rather
# than Poseidon2 (its default), and with FRI's decider proof at 1.95 times WHIR's: the WHIR
# paper's measured ratio at matched field, rate and 128-bit security (306 against 157 KiB at
# 2^24, rate 1/2), which follows from FRI's queries scaling as lambda log d against WHIR's
# lambda log log d. Its deployed parameters target about 100 bits under conjectures.
BEEP_SAMPLES = 5  # DEEP samples a fold without an MCA bound (BEEP's Table 1: 4 to 5)
BEEP_FLOOR = 128  # the floor of the configurations derived from BEEP
HASH_VARIANTS = {
    HashVariant.WHIR: dict(
        sizes=WhirField.FIELD256,
        gates=288,
        native=35000,
        leaf_perms=4,
        leaf_bytes=512,
        elems=1,
        mult=32,
        size_factor=1,
    ),
    HashVariant.WHIR_GOLD: dict(
        sizes=WhirField.GOLDILOCKS3,
        gates=480,
        native=7200,
        leaf_perms=2,
        leaf_bytes=128,
        elems=1,
        mult=1.5,
        size_factor=1,
    ),
    HashVariant.WHIR_HYBRID: dict(
        sizes=WhirField.GOLDILOCKS3,
        gates=288,
        native=35000,
        leaf_perms=2,
        leaf_bytes=128,
        elems=4,
        mult=1.5,
        size_factor=1,
    ),
    HashVariant.PLONKY3: dict(
        sizes=WhirField.GOLDILOCKS3,
        gates=480,
        native=7200,
        leaf_perms=2,
        leaf_bytes=128,
        elems=1,
        mult=1.5,
        size_factor=1.95,
    ),
}


# The Goldilocks variants under BEEP: the same variants with the claims in the quadratic
# extension, which BEEP's folding error allows at the 128-bit floor, where the
# correlated-agreement bound needs the cubic one. They are configurations of the same families,
# derived (the measured implementation does not use BEEP), at that floor alone, and ranked with the strongest
# assumption, as BitZ's are.
BEEP_VARIANT = {  # a Goldilocks variant's counterpart under BEEP
    HashVariant.WHIR_GOLD: HashVariant.WHIR_GOLD_BEEP,
    HashVariant.WHIR_HYBRID: HashVariant.WHIR_HYBRID_BEEP,
    HashVariant.PLONKY3: HashVariant.PLONKY3_BEEP,
}
for name, beep in BEEP_VARIANT.items():
    HASH_VARIANTS[beep] = dict(
        HASH_VARIANTS[name],
        sizes=WhirField.GOLDILOCKS2,
        family=name,
        profile="beep",
        floors=(BEEP_FLOOR,),
    )


# The page's family of each hash-based variant's ARC configurations; a variant under BEEP has the
# family of the variant it derives from.
ARC_FAMILY = {
    HashVariant.WHIR: Family.WHIR_PASTA_ARC,
    HashVariant.WHIR_GOLD: Family.WHIR_GOLD_ARC,
    HashVariant.WHIR_HYBRID: Family.WHIR_PASTA_GOLD_ARC,
    HashVariant.PLONKY3: Family.PLONKY3_GOLD_ARC,
}


def variant_family(variant):
    return ARC_FAMILY[HASH_VARIANTS[variant].get("family", variant)]


# The family of a hash-based family's configurations under its own recursion.
RECURSIVE_FAMILY = {
    Family.WHIR_PASTA_ARC: Family.WHIR_PASTA_REC,
    Family.WHIR_GOLD_ARC: Family.WHIR_GOLD_REC,
    Family.WHIR_PASTA_GOLD_ARC: Family.WHIR_PASTA_GOLD_REC,
    Family.PLONKY3_GOLD_ARC: Family.PLONKY3_GOLD_REC,
    Family.FLOCK_ARC: Family.FLOCK_REC,
    Family.BITZ_ARC: Family.BITZ_REC,
}


def recursive_family(family):
    return RECURSIVE_FAMILY[family]


def variant_floors(variant):
    return HASH_VARIANTS[variant].get("floors", LOWER_FLOORS)


def variant_label(variant):
    beep = HASH_VARIANTS[variant].get("profile") == "beep"
    return ", quadratic extension, Johnson bound with BEEP (derived)" if beep else ""


def hv(variant, hp):
    """The variant's hash figures under the policy: its Poseidon (`gates` and `native` per
    permutation, `leaf_perms` permutations per first-round leaf), or BLAKE3 at one
    compression per node, with the leaf's bytes (16 elements of the witness's field: 32-byte
    Pasta elements, or 8-byte Goldilocks words or limbs) in 64-byte blocks."""
    v = HASH_VARIANTS[variant]
    if hp == HashPolicy.POSEIDON:
        return v
    if hp == LEVEL3_SHA3_384:
        # SHA3-384 trees: a Keccak permutation a node, and the leaf's bytes at the sponge's rate.
        return dict(
            v,
            gates=HASH_UNITS[ApplicationHash.KECCAK][HashUnit.GATES],
            leaf_perms=v["leaf_bytes"] / SHA3_384_RATE,
        )
    if level3(hp):
        # BLAKE2b-384 trees: a node's two digests of 48 bytes are one compression, and the
        # leaf's bytes are in 128-byte blocks. A tree's binding at that floor needs the wider
        # digest whatever the transcript's hash.
        return dict(v, gates=BLAKE2B_384_GATES, leaf_perms=v["leaf_bytes"] / BLAKE2B_BLOCK)
    if hp == HashPolicy.BLAKE2S:
        # BLAKE2s trees: a compression a node, as with BLAKE3, at Sapling's count in a circuit
        # and the estimated cost natively.
        return dict(
            v,
            gates=BLAKE2S_GATES,
            native=BLAKE2S_NATIVE,
            leaf_perms=v["leaf_bytes"] / BLAKE2S_BLOCK,
        )
    return dict(
        v, gates=BLAKE3_GATES, native=BLAKE3_NATIVE, leaf_perms=v["leaf_bytes"] / BLAKE3_BLOCK
    )


def whir_bytes(variant, rate, log_elems, grind=GRIND_DEFAULT):
    """The stand-alone proof's bytes at 2^log_elems elements. Under BEEP each fold, one a
    variable, also sends the two halves' evaluations at BEEP_SAMPLES points."""
    v = HASH_VARIANTS[variant]
    b17, slope, _, _ = whir_meas(v["sizes"], grind, rate)
    deep = (
        log_elems * 2 * BEEP_SAMPLES * ELEM_BYTES[v["sizes"]] if v.get("profile") == "beep" else 0
    )
    return (b17 + slope * (log_elems - 17) + deep) * v["size_factor"]


# A hash commitment is not homomorphic, so Ragu's split accumulation does not apply. ARC
# (ePrint 2024/1731) accumulates Reed-Solomon proximity claims instead: its verifier checks
# t = 2 lambda / log2(1/rate) Merkle openings per input in the proven, Johnson-bound regime
# (the factor 2 is that bound's; see the note on the regime at WHIR's measurements), each a
# path through the accumulator's tree over N/rate elements, plus a few field operations per
# opening. A merge has two inputs. A Merkle node is one Poseidon permutation, 288 gates in the
# circuit and about 35,000 word multiplications natively over a 255-bit field, with the
# S-boxes and the matrix multiplications all full multiplications. The accumulation prover
# encodes the step's witness by FFT over N/rate points and builds the Merkle trees of the
# witness and of the new accumulator, N/(16 rate) leaves each, four permutations per leaf and
# one per inner node. The decider checks the final accumulator with a WHIR proof, which is
# the compressed proof; at the root nobody has yet combined the two child accumulators with
# the root's own witness, so the decider's proof opens those three oracles in its first
# round, each under its own Merkle root (Ulrich Haböck), and two first-round trees are added
# to the measured stand-alone proof at its first-round sample count, with pruned paths, in
# bytes and in the verifier's hashes. WARP (ePrint 2025/753) has the same opening count for Reed-Solomon
# codes, (1 + l^2) t against ARC's l t for l inputs, and a linear-time prover only with
# linear-time codes, which does not help here, since the cost is the hashing, not the encoding.
ARC_ATOMS = 40  # the accumulators' roots and claims, absorbed per merge

# Grinding (Ulrich Haböck, 2026-10-21): g bits of proof of work in the query phase let the
# queries carry lambda - g bits, so t = 2 (lambda - g) / log2(1/rate). The prover pays 2^g
# evaluations of the grinding hash per merge, and the merge circuit checks one per input. The
# grinding hash is taken as the variant's own Merkle hash, so that the check is one node in the
# circuit: for the Poseidon variants 2^16 permutations are under a percent of the merge's
# prover and 2^20 about five percent; for the BLAKE3 families 2^20 compressions are about half
# a merge's prover, so 16 bits is the setting at which the prover does not appreciably pay.


def arc_openings(rate, floor=DEFAULT_FLOOR, grind=GRIND_DEFAULT):
    return math.ceil(2 * (floor - grind) / math.log2(int(rate.split("/")[1])))


def arc_merge_gates(
    variant, rate, log_len, floor=DEFAULT_FLOOR, grind=GRIND_DEFAULT, hp=HashPolicy.BLAKE3
):
    v = hv(variant, hp)
    inv = int(rate.split("/")[1])
    depth = (
        log_len + math.log2(v["elems"]) + math.log2(inv)
    )  # path nodes plus the leaf's permutations
    t = arc_openings(rate, floor, grind)
    hashes = 2 * t * depth + (2 if grind else 0)  # plus the grinding check per input
    return hashes * v["gates"] + 2 * t * 16 + 2000


def arc_circuits(
    variant, rate, step_rank, floor=DEFAULT_FLOOR, grind=GRIND_DEFAULT, hp=HashPolicy.BLAKE3
):
    circuits = 1
    for _ in range(30):
        new = math.ceil(
            arc_merge_gates(variant, rate, step_rank + math.log2(circuits), floor, grind, hp)
            / gate_budget(step_rank)
        )
        if new == circuits:
            return circuits
        circuits = new
    return circuits


def grind_prover(native, grind):
    """The grinding's word multiplications per merge: 2^g evaluations of the grinding hash."""
    return 2**grind * native if grind else 0


def arc_per_coefficient(variant, rate, log_len, hp=HashPolicy.BLAKE3):
    """Word multiplications per Pasta-sized coefficient of the step's witness: the encoding
    FFT over the committed elements divided by the rate, and the Merkle trees of the witness
    and of the new accumulator."""
    v = hv(variant, hp)
    inv = int(rate.split("/")[1])
    log_elems = log_len + math.log2(v["elems"])
    fft = v["elems"] * inv * 0.5 * (log_elems + math.log2(inv)) * v["mult"]
    tree = v["elems"] * inv / 16 * (v["leaf_perms"] + 1) * v["native"]
    return fft + 2 * tree


def arc_accumulator_bytes(variant, rate, log_len):
    """The accumulator's codeword, the witness over the rate in the field's elements, and its
    Merkle tree of 16-element leaves at 32 bytes a node."""
    v = HASH_VARIANTS[variant]
    inv = int(rate.split("/")[1])
    elements = 2**log_len * v["elems"] * inv
    return elements * ELEM_BYTES[v["sizes"]] + elements / 16 * 2 * 32


# Zero knowledge for WHIR and FRI, measured with Plonky3's HVZK-WHIR (eprint 2026/391 composed
# into a hiding commitment: interleaved zero-knowledge encoding, masked sumchecks, HVZK code
# switching, a masked base case), its `zk_overhead` benchmark at commit f98331687 on one core:
# KoalaBear with a quintic extension, folding 4, rate 1/4, 100 bits per phase under the
# capacity bound, 16 bits of grinding; masks of message length 16 at rate 1/32. Proofs: 30,914
# against 103,583 bytes at 2^16 and 37,490 against 110,139 at 2^18, an additive 73 KB; prover
# on mains with the native CPU flag 30.7 against 53.0 ms at 2^16 and 121.1 against 139.5 ms at
# 2^18, an additive 19 to 22 ms, 15% at 2^18 and halving per doubling (a first run on battery
# without the flag gave 12%). The additive bytes are mask spot checks, 21 per mask
# group with about five groups and paths of about twelve levels (the hiding security report),
# about 1,300 hash checks per proof, which the recursive merge and the decider pay; they are
# scaled with the floor as queries are. Over Pasta the mask symbols are larger than the
# measured 20-byte extension elements, which is not applied. Whether ARC's accumulation
# preserves zero knowledge has not been examined; its merge is left unchanged.
ZK_BYTES = 73000
ZK_HASHES = 1300
ZK_PROVER = (0.15, 18)


def zk_bytes(floor, zk):
    return ZK_BYTES * floor / 100 if zk else 0


def zk_hashes(floor, zk):
    return ZK_HASHES * floor / 100 if zk else 0


def zk_prover(log_elems, zk):
    return 1 + ZK_PROVER[0] * 2 ** (ZK_PROVER[1] - log_elems) if zk else 1


def whir_verify_hashes(variant, rate, log_elems, floor, grind=GRIND_DEFAULT):
    _, _, hashes, queries = whir_meas(HASH_VARIANTS[variant]["sizes"], grind, rate)
    return (
        (hashes + queries * (log_elems - 17))
        * WHIR_HASHES_SCALE[floor]
        * (2.07 if variant_family(variant) == Family.PLONKY3_GOLD_ARC else 1)
    )


ARC_DECIDER_TREES = (
    3  # the decider's first round opens the two child accumulators and the root's witness
)
WHIR_FOLD = 16  # the reference implementation's folding factor: elements per first-round leaf
ELEM_BYTES = {
    WhirField.FIELD256: 32,
    WhirField.GOLDILOCKS3: 24,
    WhirField.GOLDILOCKS2: 16,
}  # a committed element: the 255-bit field; Goldilocks's cubic extension; its quadratic one


def whir_extra_trees(variant, rate, log_elems, grind=GRIND_DEFAULT, hp=HashPolicy.BLAKE3):
    """(bytes, hashes) that the decider's batched first round adds to a stand-alone proof: the
    extra oracles' opened leaves and paths at the measured first-round sample count, the paths
    pruned as a multiproof (the optimizer's expected count, which also stands in for a Merkle
    cap)."""
    v = hv(variant, hp)
    m = WHIR_MEAS[(v["sizes"], grind, rate)][17]
    height = round(log_elems + math.log2(int(rate.split("/")[1])) - math.log2(WHIR_FOLD))
    path_hashes = frib.expected_multiproof_hashes(height, m["first"])
    extra = ARC_DECIDER_TREES - 1
    return (
        extra
        * (m["first"] * WHIR_FOLD * ELEM_BYTES[v["sizes"]] + path_hashes * 32)
        * v["size_factor"],
        extra * (path_hashes + m["first"] * v["leaf_perms"]),
    )


for variant, hp in itertools.product(HASH_VARIANTS, HASH_POLICIES):
    for grind in GRINDS:
        for floor in variant_floors(variant):
            for zk in (False, True):
                for rate in RATES:
                    for step_rank in HASH_STEP_RANKS:
                        circuits = arc_circuits(variant, rate, step_rank, floor, grind, hp)
                        log_len = step_rank + math.log2(circuits)
                        log_elems = log_len + math.log2(HASH_VARIANTS[variant]["elems"])
                        native = hv(variant, hp)["native"]
                        extra_bytes, extra_hashes = whir_extra_trees(
                            variant, rate, log_elems, grind, hp
                        )
                        points.append(
                            dict(
                                family=variant_family(variant),
                                profile=HASH_VARIANTS[variant].get("profile"),
                                pq=True,
                                step_rank=step_rank,
                                E=None,
                                binders=None,
                                floor=floor,
                                grind=grind,
                                hashes=hp,
                                groups=2,
                                packing=None,
                                circuits=circuits,
                                change="design",
                                zk=zk,
                                rate=rate,
                                # Zero knowledge is paid once per transaction, at the handoff to the public
                                # aggregator: the masks sit in the decider's proof and verification, and the
                                # masked prover's extra work goes to the fold, not to every merge.
                                bytes=round(
                                    (whir_bytes(variant, rate, log_elems, grind) + extra_bytes)
                                    * WHIR_SCALE[floor]
                                    + zk_bytes(floor, zk)
                                    + 2 * 32
                                    + 10 * 32
                                    + 4
                                ),
                                memory=round(arc_accumulator_bytes(variant, rate, log_len)),
                                prover=round(
                                    2**log_len * arc_per_coefficient(variant, rate, log_len, hp)
                                    + grind_prover(native, grind)
                                ),
                                step_prover=round(
                                    2**step_rank * arc_per_coefficient(variant, rate, log_len, hp)
                                ),
                                fold=round(
                                    (zk_prover(log_elems, zk) - 1)
                                    * 2**log_len
                                    * arc_per_coefficient(variant, rate, log_len, hp)
                                ),
                                accumulation=ARC_ATOMS,
                                gates=round(
                                    arc_merge_gates(variant, rate, log_len, floor, grind, hp)
                                ),
                                verify=round(
                                    (
                                        whir_verify_hashes(variant, rate, log_elems, floor, grind)
                                        + extra_hashes
                                        + zk_hashes(floor, zk)
                                    )
                                    * native
                                    + 1e6
                                ),
                                folded=2,
                                label=f"step rank {step_rank}, rate {rate}, {arc_openings(rate, floor, grind)} openings/input, {circuits} circuits"
                                + variant_label(variant)
                                + HASH_LABEL[hp]
                                + (", ZK" if zk else "")
                                + floor_label(floor),
                            )
                        )

# Binary-field systems: Flock (arXiv 2607.27491) and Binius64 on the FRI-Binius and Ligerito
# commitments, Boolean R1CS over 𝔽₂ with claims in 𝔽₂^128 and a bit-oriented hash. They have
# no Pasta circuits, so the merge is priced in its own terms: ARC's openings as for the other
# hash-based variants, each path node a BLAKE3 compression in a block of 2^13 committed bits,
# Flock's layout for a batch, so the merge is a Boolean witness of that many bits, and there
# is no step rank. Proof bytes come from
# Ulrich Haböck's FRI-Binius proof-size optimizer (frib_optimizer.sage, ported beside it as
# frib_optimizer.py): the floor's security in the list-decoding regime with the largest list
# that the correlated-agreement bound allows, up to 2^15, the configuration's grinding, and the
# folding schedule that minimises the compressed proof with Merkle-cap multiproofs, interpolated
# between the whole witness sizes around the merge's. Three designs: the witness packed into
# 𝔽₂^256, which is also the field of the folding and sum-check challenges; the witness
# packed into 𝔽₂^64 with the challenges drawn from its cubic extension 𝔽₂^192, which is the
# field that the agreement bound sees, as Plonky3's FRI pairs a base field with an extension;
# and the witness packed straight into GF(2^191), a prime-degree field with a trinomial and
# no subfields (Ulrich Haböck's suggestion, for the arithmetic). Ring switching (ePrint
# 2024/504, §1.3) packs 2^kappa bits into each element and assumes a power-of-two degree over
# 𝔽₂, which 192 and 191 are not, so the second design packs into 𝔽₂^64 (kappa = 6) and needs
# the ring-switching sum-check restated over L tensor 𝔽₂^64, and the third lays the witness
# out as 191 columns that the PIOP batches and switches in one step of degree 191; both are
# design changes that the paper does not write down. Under the correlated-agreement bound a
# 128-bit field cannot reach 128 bits at these sizes; under BEEP it can, which is the fourth
# design (F2_DESIGNS). The first-round oracle has the same bytes under any packing,
# so a query opens 32 bytes per 256 witness bits there and the checking field's bytes per
# element after it. The prover is counted in word multiplications, a 64-bit carry-less
# multiplication as one: Flock's measured 82,100 BLAKE3 compressions per second on one core
# for the PIOP (its Table 5: witness generation 5%, zero-check and lincheck 46%, which run
# over 𝔽₂^128 and are scaled by half the checking field's multiplication cost over 𝔽₂^128's);
# and for the commitment the additive NTT, the first tree, the ring-switching products, the
# folds, the folded trees, and the sum-checks, counted in carry-less multiplications, hashes,
# and word XORs, and scaled to the FRI-Binius paper's single-threaded 144 ms commitment and
# 160 ms opening at 2^28 bits, rate 1/2, over 𝔽₂^128 (its Table 2). The ARC configurations pay the
# NTT, two trees, and the ring switching; the recursive configurations a full proof. The decider's
# verifier is the proof's authentication and leaf hashes at BLAKE3's native cost plus its field
# multiplications. Zero knowledge comes in two variants. The full mask is Diamond's
# binary-field construction (ePrint 2025/1015), which is the optimizer's own zk option: a
# random polynomial of witness size under the same Merkle root as the witness, opened with it
# in an extra first round, and the commitment doubled. The Zook-style variant (ePrint
# 2026/391) is derived, not measured: the main oracle's zero-knowledge encoding costs nothing
# in the proof (its random coefficients fit the witness padding); each folding round's
# sum-check variables get a group of masks of four coefficients (the round polynomials'
# degree plus one), each with its own zero-knowledge randomness, encoded at rate 1/256 and
# spot-checked floor/8 times through a pruned multiproof; the ring-switching claim's revealed
# element of the tensor algebra gets a mask of 2^kappa coefficients; and the terminal's base
# case is a full mask of the terminal's size. FRI-Binius has no code switching and no
# out-of-domain samples, which are what make WHIR's Zook masks large (their message holds the
# previous encoding's randomness, Theorem 10.2), so its masks are small; they belong to the
# proof, not to the oracles, so the ARC decider's three trees do not multiply them. The
# ring-switching mask is this page's design, not the paper's; the ARC merge is left unchanged,
# as for WHIR.
# The designs, keyed by the checking field's bits: the packing degree over 𝔽₂ (what the ring
# switching handles, in one step or two), the NTT twiddle's cost in carry-less
# multiplications (a 32-bit subfield twiddle in the tower fields, one per 64-bit limb; a
# full-field twiddle in GF(2^191), which has no subfield to hold the evaluation domain), and
# the configuration's label. A GF(2^191) multiplication is six limb products and one cheap reduction
# by the trinomial x^191 + x^9 + 1, against the tower's six limb products, six limb reductions
# and a cubic reduction; the limb counts are the same.
F2_DESIGNS = {
    256: dict(pack=256, twiddle=4, label="256-bit field"),
    192: dict(pack=64, twiddle=1, label="64-bit packing, 192-bit field"),
    191: dict(pack=191, twiddle=7, label="191-bit field, direct packing"),
    # FRI-Binius under BEEP with affine folding challenges (frib_optimizer's `beep_samples`):
    # the folding error is 2/|F| at any list size, so the paper's own 128-bit field serves at
    # the 128-bit floor, 127 bits, and the list can sit near the Johnson bound. No
    # implementation exists, so the configurations are derived, at that floor alone, and ranked with
    # the strongest assumption, as BitZ's are. The list's batching error L/|F| is left to
    # F2_BEEP_LIST_BITS bits of grinding. The samples' evaluations, a multiplication an
    # element a sample, are under a percent of the prover and are not added.
    128: dict(
        pack=128,
        twiddle=2,
        label="128-bit field, Johnson bound with BEEP (derived)",
        beep=5,
        floors=(128,),
    ),
}
F2_BEEP_LIST_BITS = 8
F2_FIRST_BYTES = 32  # opened bytes per 256 witness bits in the first round, under any packing
CLMULS = {
    64: 1,
    128: 4,
    191: 7,
    192: 8,
    256: 11,
}  # 64-bit carry-less multiplications per field multiplication: Karatsuba over the limbs, plus the reductions
# Measured on 2026-11-21 on one core of an M4 Max on mains (scripts/clmul-bench.c): a GF(2^128)
# multiplication by six PMULL instructions, Karatsuba and a three-step reduction, takes
# GF128_MEASURED_NS with sixteen independent chains in flight, 2.8 word multiplications at the
# page's 3e9 a second, against the table's four carry-less multiplications taken as one word
# multiplication each. The factor scales every width's count to that measurement, so a
# carry-less multiplication costs 0.7 word multiplications wherever the table prices work.
GF128_MEASURED_NS = 0.94
CLMUL_WORD_MULTS = GF128_MEASURED_NS * WORD_MULTS_PER_MS / 1e6 / CLMULS[128]


def elem_bytes(bits):
    return (bits + 7) // 8


def limbs(bits):
    return (bits + 63) // 64


XOR_WEIGHT = (
    1 / 8
)  # a 64-bit word XOR against a word multiplication: the vector units do several per cycle
NTT_STAGES_SAVED = 4  # butterfly stages that the paper's interleaving saves in the commitment (§5)
FLOCK_PIOP_SHARE = (
    0.05,
    0.464,
)  # of Flock's prover: witness generation; zero-check and lincheck (Table 5, BLAKE3)
FRIB_MEASURED_MS = (
    144,
    160,
)  # FRI-Binius Table 2: single-threaded commit and open at 2^28 bits, rate 1/2, 𝔽₂^128
BLAKE3_PER_SECOND = 82100
WORD_MULTS_PER_SECOND = 3e9
ZK_LABEL = {None: "", "mask": ", ZK, batched mask", "zook": ", ZK, Zook-style, derived"}
ZOOK_MASK_COEFFS = 4  # a sum-check mask: the round polynomials' degree plus one
ZOOK_MASK_RATE_BITS = 8  # the mask code's rate, 1/256


def clmuls(a, b):
    """Carry-less multiplications for the product of an a-bit and a b-bit field element."""
    return CLMULS[a] if a == b else limbs(a) * limbs(b)


def zook_masks(rounds, terminal, floor, chal, pack):
    """(bytes, hashes, prover word multiplications) of Zook-style masking: per folding round a
    group of one mask per folded variable, the ring-switching claim's mask of 2^kappa
    coefficients, each mask with floor/8 random coefficients of its own, encoded at rate
    1/256 and spot-checked floor/8 times with pruned paths, plus the masks' claimed sums and
    the terminal's full mask; the prover encodes and hashes the masks."""
    tzk = math.ceil(floor / ZOOK_MASK_RATE_BITS)
    elem = elem_bytes(chal)
    groups = [(r["ell"], ZOOK_MASK_COEFFS) for r in rounds] + [
        (1, pack)
    ]  # (masks per leaf, message length)
    bytes_, hashes, ops = terminal * elem, 0, 0
    for masks, length in groups:
        positions = (length + tzk) << ZOOK_MASK_RATE_BITS
        height = math.ceil(math.log2(positions))
        paths = frib.expected_multiproof_hashes(height, tzk)
        bytes_ += tzk * masks * elem + paths * 32 + masks * elem
        hashes += paths + tzk
        ops += (
            masks * positions * height / 2 * limbs(chal)
            + positions * masks * elem / 64 * boolean_native()
        )
    return bytes_, hashes, ops


def f2_ops(bits, rate_bits, chal, pack, rounds, twiddle):
    """Operation counts of the FRI-Binius prover on `bits` witness bits, in word
    multiplications: the additive NTT of the first oracle, at `twiddle` carry-less
    multiplications per butterfly; its tree; the ring switching (two passes of a
    checking-field element by each bit, the tensor expansion and its sum-check over the
    packed coefficients); and the folds (the first step of the first round over the packing
    field), the folded trees, and the BaseFold sum-check."""
    first_bytes = bits * 2**rate_bits / 8
    n = first_bytes * 8 / pack
    ntt = n * (math.log2(n) - NTT_STAGES_SAVED) / 2 * twiddle
    tree = (
        first_bytes / 64 + first_bytes / (F2_FIRST_BYTES << rounds[0]["ell"])
    ) * boolean_native()
    packed = bits / pack
    switch = 2 * bits * limbs(chal) * XOR_WEIGHT + 4 * packed * CLMULS[chal] * CLMUL_WORD_MULTS
    fold = 3 * packed * CLMULS[chal] * CLMUL_WORD_MULTS
    for i, r in enumerate(rounds):
        units = 2 ** (r["height"] + r["ell"])  # the round's oracle, in 256-bit units
        if i == 0:
            symbols = units * 256 / pack
            fold += symbols / 2 * (clmuls(pack, chal) + CLMULS[chal]) * CLMUL_WORD_MULTS
        else:
            fold += (
                units * CLMULS[chal] * CLMUL_WORD_MULTS
                + (units * elem_bytes(chal) / 64 + units / 2 ** r["ell"]) * boolean_native()
            )
    return dict(ntt=ntt, tree=tree, switch=switch, fold=fold)


FRIB_CALIB_ROUNDS = [
    dict(ell=2, height=m - 2 + 1) for m in range(20, 0, -2)
]  # the paper's folding factor 4
_calib = f2_ops(2**28, 1, 128, 128, FRIB_CALIB_ROUNDS, twiddle=2)
F2_SCALE = (
    FRIB_MEASURED_MS[0] * WORD_MULTS_PER_MS / (_calib["ntt"] + _calib["tree"]),
    FRIB_MEASURED_MS[1] * WORD_MULTS_PER_MS / (_calib["switch"] + _calib["fold"]),
)


def f2_piop(bits, chal):
    """Flock's measured prover less its commitment, per witness bit (one per AND gate), with
    the zero-check and lincheck scaled by half the checking field's multiplication cost over
    𝔽₂^128's."""
    per_gate = WORD_MULTS_PER_SECOND / BLAKE3_PER_SECOND / BLAKE3_ANDS_PADDED
    gen, check = FLOCK_PIOP_SHARE
    return bits * per_gate * (gen + check * (1 + (CLMULS[chal] / CLMULS[128] - 1) / 2))


@functools.lru_cache(maxsize=None)
def frib_at(w, rate_bits, floor, grind, chal, trees, zk, policy):
    """The optimizer's proof of 2^w witness bits in the design with the checking field
    `chal`, opening `trees` oracles in its first round, with the full mask if `zk`, with the
    largest list that its agreement check admits: compressed bytes, queries, the list's log,
    authentication hashes, opened bytes, the verifier's field multiplications (the ring
    switching, the folds per query, the sum-checks, the mask's combination), and the prover's
    counts over the folding rounds (the mask's commitment is charged in `f2_prover`). The
    prover's counts are of the Boolean families' hash in force, so `policy`, which has to be
    that hash's, is in the key of the cache."""
    assert policy == BOOLEAN_POLICY
    pack, twiddle = F2_DESIGNS[chal]["pack"], F2_DESIGNS[chal]["twiddle"]
    # The list is the optimizer's own: the largest that the agreement bound admits, with the
    # codeword's length counted in field elements, as the original now does.
    out = frib.optimize(
        w,
        rate_bits,
        floor,
        grind,
        zk="true" if zk else "false",
        field_bits=chal,
        first_bytes=F2_FIRST_BYTES,
        first_trees=trees,
        beep_samples=F2_DESIGNS[chal].get("beep"),
        list_bits=F2_BEEP_LIST_BITS if F2_DESIGNS[chal].get("beep") else None,
    )
    rounds = out["rounds"]
    folds = [
        r for r in rounds if r["ell"] > 0
    ]  # a zk schedule with no reduction opens the mask and folds nothing
    packed_log = w - math.log2(pack)
    return dict(
        bytes=out["compressed"],
        queries=out["queries"],
        lb=out["list_bits"],
        # the verifier hashes the pruned paths, as the original now counts them
        auth=sum(r["compressed_auth_bytes"] for r in rounds) / frib.HASH_BYTES,
        opened=sum(r["opened_bytes"] for r in rounds),
        field_mults=2 * packed_log * pack
        + out["queries"] * (sum(2 ** r["ell"] for r in folds) + (1 if zk else 0))
        + 6 * packed_log,
        ops=f2_ops(2**w, rate_bits, chal, pack, folds, twiddle),
        # the mask is a polynomial of the witness's size, committed beside it in the
        # first round (Ulrich Haböck's correction of 2026-11-12)
        mask_share=1 if zk else 0,
        zook=zook_masks(folds, out["terminal_elements"], floor, chal, pack),
    )


def frib_proof(bits, rate, floor, grind, chal, trees, zk=False):
    """The same for a witness of `bits` bits, interpolated between the whole sizes around it:
    bytes, hashes and multiplications linearly in the logarithm, the prover's counts
    geometrically; the queries and the list are the larger size's."""
    rate_bits = int(math.log2(int(rate.split("/")[1])))
    w = math.log2(bits)
    w0 = math.floor(w)
    f = w - w0
    a = frib_at(w0, rate_bits, floor, grind, chal, trees, zk, BOOLEAN_POLICY)
    b = frib_at(w0 + 1, rate_bits, floor, grind, chal, trees, zk, BOOLEAN_POLICY) if f else a
    lin = lambda k: a[k] + (b[k] - a[k]) * f
    return dict(
        bytes=lin("bytes"),
        auth=lin("auth"),
        opened=lin("opened"),
        field_mults=lin("field_mults"),
        queries=b["queries"],
        lb=b["lb"],
        mask_share=a["mask_share"],
        ops={k: a["ops"][k] * (b["ops"][k] / a["ops"][k]) ** f for k in a["ops"]},
        zook=tuple(x + (y - x) * f for x, y in zip(a["zook"], b["zook"])),
    )


def f2_bytes(p, zk):
    """The proof's bytes, with the Zook-style masks when that variant is chosen."""
    return p["bytes"] + (p["zook"][0] if zk == "zook" else 0)


def f2_prover(bits, rate, floor, grind, chal, recursive, zk=None):
    """Word multiplications of the 𝔽₂ prover: Flock's PIOP, the scaled commitment (the NTT
    and two trees with the ring switching for an ARC step; a full proof for a recursive
    step), under zero knowledge the witness-size mask's commitment or the Zook-style masks'
    encoding, and the grinding."""
    p = frib_proof(
        bits, rate, floor, grind, chal, 1 if recursive else ARC_DECIDER_TREES, zk == "mask"
    )
    ops = p["ops"]
    mask = 1 + p["mask_share"] if zk == "mask" else 1
    if recursive:
        pcs = F2_SCALE[0] * mask * (ops["ntt"] + ops["tree"]) + F2_SCALE[1] * (
            ops["switch"] + ops["fold"]
        )
    else:
        pcs = (
            F2_SCALE[0] * (mask * (ops["ntt"] + ops["tree"]) + ops["tree"])
            + F2_SCALE[1] * ops["switch"]
        )
    if zk == "zook":
        pcs += F2_SCALE[0] * p["zook"][2]
    return f2_piop(bits, chal) + pcs + grind_prover(boolean_native(), grind)


def f2_verify(p, grind, chal, zk=None):
    """The decider's word multiplications: the proof's bytes absorbed into the transcript,
    its authentication and leaf hashes, the grinding check, the Zook-style masks' spot
    checks, and its field multiplications."""
    return (
        ceil_div(f2_bytes(p, zk), 64)
        + p["auth"]
        + p["opened"] / 64
        + (2 if grind else 0)
        + (p["zook"][1] if zk == "zook" else 0)
    ) * boolean_native() + p["field_mults"] * CLMULS[chal] * CLMUL_WORD_MULTS


# A hash-based family's merge also verifies its two inputs' PIOPs. Ragu's PIOP is evaluation
# based and its claims are in the merge already; Flock's and Zinc+'s are sum-checks, whose
# verifiers the merge runs. For Flock that is the zerocheck and the lincheck over the witness's
# variables, and a sum-check per base matrix (one BLAKE3 compression's R1CS, a nonzero a wire)
# that reduces the matrix's evaluation to a committed one for the accumulation to take, in
# place of the native verifier's own evaluation of the small matrices, which a circuit should
# not do. For BitZ it is Zinc+'s PIOP, the same shape, and the grand-product GKR, a layer per
# variable. A round costs four multiplications in the checking field: a degree-three
# univariate at the challenge and the running eq factor. The Boolean merge multiplies by
# Karatsuba or Toom-3 (CLMUL_ANDS); BitZ's hybrid merge commits each product as a 128-bit element.
PIOP_ROUND_MULTS = 4
BITZ_FIELD_BITS = 128


def f2_piop_verifier_mults(log_bits):
    """Field multiplications of one input's Flock PIOP verifier at a witness of 2^log_bits."""
    matrix_rounds = math.log2(boolean_block())
    return PIOP_ROUND_MULTS * (2 * log_bits + 3 * matrix_rounds)


def bitz_piop_verifier_mults(log_bits):
    """Field multiplications of one input's Zinc+ PIOP and GKR verifiers at 2^log_bits bits."""
    n = math.ceil(log_bits)
    return f2_piop_verifier_mults(log_bits) + PIOP_ROUND_MULTS * n * (n + 1) / 2


KECCAK_FLOCK_BLOCK = 2**16  # Flock's block for one Keccak permutation (K_LOG in its keccak.rs)


def f2_merge(rate, floor, grind=GRIND_DEFAULT, chal=128, block=None):
    """(hashes, AND gates) of a merge: two inputs, ARC's openings, paths through the tree of
    the 𝔽₂^128-packed witness divided by the rate, at its fixed point, plus the grinding
    check per input and the inputs' PIOP verifiers in the checking field `chal`. A hash's
    block is that of the Boolean families' hash in force, unless one is given."""
    block = block or boolean_block()
    inv = int(rate.split("/")[1])
    t = arc_openings(rate, floor, grind)
    hashes = 2 * t * 30
    ands = hashes * block
    for _ in range(40):
        verifier = 2 * f2_piop_verifier_mults(math.log2(ands)) * CLMUL_ANDS[chal]
        ands = hashes * block + verifier
        depth = (
            math.log2(ands / 128 * inv / 16) + 4
        )  # path nodes, plus four compressions for a 256-byte leaf
        new = 2 * t * depth + (2 if grind else 0)
        if abs(new - hashes) < 1:
            break
        hashes = new
    return round(hashes), round(hashes * block + verifier)


for hp in BOOLEAN_POLICIES:
    with boolean_hash(hp):
        for grind in GRINDS:
            for floor in LOWER_FLOORS:
                for rate in RATES:
                    for chal, design in F2_DESIGNS.items():
                        if floor not in design.get("floors", LOWER_FLOORS):
                            continue
                        hashes, ands = f2_merge(rate, floor, grind, chal)
                        for zk in ZK_LABEL:
                            p = frib_proof(
                                ands, rate, floor, grind, chal, ARC_DECIDER_TREES, zk == "mask"
                            )
                            points.append(
                                dict(
                                    family=Family.FLOCK_ARC,
                                    hashes=hp,
                                    profile="beep" if design.get("beep") else None,
                                    pq=True,
                                    step_rank=None,
                                    E=None,
                                    binders=None,
                                    floor=floor,
                                    grind=grind,
                                    groups=2,
                                    packing=None,
                                    circuits=None,
                                    change="design",
                                    zk=zk is not None,
                                    zkv=zk,
                                    rate=rate,
                                    field=chal,
                                    # The masks sit in the decider's proof and verification; the mask's prover work
                                    # is paid once per transaction, at the handoff to the public aggregator, in the fold.
                                    bytes=round(f2_bytes(p, zk) + 2 * 32 + 10 * 16 + 4),
                                    memory=round(
                                        ands * int(rate.split("/")[1]) * 5 / 32
                                    ),  # the packed codeword and its tree of 256-byte leaves
                                    prover=round(
                                        f2_prover(ands, rate, floor, grind, chal, False, None)
                                    ),
                                    # The family has no step rank: its step is a Boolean circuit of BOOL_STEP_BITS AND gates
                                    # at the merge's per-bit cost, which is its capacity for the transaction measure.
                                    step_prover=round(
                                        BOOL_STEP_BITS
                                        * f2_prover(ands, rate, floor, grind, chal, False, None)
                                        / ands
                                    ),
                                    fold=round(
                                        f2_prover(ands, rate, floor, grind, chal, False, zk)
                                        - f2_prover(ands, rate, floor, grind, chal, False, None)
                                    ),
                                    accumulation=ARC_ATOMS,
                                    gates=ands,
                                    verify=round(f2_verify(p, grind, chal, zk)),
                                    folded=2,
                                    label=f"rate {rate}, {design['label']}, list 2^{p['lb']}, {p['queries']} queries, {arc_openings(rate, floor, grind)} openings/input, {hashes:,} BLAKE3, {ands / 1e6:.1f}M AND gates"
                                    + ZK_LABEL[zk]
                                    + boolean_label()
                                    + floor_label(floor),
                                )
                            )

# ---- Native recursion in place of ARC (Quang Dao, 2026-10-15) ---------------------------
# Each hash-based scheme is also priced with full recursive verification, beside its ARC
# configurations: the merge circuit verifies its two input proofs, each step emits a full proof, and
# the decider verifies one proof. The merge's hashing is twice the verifier's Merkle hashes
# at the proof's witness size (the WHIR sweep measured the hashes at 2^17 and the queries
# per doubling), and the witness is the step's circuits, which hold the application at the
# step rank and the two verifiers, at a fixed point. The prover makes a full proof: the encoding
# and the tree of the witness, then the folding rounds, each an encoding and a tree of the
# folded polynomial, a geometric series in the folding factor 4, so four thirds of the
# encode-and-commit work against ARC's two trees. The decider's cost is the same verifier.
REC_ARITH_GATES = 10000  # the verifier's sum-check and folding arithmetic, per input proof


def rec_hashes(variant, rate, log_elems, floor, zk=False, grind=GRIND_DEFAULT):
    return whir_verify_hashes(variant, rate, log_elems, floor, grind) + zk_hashes(floor, zk)


def rec_merge_gates(
    variant, rate, log_len, floor, zk=False, grind=GRIND_DEFAULT, hp=HashPolicy.BLAKE3
):
    v = hv(variant, hp)
    log_elems = log_len + math.log2(v["elems"])
    return (
        2 * rec_hashes(variant, rate, log_elems, floor, zk, grind) * v["gates"]
        + 2 * REC_ARITH_GATES
    )


def rec_circuits(
    variant, rate, step_rank, floor, zk=False, grind=GRIND_DEFAULT, hp=HashPolicy.BLAKE3
):
    circuits = 1
    for _ in range(30):
        new = math.ceil(
            rec_merge_gates(variant, rate, step_rank + math.log2(circuits), floor, zk, grind, hp)
            / gate_budget(step_rank)
        )
        if new == circuits:
            return circuits
        circuits = new
    return circuits


def rec_per_coefficient(variant, rate, log_len, hp=HashPolicy.BLAKE3):
    v = hv(variant, hp)
    inv = int(rate.split("/")[1])
    log_elems = log_len + math.log2(v["elems"])
    fft = v["elems"] * inv * 0.5 * (log_elems + math.log2(inv)) * v["mult"]
    tree = v["elems"] * inv / 16 * (v["leaf_perms"] + 1) * v["native"]
    return (fft + tree) * 4 / 3


for variant, hp in itertools.product(HASH_VARIANTS, HASH_POLICIES):
    for grind in GRINDS:
        for floor in variant_floors(variant):
            for zk in (False, True):
                for rate in RATES:
                    for step_rank in HASH_STEP_RANKS:
                        # Under recursion only the user's last proof, handed to the public aggregator,
                        # is masked; the public merges and the decider's proof are of public data, so
                        # the zero-knowledge configurations equal the plain configurations but for
                        # the fold, which carries the one masked proof's extra prover work.
                        circuits = rec_circuits(variant, rate, step_rank, floor, False, grind, hp)
                        log_len = step_rank + math.log2(circuits)
                        log_elems = log_len + math.log2(HASH_VARIANTS[variant]["elems"])
                        native = hv(variant, hp)["native"]
                        points.append(
                            dict(
                                family=recursive_family(variant_family(variant)),
                                profile=HASH_VARIANTS[variant].get("profile"),
                                pq=True,
                                step_rank=step_rank,
                                E=None,
                                binders=None,
                                floor=floor,
                                grind=grind,
                                hashes=hp,
                                groups=2,
                                packing=None,
                                circuits=circuits,
                                change="design",
                                zk=zk,
                                rate=rate,
                                bytes=round(
                                    whir_bytes(variant, rate, log_elems, grind) * WHIR_SCALE[floor]
                                    + 2 * 32
                                    + 4
                                ),
                                prover=round(
                                    2**log_len * rec_per_coefficient(variant, rate, log_len, hp)
                                    + grind_prover(native, grind)
                                ),
                                step_prover=round(
                                    2**step_rank * rec_per_coefficient(variant, rate, log_len, hp)
                                ),
                                fold=round(
                                    (zk_prover(log_elems, zk) - 1)
                                    * 2**log_len
                                    * rec_per_coefficient(variant, rate, log_len, hp)
                                ),
                                accumulation=ARC_ATOMS,
                                gates=round(
                                    rec_merge_gates(variant, rate, log_len, floor, False, grind, hp)
                                ),
                                verify=round(
                                    rec_hashes(variant, rate, log_elems, floor, False, grind)
                                    * native
                                    + 1e6
                                ),
                                folded=2,
                                label=f"step rank {step_rank}, rate {rate}, {round(rec_hashes(variant, rate, log_elems, floor, False, grind)):,} hashes/input, {circuits} circuits"
                                + variant_label(variant)
                                + HASH_LABEL[hp]
                                + (", ZK" if zk else "")
                                + floor_label(floor),
                            )
                        )


# Ligerito's verifier, for the recursion of BitZ: its levels, their rates and their query counts
# are the proof of concept's resolved configurations (bitz_levels, BITZ_QUERIES), by profile. A
# query opens a column of the level's interleaved elements through a path of the level's depth.
# The nodes are priced as BLAKE3 compressions in blocks of 2^13 committed bits, as the 𝔽₂ family's
# configurations price them.
# Flock's implementation hashes with SHA-256 (§2), 31,400 witness bits per compression in its
# arithmetization (BitZ, Table 2) at 42,100 per second: 3.8 times the merge bits and half
# the throughput, for every configuration of these families alike. BitZ reports that proving many
# hashes with a binary-field SNARK beats its 7,144-bit CM arithmetization, so the hybrid
# merge takes the former. Ligerito's levels have their own rates, so a configuration's rate applies
# to its proof bytes and, in the ARC configurations, to the accumulator's openings, not to the
# verifier. The 𝔽₂ family's recursive merge verifies the step's own FRI-Binius proof twice: its
# hashes as BLAKE3 compressions and its field multiplications by Karatsuba or Toom-3, at the fixed
# point.
def f2_rec_merge(rate, floor, grind, chal, zk=None):
    """(hashes, witness bits) of the recursive merge, plus the grinding check per input."""
    bits = 2**25
    hashes = 0
    for _ in range(40):
        p = frib_proof(bits, rate, floor, grind, chal, 1, zk == "mask")
        hashes = 2 * (p["auth"] + p["opened"] / 64 + (p["zook"][1] if zk == "zook" else 0)) + (
            2 if grind else 0
        )
        new = (
            hashes * boolean_block()
            + 2 * (p["field_mults"] + f2_piop_verifier_mults(math.log2(bits))) * CLMUL_ANDS[chal]
        )
        if abs(new - bits) < 1:
            break
        bits = new
    return round(hashes), round(bits)


for hp in BOOLEAN_POLICIES:
    with boolean_hash(hp):
        for grind in GRINDS:
            for floor in LOWER_FLOORS:
                for rate in RATES:
                    for chal, design in F2_DESIGNS.items():
                        if floor not in design.get("floors", LOWER_FLOORS):
                            continue
                        for zk in ZK_LABEL:
                            # Under recursion only the user's last proof is masked (see the WHIR recursion
                            # configurations): the configurations equal the plain configurations but for the
                            # fold.
                            hashes, bits = f2_rec_merge(rate, floor, grind, chal, None)
                            p = frib_proof(bits, rate, floor, grind, chal, 1, False)
                            points.append(
                                dict(
                                    family=Family.FLOCK_REC,
                                    hashes=hp,
                                    profile="beep" if design.get("beep") else None,
                                    pq=True,
                                    step_rank=None,
                                    E=None,
                                    binders=None,
                                    floor=floor,
                                    grind=grind,
                                    groups=2,
                                    packing=None,
                                    circuits=None,
                                    change="design",
                                    zk=zk is not None,
                                    zkv=zk,
                                    rate=rate,
                                    field=chal,
                                    bytes=round(f2_bytes(p, None) + 2 * 32 + 4),
                                    prover=round(
                                        f2_prover(bits, rate, floor, grind, chal, True, None)
                                    ),
                                    step_prover=round(
                                        BOOL_STEP_BITS
                                        * f2_prover(bits, rate, floor, grind, chal, True, None)
                                        / bits
                                    ),
                                    fold=round(
                                        f2_prover(bits, rate, floor, grind, chal, True, zk)
                                        - f2_prover(bits, rate, floor, grind, chal, True, None)
                                    ),
                                    accumulation=ARC_ATOMS,
                                    gates=bits,
                                    verify=round(f2_verify(p, grind, chal, None)),
                                    folded=2,
                                    label=f"rate {rate}, {design['label']}, list 2^{p['lb']}, {p['queries']} queries, {hashes:,} hashes/merge, {bits / 1e6:.0f}M witness bits"
                                    + ZK_LABEL[zk]
                                    + boolean_label()
                                    + floor_label(floor),
                                )
                            )

# A step of the 𝔽₂ family proved alone, with no merge: a full proof of the step's AND gates, the
# commitment and its opening with Flock's PIOP, as a recursive step's prover is; its masks under
# zero knowledge; and a stand-alone proof, with one tree in its first round.
for p in points:
    if p["family"] in (Family.FLOCK_ARC, Family.FLOCK_REC):
        alone = (BOOL_STEP_BITS, p["rate"], p["floor"], p["grind"], p["field"])
        with boolean_hash(p["hashes"]):
            p["nopcd_step"] = round(f2_prover(*alone, True, None))
            p["nopcd_fold"] = round(
                f2_prover(*alone, True, p["zkv"]) - f2_prover(*alone, True, None)
            )
            p["nopcd_bytes"] = round(
                f2_bytes(frib_proof(*alone, 1, p["zkv"] == "mask"), p["zkv"]) + 2 * 32 + 4
            )

# BitZ (ePrint 2026/2141): a hash-based PCS over any finitely generated ring through binary
# fields. The witness is bit-decomposed and committed packed over 𝔽₂^128 with Flock's
# Ligerito; a claim over a ring R is lifted to the integers (a random prime where R is
# large) and proved in the exponent of 𝔽₂^128 by GKR grand products, so the cost is per bit
# and independent of R. With the Universal Constraint Systems of Zinc+ (ePrint 2026/855) the
# application is native over Pasta's field: integer witnesses with ideal membership modulo
# p, projected to a random prime field for the PIOP, so a Pasta gate is a 255-bit value and a
# 255-bit quotient, 510 committed bits. The merge is a hybrid circuit: the two Ligerito
# verifications as SHA-256 over 𝔽₂, and the GKR and PIOP verifiers native over 𝔽₂^128 and the
# projection field, their products committed as 128-bit elements (bitz_piop_verifier_mults in
# bitz_point). The PCS's sizes and times are measured (BITZ_MEASURED below). The prover is the
# commitment and the opening. The opening's grand-product GKR, which lifts the integer claims
# into the exponent of a generator of F_2^128, does not depend on the rate (Quang Dao: the
# prover with grand-product GKR is just really expensive). The commitment doubles with each
# halving of the rate. Beyond the measured floor the Ligerito bytes and the verifier scale
# with the floor, as queries do. The PIOP of Zinc+ adds, per its Table 4, 1.6 times the PCS
# prover's time on the application's share, 2 ms of verifier, and 36 kbytes of proof.
# The application and the merge are proved by the paper's hybrid SNARK, not by the PCS alone:
# its PIOP over the integers for arithmetic and a binary-field PIOP for bit logic, over one
# commitment to every witness bit. Its Table 14 measures that end to end, on witnesses split
# evenly between SHA-256 and multiplications modulo 2^32, beside Table 10's PCS alone at the
# same size, both at rate 1/2 and 100 bits on one thread of the paper's machine. Each entry is
# (log2 witness bits): (Table 14's prover ms, Table 10's). The PIOP's share is the mean ratio
# less one, on every committed bit, the merge's as well as the application's. The hybrid's
# proof is 33 kbytes more than the PCS's at 2^23 bits and its verifier 1.5 ms more, which the
# allowances below cover.
BITZ_HYBRID_MS = {
    23: (35.4, 24.3),
    24: (57.1, 47.3),
    25: (108, 79.9),
    26: (199, 151),
    27: (390, 298),
    28: (794, 537),
    29: (1509, 1094),
}
BITZ_PIOP = dict(
    prover=round(statistics.mean(a / b for a, b in BITZ_HYBRID_MS.values()) - 1, 2),
    verify_ms=2.0,
    bytes=36000,
)
# Hinoki is Tal Derei's BitZ with BEEP backend for Halo 2 (zcash/halo2#1021), measured on its
# circuit of the IronwoodJoinSplit (zcash/orchard#605). The circuit has one signed net value, a
# BLAKE3 tree of 32 levels, and its BLAKE2b computations in the backend's binary relation.
#
# This record is of an EARLIER revision. It is kept for the analyses that were made there and at
# the replayed revision and have not been made again: the replay's check of the rates and of the
# verifier's rule, the opening's profiles, and the product trees by the grid's shape. Its proof
# is not zero-knowledge, and its circuit adds by complete additions throughout. The times are of
# 2026-12-07, on one thread of an Apple M4 Max on mains, by the revision's own benchmark
# (benches/recovery.rs): ten proofs after a warm-up, in one process, with the field arithmetic
# portable and in ARM64 assembly. The configuration is the portable build's medians. The
# stages' times are one traced run's, for shares alone.
HINOKI_EARLIER = dict(
    orchard_revision="05a7fc3d2ba8375915528bc2ac4e4e13077c87e5",
    halo2_revision="63b32e688a2e77ef7b135a16ba9c9246d1764cef",
    prove_ms=(
        588.920,
        590.697,
        587.315,
        599.478,
        592.811,
        596.309,
        598.600,
        595.419,
        592.682,
        604.043,
    ),
    prove_asm_ms=(
        540.635,
        545.091,
        537.866,
        545.505,
        540.393,
        547.147,
        549.833,
        547.454,
        552.982,
        545.686,
    ),
    verify_ms=(
        130.768,
        129.300,
        129.400,
        128.057,
        131.028,
        132.174,
        131.400,
        128.781,
        131.935,
        128.540,
    ),
    synthesis_ms=(45.366, 47.277, 48.929, 47.193, 47.744, 47.309, 49.236, 46.758, 47.607, 46.838),
    proof_bytes=74_804,
    # The process's peak footprint, which the preparation of the key sets (a mock prover's
    # check of the circuit, and the key's compilation): the proofs that follow do not exceed
    # it, so the prover's own peak is at most this and is not measured.
    peak_bytes=1_776_176_296,
    witness_bits=8_234_480,
    padded_log=23,
    binary_bits=2_200_320,
    binary_gates=2_173_796,
    binary_products=1_262_448,
    equations=40_719,
    linear_terms=107_720,
    products=72_691,
    slots=83_678,
    rate_logs=(5, 8),
    rows_log=17,
    queries=(47, 30),
    query_grinding_bits=16,
    tree_levels=32,
    # The medians of ten traced proofs' stages, in milliseconds (scripts/hinoki-stages.py).
    # `rest` is what the opening takes beside its product trees and BEEP. A traced proof takes a
    # little longer than an untraced one; `traced_prove_ms` is the traced proofs' median.
    traced_prove_ms=602.1,
    stage_ms=dict(
        witness=41.3,
        commitment=35.0,
        products=32.0,
        lookups=0.2,
        bits=113.6,
        binary=127.7,
        product_trees=184.6,
        rest=42.4,
        beep=32.2,
        beep_grinding=11.1,  # of BEEP's time, its searches for the grinding nonces
    ),
)
HINOKI_EARLIER_PROVE_S = statistics.median(HINOKI_EARLIER["prove_ms"]) / 1000
# Hinoki, measured at the revision that the configurations are of: the same circuit, the
# IronwoodJoinSplit of two inputs and two outputs, with incomplete additions in its scalar
# multiplications, a smaller binary relation, additions of whole words checked by equations,
# and zero-knowledge masking. One thread of an Apple M4 Max on mains, ten proofs after a warm-up at each of
# seven opening profiles (estimates/hinoki-variants.tsv, by scripts/hinoki-variants.sh). The
# record is the profile with no masking at the benchmark's own rates; its stages are a traced
# run's, the prover's and the verifier's. The benchmark does not print the binary relation's
# gates, so they are taken as its bits.
with (HERE / "estimates" / "hinoki-variants.tsv").open() as f:
    HINOKI_VARIANTS = {
        row["variant"]: {
            k: (v if k in ("variant", "ladder") else float(v) if v else None)
            for k, v in row.items()
        }
        for row in csv.DictReader(f, delimiter="\t")
    }
HINOKI_UNMASKED, HINOKI_MASKED = "plain", "masked-compact"
# A profile's ladder says how much of the proof is masked. Two ladders mask all of it, and are
# the zero-knowledge ones; the others mask one more layer each, for the cost of each layer.
HINOKI_ZK_LADDERS = ("beep-mask-pallas:", "beep-mask-pallas-compact:")
# The layers in the order that the ladders add them, by profile, from no masking to all of it.
HINOKI_LAYERS = (
    ("plain", "none"),
    ("layer-opening", "the commitment and BEEP"),
    ("layer-binary", "the binary relation's opening"),
    ("layer-gkr", "the product trees' GKR, and the binary gates"),
    ("layer-folds", "the integer folds"),
    ("layer-pallas-bits", "the bit sum-check over Pallas"),
    ("masked", "the gates and lookups over Pallas"),
)


def hinoki_masking_kind(variant):
    """Whether a profile masks nothing, all of the proof, or a part of it."""
    ladder = variant["ladder"]
    if ladder.startswith("beep:"):
        return "none"
    return "zk" if ladder.startswith(HINOKI_ZK_LADDERS) else "partial"


def hinoki_record_of(v):
    """A table's row of a profile's measurements, in the form of the measured record."""
    return dict(
        # the medians of the profile's ten proofs, which the table has
        prove_ms=(v["prove_ms"],),
        verify_ms=(v["verify_ms"],),
        synthesis_ms=(v["synthesis_ms"],),
        proof_bytes=round(v["proof_bytes"]),
        proof_bytes_range=(round(v["proof_bytes_min"]), round(v["proof_bytes_max"])),
        # what the prover allocates beyond what the key holds, and the two together
        prove_peak_bytes=round(v["prove_peak_bytes"]),
        peak_bytes=round(v["prove_peak_bytes"] + v["held_bytes"]),
        witness_bits=round(v["witness_bits"]),
        padded_log=round(math.log2(v["padded_bits"])),
        equations=round(v["equations"]),
        products=round(v["products"]),
        slots=round(v["slots"]),
        # the rates, before any explicit slack below the Johnson bound
        rate_logs=tuple(int(x) for x in v["ladder"].rsplit(":", 1)[1].split("~")[0].split("-")),
        rows_log=round(v["rows_log"]),
        fold_log=round(v["fold"]),
        query_grinding_bits=round(v["grinding"]),
        masked=hinoki_masking_kind(v) == "zk",
        traced_prove_ms=v["traced_prove_ms"],
    )


def hinoki_variant_record(name):
    """A profile's measurements at the revision of the record."""
    return hinoki_record_of(HINOKI_VARIANTS[name])


HINOKI = dict(
    hinoki_variant_record(HINOKI_UNMASKED),
    orchard_revision="c454be8da78acf3c785109d776648f5fc2b73ec7",
    halo2_revision="65459b3133876273156cde2498b7fa0d6864b653",
    tree_levels=32,
    stage_ms=dict(
        witness=HINOKI_VARIANTS[HINOKI_UNMASKED]["witness_ms"],
        commitment=HINOKI_VARIANTS[HINOKI_UNMASKED]["commit_ms"],
        products=HINOKI_VARIANTS[HINOKI_UNMASKED]["product_sumcheck_ms"],
        lookups=HINOKI_VARIANTS[HINOKI_UNMASKED]["lookup_reduction_ms"],
        bits=HINOKI_VARIANTS[HINOKI_UNMASKED]["bit_sumcheck_ms"],
        binary=HINOKI_VARIANTS[HINOKI_UNMASKED]["binary_sumcheck_ms"],
        product_trees=HINOKI_VARIANTS[HINOKI_UNMASKED]["opening_product_reduction_ms"],
        rest=HINOKI_VARIANTS[HINOKI_UNMASKED]["opening_ms"]
        - HINOKI_VARIANTS[HINOKI_UNMASKED]["opening_product_reduction_ms"]
        - HINOKI_VARIANTS[HINOKI_UNMASKED]["opening_BEEP_opening_ms"],
        beep=HINOKI_VARIANTS[HINOKI_UNMASKED]["opening_BEEP_opening_ms"],
        beep_grinding=HINOKI_VARIANTS[HINOKI_UNMASKED]["opening_BEEP_grinding_ms"],
    ),
)
HINOKI_PROVE_S = statistics.median(HINOKI["prove_ms"]) / 1000
# The verifier's stages for the same circuit and profile, in milliseconds, timed inside the
# verifier (scripts/patches/halo2/0004-*).
HINOKI_VERIFY_STAGE_MS = dict(
    batch=HINOKI_VARIANTS[HINOKI_UNMASKED]["verify_batch_ms"],
    pallas=HINOKI_VARIANTS[HINOKI_UNMASKED]["verify_pallas_ms"],  # the checks over Pallas
    bits=HINOKI_VARIANTS[HINOKI_UNMASKED]["verify_bits_ms"],
    binary=HINOKI_VARIANTS[HINOKI_UNMASKED]["verify_binary_ms"],
    opening_weights=HINOKI_VARIANTS[HINOKI_UNMASKED]["verify_opening_weights_ms"],
    opening=HINOKI_VARIANTS[HINOKI_UNMASKED]["verify_opening_ms"],
)
# The earlier revision's, for the same circuit as it then was (scripts/patches/halo2/0003-*).
HINOKI_EARLIER_VERIFY_STAGE_MS = dict(
    batch=3.48,  # the transcript, and the weights that batch the equations
    products=0.02,  # the products' sum-check, replayed
    lookups=0.07,
    project=11.79,  # the products' forms and the lookups, as claims on slots
    bits=17.63,  # the bit sum-check, replayed, and the batched weights at its point
    binary=74.91,  # the binary relation, its gates projected onto the witness
    opening_weights=3.31,  # the rows' and columns' weights, and their digits
    opening=18.28,  # the lift's GKR and BEEP
)
# The profiles that are configurations of the family. With masking and without, each profile
# whose product of a proof's time and its size is within HINOKI_PROFILE_THRESHOLD of the least
# of its kind is one, in the order of that product.
HINOKI_PROFILE_THRESHOLD = 1.15


def hinoki_profile_product(name):
    """The product of a proof's time and its size at a profile of the measured circuit."""
    v = HINOKI_VARIANTS[name]
    return v["prove_ms"] * v["proof_bytes"]


def hinoki_profiles(masked):
    """The measured profiles with masking or without, least product first."""
    kind = "zk" if masked else "none"
    return sorted(
        (n for n, v in HINOKI_VARIANTS.items() if hinoki_masking_kind(v) == kind),
        key=hinoki_profile_product,
    )


HINOKI_HYBRID_PROFILES = {
    HINOKI_HYBRID: "the binary witness in its own columns",
    HINOKI_HYBRID_JOINED: "the binary witness in the arithmetic opening",
}
HINOKI_HYBRID_CONTROLS = (HINOKI_UNMASKED, HINOKI_MASKED)
# The hybrid's arithmetic opening covers this many of the grid's columns where the binary
# witness has its own, by the benchmark's own line for the measured circuit.
HINOKI_HYBRID_ARITHMETIC_COLUMNS = 44
assert set(HINOKI_HYBRID_VARIANTS) == set(HINOKI_HYBRID_PROFILES) | set(HINOKI_HYBRID_CONTROLS)


def hinoki_hybrid_product(name):
    v = HINOKI_HYBRID_VARIANTS[name]
    return v["prove_ms"] * v["proof_bytes"]


# The masked profiles that are configurations are those within the threshold of the least
# product over both provers, and the unmasked ones those within it of the least unmasked.
_least_masked = min(
    [hinoki_hybrid_product(n) for n in HINOKI_HYBRID_PROFILES]
    + [hinoki_profile_product(n) for n in hinoki_profiles(True)]
)
HINOKI_PLOTTED_PROFILES = {
    False: [
        n
        for n in hinoki_profiles(False)
        if hinoki_profile_product(n)
        <= HINOKI_PROFILE_THRESHOLD * hinoki_profile_product(hinoki_profiles(False)[0])
    ],
    True: [
        n
        for n in hinoki_profiles(True)
        if hinoki_profile_product(n) <= HINOKI_PROFILE_THRESHOLD * _least_masked
    ],
}
HINOKI_PLOTTED_HYBRID = [
    n
    for n in sorted(HINOKI_HYBRID_PROFILES, key=hinoki_hybrid_product)
    if hinoki_hybrid_product(n) <= HINOKI_PROFILE_THRESHOLD * _least_masked
]
# The hybrid's two profiles and the record's prover with no masking, each at four rates of the
# first code, 1/16 to 1/128, with the rest of the profile as the benchmark's own
# (estimates/hinoki-rates.tsv, by scripts/hinoki-variants.sh at the hybrid's revisions with
# their patches). The prototype's policy takes no rate of the first code outside that range.
# The hybrid with its own binary columns at the two rates above its own, 1/16 and 1/32, is a
# configuration of the family as well where its product is within the threshold (the user).
with (HERE / "estimates" / "hinoki-rates.tsv").open() as f:
    HINOKI_RATE_VARIANTS = {
        row["variant"]: {
            k: (v if k in ("variant", "ladder") else float(v) if v else None)
            for k, v in row.items()
        }
        for row in csv.DictReader(f, delimiter="\t")
    }
HINOKI_RATE_LOGS = (4, 5, 6, 7)
HINOKI_RATE_PROVERS = {
    HINOKI_HYBRID: "hybrid, the binary witness in its own columns",
    HINOKI_HYBRID_JOINED: "hybrid, the binary witness in the arithmetic opening",
    HINOKI_UNMASKED: "the record's prover, no masking",
}


def hinoki_rate_variant(prover, rate_log):
    """The sweep's row for a prover at a rate of the first code."""
    own = rate_log == 6  # the benchmark's own profile
    return HINOKI_RATE_VARIANTS[prover if own else f"{prover}-rate{2**rate_log}"]


assert all(
    hinoki_rate_variant(prover, log)["ladder"].endswith(f":{log}-8")
    for prover in HINOKI_RATE_PROVERS
    for log in HINOKI_RATE_LOGS
)
HINOKI_RATE_PROFILES = ("hybrid-rate16", "hybrid-rate32")
HINOKI_PLOTTED_RATES = [
    n
    for n in HINOKI_RATE_PROFILES
    if HINOKI_RATE_VARIANTS[n]["prove_ms"] * HINOKI_RATE_VARIANTS[n]["proof_bytes"]
    <= HINOKI_PROFILE_THRESHOLD * _least_masked
]
# The prototype's archived benchmark, replayed at the revision it names (scripts/hinoki-replay.sh):
# its Action circuit, which has no binary relation, and an earlier recovery circuit, whose
# compiled relations' counts these are. The replay's sweep proves each at several opening
# profiles, on one thread, ten traced proofs each after a warm-up, and writes the medians of
# the stages and of the proofs' parts (estimates/hinoki-profiles.tsv). At the fixtures' own
# profiles every proof's digest is the one that the prototype publishes.
HINOKI_REPLAY = dict(
    orchard_revision="5050d272bc9f7b9e6fce1c6044a7240a9c0d9444",
    halo2_revision="a88d251e60702cea456ba9baf6235a5103730753",
    circuits=dict(
        action=dict(
            witness_bits=4_159_049,
            padded_log=22,
            products=44_613,
            binary_gates=0,
            binary_bits=0,
        ),
        recovery=dict(
            witness_bits=7_834_960,
            padded_log=23,
            products=77_755,
            binary_gates=1_806_560,
            binary_bits=1_829_344,
        ),
    ),
)
with (HERE / "estimates" / "hinoki-profiles.tsv").open() as f:
    HINOKI_PROFILE_ROWS = [
        {k: (v if k == "circuit" else float(v)) for k, v in row.items()}
        for row in csv.DictReader(f, delimiter="\t")
    ]
# The BitZ proof of concept's opening of 2^23 bits in three shapes of its grid, on one thread
# (estimates/bitz-shapes.tsv, by scripts/bitz-shape.sh): the grand products are its GKR over
# the product trees, one tree for each column. The sweep above has the earlier recovery
# circuit, whose witness pads to the same length, in the same three shapes.
with (HERE / "estimates" / "bitz-shapes.tsv").open() as f:
    BITZ_SHAPE_ROWS = {
        int(row["rows_log"]): {k: float(v) for k, v in row.items()}
        for row in csv.DictReader(f, delimiter="\t")
    }
HINOKI_OPENING_DIGITS = 3  # of a row's weight over Pallas, in radix 2^86: a tree for each
HINOKI_FOLD_BYTES = 16  # a column's integer sum for one digit, in the proof
# The replay's sweep, at the earlier revisions: its rows that differ from the earlier
# record's profile in the first rate alone.
HINOKI_PROFILE = dict(fold_arity_log=4, grinding_bits=16, rows_log=17)
# What the prototype's two circuits compile to, by the Halo 2 region that each gate and lookup
# row belongs to (estimates/hinoki-census.tsv, by scripts/hinoki-census.sh): the regions of a
# kind, and the witness bits, products, and equations that compiling them added. The binary
# relation's own bits are not in it.
with (HERE / "estimates" / "hinoki-census.tsv").open() as f:
    HINOKI_CENSUS = {}
    for _r in csv.DictReader(f, delimiter="\t"):
        HINOKI_CENSUS.setdefault(_r["circuit"], {})[_r["region"]] = {
            k: int(_r[k] or 0) for k in ("regions", "bits", "products", "equations")
        }
# The measured circuit's binary relation, by the census's parts of it.
HINOKI["binary_bits"] = sum(
    r["bits"] for k, r in HINOKI_CENSUS["joinsplit"].items() if k.startswith("binary relation: ")
)
HINOKI["binary_gates"] = HINOKI["binary_bits"]
# The prototype's commitment tree with each of two hashes, at a later revision than the
# configurations': BLAKE3 keyed by level, which is the prototype's own, and BLAKE2s-256 with a
# hash's level and position in its personalization. The counts are of what the binary circuit
# takes, by the prototype's own builder (estimates/hinoki-blake2s-counts.tsv, by
# scripts/hinoki-blake2s-count.sh): nothing in them is scaled from one hash to the other. The
# rows are the prototype's benchmark at several budgets of word additions
# (estimates/hinoki-tree-hash.tsv, by scripts/hinoki-tree-hash.sh).
HINOKI_TREE_HASH_REVISIONS = dict(
    orchard_revision="2755aa152c4930c91cc45cf9908ed1c2ecf109b9",
    halo2_revision="af667e2583f4f417a15e3ed21a284a131f9f2f2d",
)
with (HERE / "estimates" / "hinoki-blake2s-counts.tsv").open() as f:
    HINOKI_HASH_COUNTS = {
        (_r["circuit"], _r["folded"] == "true", _r["word additions"]): {
            k: int(_r[k]) for k in ("slots", "inputs", "gates", "products", "additions")
        }
        for _r in csv.DictReader(f, delimiter="\t")
    }
with (HERE / "estimates" / "hinoki-tree-hash.tsv").open() as f:
    HINOKI_TREE_HASH_ROWS = list(csv.DictReader(f, delimiter="\t"))
# The count reproduces the census: the prototype's two paths at its own budget.
assert (
    HINOKI_HASH_COUNTS["two paths of BLAKE3, keyed by level", True, "3900"]["slots"]
    == HINOKI_CENSUS["joinsplit"]["binary relation: BLAKE3 path of 32 levels"]["bits"]
)
# Hinoki in the Zakura repository (zakura-core/common), where the prototype has moved, with the
# patches of scripts/patches/zakura/. What each size of statement occupies in the opening's
# layouts, for two hashes and two depths of the join-split's tree, is
# estimates/zakura-sizes.tsv, and the most occupied words that each opening profile accepts is
# estimates/zakura-policy-map.tsv (both by scripts/zakura-sizes.sh). The benchmarks are
# estimates/zakura-bench.tsv, estimates/zakura-ijs-with-bonsai-lite-bench.tsv, and
# estimates/zakura-layout-bench.tsv (by scripts/zakura-bench.sh). There are two statements:
#   - `plain` is the IronwoodJoinSplit, which its spending key authorizes. The benchmarks'
#     tables call it `join-split`.
#   - `ijs-with-bonsai-lite` is the IronwoodJoinSplit with Bonsai Lite auth, which either its
#     spending key or a Bonsai Lite signature authorizes. The repository calls it its payment
#     statement.
ZAKURA_REVISION = "46bd38c7a3b3514ad378da983b10225801c3d321"
ZAKURA_PAD_WORDS = 3072
ZAKURA_VARIANTS = (("blake2s", 32), ("blake2s", 30), ("blake3", 32), ("blake3", 30))
# Each statement's own opening profile: the plain one's, and the same with a second fold of 16
# for the one with Bonsai Lite auth. Then two others: with a first rate of 1/128 as well, and
# with 24 bits of query grinding as well.
ZAKURA_PROFILE = {"plain": "6-8~14-10,3,18", "ijs-with-bonsai-lite": "6-8~14-10,4,18"}
ZAKURA_OTHER_PROFILES = ("7-8~14-10,4,18", "7-8~14-10,4,24")
ZAKURA_BENCH_STATEMENT = {"join-split": "plain", "ijs-with-bonsai-lite": "ijs-with-bonsai-lite"}
with (HERE / "estimates" / "zakura-policy-map.tsv").open() as f:
    ZAKURA_POLICY_MAP = {
        (int(_r["packed_log"]), _r["profile"]): dict(
            domain=int(_r["domain_words"]),
            accepted=int(_r["accepted_words"]),
            views=int(_r["views"]),
        )
        for _r in csv.DictReader(f, delimiter="\t")
    }
ZAKURA_SIZES = {}
ZAKURA_REFUSED = []  # the key and the reason of each run that was not accepted
with (HERE / "estimates" / "zakura-sizes.tsv").open() as f:
    for _r in csv.DictReader(f, delimiter="\t"):
        _key = (_r["statement"], _r["hash"], int(_r["levels"]), _r["profile"], int(_r["notes"]))
        if _r["accepted"] != "yes":
            # After `rows`, which is too few rows on the Halo 2 side, the next size was tried.
            assert _r["reason"] in ("rows", "policy", "domain"), (_key, _r["reason"])
            ZAKURA_REFUSED.append((_key, _r["reason"]))
            continue
        assert _key not in ZAKURA_SIZES, _key
        ZAKURA_SIZES[_key] = {
            k: int(_r[k]) for k in ("packed_log", "data_words", "views", "proof_bytes")
        }
assert {_key[0] for _key in ZAKURA_SIZES} == set(ZAKURA_PROFILE)
for _key, _row in ZAKURA_SIZES.items():
    # A layout is the least power of two that holds the occupied words and the pad words.
    assert (
        1 << (_row["packed_log"] - 1)
        < _row["data_words"] + ZAKURA_PAD_WORDS
        <= 1 << _row["packed_log"]
    ), _key
    # What the prover accepted is within what the map says that its profile accepts.
    assert _row["data_words"] <= ZAKURA_POLICY_MAP[_row["packed_log"], _key[3]]["accepted"], _key
    assert _row["views"] <= ZAKURA_PAD_WORDS, _key


def zakura_largest(statement, hash_name, levels, packed_log, profile=None):
    """The largest size of a statement that was accepted into a layout, with its row, or None.
    The size above it was tried too, and went to a larger layout or was refused. The profile
    is the statement's own unless one is given."""
    profile = profile or ZAKURA_PROFILE[statement]
    fits = [
        (notes, row)
        for (s, h, lv, p, notes), row in ZAKURA_SIZES.items()
        if (s, h, lv, p) == (statement, hash_name, levels, profile)
        and row["packed_log"] == packed_log
    ]
    return max(fits, key=lambda fit: fit[0]) if fits else None


def zakura_bench(name):
    """A table of benchmarks at each statement's own profile and layout."""
    with (HERE / "estimates" / name).open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert all(_r["profile"] == "own" for _r in rows), name
    table = {(_r["statement"], int(_r["notes"]), _r["hash"], int(_r["levels"])): _r for _r in rows}
    assert len(table) == len(rows), name
    return table


def zakura_layout_bench(name):
    """The table of statements at least layouts, by statement, second fold, and the layout's
    logarithm. A profile's second field is the logarithm of its second fold."""
    table = {}
    with (HERE / "estimates" / name).open() as f:
        for _r in csv.DictReader(f, delimiter="\t"):
            profile = _r["profile"]
            if profile == "own":
                profile = ZAKURA_PROFILE[ZAKURA_BENCH_STATEMENT[_r["statement"]]]
            fold = 1 << int(profile.split(",")[1])
            key = (_r["statement"], fold, int(_r["packed_words"]).bit_length() - 1)
            assert key not in table, key
            assert (int(_r["notes"]), _r["hash"], int(_r["levels"])) == (2, "blake2s", 32), key
            table[key] = _r
    return table


ZAKURA_BENCH = zakura_bench("zakura-bench.tsv")
ZAKURA_IJS_WITH_BONSAI_LITE_BENCH = zakura_bench("zakura-ijs-with-bonsai-lite-bench.tsv")
ZAKURA_LAYOUT_BENCH = zakura_layout_bench("zakura-layout-bench.tsv")


def zakura_synthesis(name):
    """The table of synthesis apart from proving (scripts/zakura-bench.sh, the set `synthesis`),
    by statement and notes. It is of the repository's own hash and depth."""
    with (HERE / "estimates" / name).open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert all((_r["hash"], _r["levels"]) == ("blake2s", "32") for _r in rows), name
    table = {(_r["statement"], int(_r["notes"])): _r for _r in rows}
    assert len(table) == len(rows), name
    return table


ZAKURA_SYNTHESIS = zakura_synthesis("zakura-synthesis.tsv")
# The statements that Hinoki's configurations on the frontier are of, by application: the
# benchmark's statement, its notes, the table that has its time, and its name in a label. They
# are the statements that are timed with BLAKE2s and 32 levels (the user, 2026-12-31). A
# join-split's time is of the rounds that timed the two kinds side by side.
ZAKURA_PLOTTED = {
    "ironwood_joinsplit": ("join-split", 2, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH),
    "ironwood_joinsplit_5x5": ("join-split", 5, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH),
    "ironwood_joinsplit_7x7": ("join-split", 7, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH),
    "ijs_with_bonsai_lite": ("ijs-with-bonsai-lite", 2, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH),
    "ijs_with_bonsai_lite_5x5": ("ijs-with-bonsai-lite", 5, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH),
    "ijs_with_bonsai_lite_7x7": ("ijs-with-bonsai-lite", 7, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH),
    "orchard_recovery": ("orchard-recovery", 2, ZAKURA_BENCH),
    "sapling_recovery": ("sapling-recovery", 2, ZAKURA_BENCH),
}
ZAKURA_PLOTTED_NAMES = {
    "join-split": "the IronwoodJoinSplit of {} notes",
    "ijs-with-bonsai-lite": "the IronwoodJoinSplit with Bonsai Lite auth of {} notes",
    "orchard-recovery": "OrchardRecovery",
    "sapling-recovery": "SaplingRecovery",
}


def zakura_plotted_record(app):
    """A plotted statement as it was measured, with times in milliseconds. `prove_ms` is the
    proof without its synthesis: the benchmark times the two together, and synthesis is timed
    apart in traced runs of its own."""
    statement, notes, table = ZAKURA_PLOTTED[app]
    row = table[statement, notes, "blake2s", 32]
    synthesis = float(ZAKURA_SYNTHESIS[statement, notes]["synthesis_mean_ms"])
    return {
        "name": ZAKURA_PLOTTED_NAMES[statement].format(notes),
        "join_split": statement in ZAKURA_BENCH_STATEMENT,
        "packed_log": int(row["packed_words"]).bit_length() - 1,
        "synthesis_ms": synthesis,
        "prove_ms": float(row["prove_mean_ms"]) - synthesis,
        "verify_ms": float(row["verify_mean_ms"]),
        "proof_bytes": int(row["proof_bytes_median"]),
    }


# A statement's relation by kind (scripts/zakura-sizes.sh relation), for the statements that the
# benchmarks time with BLAKE2s and 32 levels: the witness's bits, the products of its equations
# over Pallas, and the binary relation's bits, with what the opening's policy has for it.
ZAKURA_FIRST_FOLD = 16
ZAKURA_RELATION = {}
with (HERE / "estimates" / "zakura-relation-counts.tsv").open() as f:
    for _r in csv.DictReader(f, delimiter="\t"):
        assert (_r["hash"], _r["levels"]) == ("blake2s", "32"), _r
        ZAKURA_RELATION[_r["statement"], int(_r["notes"])] = {
            k: int(v) for k, v in _r.items() if k not in ("hash", "levels", "statement", "notes")
        }
for (_statement, _notes), _row in ZAKURA_RELATION.items():
    _row["second_fold"], _rest = divmod(_row["final_lanes"], ZAKURA_FIRST_FOLD)
    assert _rest == 0, (_statement, _notes)
    if _statement in ZAKURA_PROFILE:
        # The same statement as the table of sizes has, under its own profile.
        _sized = ZAKURA_SIZES[_statement, "blake2s", 32, ZAKURA_PROFILE[_statement], _notes]
        assert (_row["packed_log"], _row["data_words"]) == (
            _sized["packed_log"],
            _sized["data_words"],
        ), (_statement, _notes)
        assert _row["second_fold"] == 1 << int(ZAKURA_PROFILE[_statement].split(",")[1])


# What the regions of each name add to a statement's relation (scripts/zakura-sizes.sh
# census-table), with rows in brackets for the lookups and for what is written after the
# gates. A statement's rows sum to its relation's counts.
ZAKURA_CENSUS = {}
with (HERE / "estimates" / "zakura-census.tsv").open() as f:
    for _r in csv.DictReader(f, delimiter="\t"):
        assert (_r["hash"], _r["levels"]) == ("blake2s", "32"), _r
        ZAKURA_CENSUS.setdefault((_r["statement"], int(_r["notes"])), {})[_r["region"]] = {
            k: int(_r[k]) for k in ("regions", "bits", "products", "equations")
        }
assert set(ZAKURA_CENSUS) == set(ZAKURA_RELATION)
for _key, _regions in ZAKURA_CENSUS.items():
    for _k in ("bits", "products", "equations"):
        assert sum(r[_k] for r in _regions.values()) == ZAKURA_RELATION[_key][_k], (_key, _k)


def least_squares(rows, values):
    """The coefficients that fit `values` to `rows` with the least sum of squared errors, by
    the normal equations, which are solved by elimination with pivoting."""
    n = len(rows[0])
    a = [
        [sum(r[i] * r[j] for r in rows) for j in range(n)]
        + [sum(r[i] * v for r, v in zip(rows, values))]
        for i in range(n)
    ]
    for i in range(n):
        pivot = max(range(i, n), key=lambda k: abs(a[k][i]))
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(i + 1, n):
            factor = a[k][i] / a[i][i]
            a[k] = [x - factor * y for x, y in zip(a[k], a[i])]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (a[i][n] - sum(a[i][j] * x[j] for j in range(i + 1, n))) / a[i][i]
    return x


# A proof's time at the head is fitted by a constant, the binary relation's bits, the products
# over Pallas, and the layout's words, at a rate for each second fold. The columns are in
# millions of bits, millions of products, and thousands of words, so that the fit's
# coefficients are milliseconds for those. `other_bits` adds a column for the witness's bits
# outside the binary relation, to show that it does not belong.
def zakura_time_columns(counts, layout_words, fold, other_bits=False):
    return (
        1.0,
        counts["binary_bits"] / 1e6,
        counts["products"] / 1e6,
        layout_words / 1e3 if fold == 8 else 0.0,
        layout_words / 1e3 if fold == 16 else 0.0,
        *((counts["binary_start"] / 1e6,) if other_bits else ()),
    )


def zakura_time_points():
    """Every time measured with BLAKE2s and 32 levels: a label, the statement's counts, its
    layout's words, its second fold, and the mean time in milliseconds."""
    points = []
    for table in (ZAKURA_BENCH, ZAKURA_IJS_WITH_BONSAI_LITE_BENCH):
        for (statement, notes, hash_name, levels), row in table.items():
            if (hash_name, levels) != ("blake2s", 32):
                continue
            counts = ZAKURA_RELATION[ZAKURA_BENCH_STATEMENT.get(statement, statement), notes]
            assert int(row["packed_words"]) == 1 << counts["packed_log"], (statement, notes)
            points.append(
                (
                    (statement, notes),
                    counts,
                    int(row["packed_words"]),
                    counts["second_fold"],
                    float(row["prove_mean_ms"]),
                )
            )
    for (statement, fold, k), row in ZAKURA_LAYOUT_BENCH.items():
        counts = ZAKURA_RELATION[ZAKURA_BENCH_STATEMENT[statement], 2]
        points.append(((statement, 2), counts, 1 << k, fold, float(row["prove_mean_ms"])))
    return points


ZAKURA_TIME_POINTS = zakura_time_points()
ZAKURA_TIME_FIT = least_squares(
    [zakura_time_columns(c, w, f) for _, c, w, f, _ in ZAKURA_TIME_POINTS],
    [ms for *_, ms in ZAKURA_TIME_POINTS],
)
assert all(rate > 0 for rate in ZAKURA_TIME_FIT), ZAKURA_TIME_FIT
ZAKURA_TIME_FIT_WITH_OTHER_BITS = least_squares(
    [zakura_time_columns(c, w, f, other_bits=True) for _, c, w, f, _ in ZAKURA_TIME_POINTS],
    [ms for *_, ms in ZAKURA_TIME_POINTS],
)
ZAKURA_TIME_TOLERANCE = 0.05


def zakura_estimate_ms(counts, layout_words, fold):
    """A proof's time by the fit, in milliseconds, synthesis and proof together."""
    return sum(
        rate * column
        for rate, column in zip(ZAKURA_TIME_FIT, zakura_time_columns(counts, layout_words, fold))
    )


def zakura_time_residuals():
    """Each measured time's estimate over it, less one, by the point's statement."""
    residuals = {}
    for key, counts, layout_words, fold, ms in ZAKURA_TIME_POINTS:
        residuals.setdefault(key, []).append(
            zakura_estimate_ms(counts, layout_words, fold) / ms - 1
        )
    return residuals


def zakura_join_split_counts(statement, notes):
    """A join-split's counts at a number of notes between those that were counted, which are
    linear in the notes: the line through the counts at 2 and at 5 notes."""
    low, high = ZAKURA_RELATION[statement, 2], ZAKURA_RELATION[statement, 5]
    return {k: low[k] + (high[k] - low[k]) * (notes - 2) // 3 for k in ("binary_bits", "products")}


BLAKE2B_BLOCK_BYTES = 128
HINOKI_RATE_ROWS = [
    r for r in HINOKI_PROFILE_ROWS if all(r[k] == v for k, v in HINOKI_PROFILE.items())
]


def hinoki_codeword_bits(record):
    """The bits of the codeword that a record's witness is committed in."""
    rate_log = record["rate_logs"][0] if "rate_logs" in record else record["first_rate_log"]
    return 2 ** (record["padded_log"] + rate_log)


def hinoki_row_record(row):
    """A sweep row with its circuit's counts."""
    return {**HINOKI_REPLAY["circuits"][row["circuit"]], **row}


def hinoki_parts(record, rates=None):
    """A traced proof's time in milliseconds by what it follows: the witness's bits (the bit
    sum-check, and the opening but for its grinding), the products over Pallas, the codeword
    (the commitment), the profile (the grinding, a random search), the binary relation's
    gates, and its bits (what a proof takes beyond its timed stages, mostly the packing of the
    witness, which the Action circuit has next to none of). Measured, from the measured
    circuit's stages or a sweep row's, or estimated by `rates` from the record's counts."""
    if rates is not None:
        return dict(
            bits=rates["bit_ns"] * record["witness_bits"] / 1e6,
            products=rates["product_ns"] * record["products"] / 1e6,
            codeword=rates["codeword_ns"] * hinoki_codeword_bits(record) / 1e6,
            profile=rates["profile_ms"],
            binary=rates["binary_gate_ns"] * record["binary_gates"] / 1e6,
            packing=rates["binary_bit_ns"] * record["binary_bits"] / 1e6,
        )
    if "stage_ms" in record:
        stages = record["stage_ms"]
        timed = sum(ms for stage, ms in stages.items() if stage not in ("witness", "beep_grinding"))
        opening = stages["product_trees"] + stages["rest"] + stages["beep"]
        return dict(
            bits=stages["bits"] + opening - stages["beep_grinding"],
            products=stages["products"],
            codeword=stages["commitment"],
            profile=stages["beep_grinding"] + stages["lookups"],
            binary=stages["binary"],
            packing=record["traced_prove_ms"] - timed,
        )
    timed = sum(
        record[k]
        for k in (
            "commit_ms",
            "product_sumcheck_ms",
            "bit_sumcheck_ms",
            "binary_sumcheck_ms",
            "opening_ms",
        )
    )
    return dict(
        bits=record["bit_sumcheck_ms"] + record["opening_ms"] - record["beep_grinding_ms"],
        products=record["product_sumcheck_ms"],
        codeword=record["commit_ms"],
        profile=record["beep_grinding_ms"],
        binary=record["binary_sumcheck_ms"],
        packing=record["prove_ms"] - timed,
    )


def hinoki_rates(record):
    """The rates that one traced measurement gives. The grinding has no rate: it is taken as it
    is, for the measurement's profile."""
    parts = hinoki_parts(record)
    return dict(
        bit_ns=parts["bits"] / record["witness_bits"] * 1e6,
        product_ns=parts["products"] / record["products"] * 1e6,
        codeword_ns=parts["codeword"] / hinoki_codeword_bits(record) * 1e6,
        profile_ms=parts["profile"],
        binary_gate_ns=parts["binary"] / record["binary_gates"] * 1e6,
        binary_bit_ns=parts["packing"] / record["binary_bits"] * 1e6,
    )


# The rates are the measured IronwoodJoinSplit's alone, at the model's revision. The benchmark
# there does not print the binary relation's gates, so a gate is a bit of the relation, and the
# two rates that follow the relation are both for a bit. The earlier record's rates are for the
# replay's check alone.
HINOKI_RATES = hinoki_rates(HINOKI)
HINOKI_EARLIER_RATES = hinoki_rates(HINOKI_EARLIER)


def hinoki_estimate_ms(witness_bits, products, binary_gates, binary_bits, codeword_log=None):
    """A traced Hinoki proof's time on one thread for a circuit of these counts, in
    milliseconds, at the measured circuit's opening profile; its codeword is of
    2^codeword_log bits, the measured circuit's where none is given."""
    counts = dict(
        witness_bits=witness_bits,
        products=products,
        binary_gates=binary_gates,
        binary_bits=binary_bits,
        padded_log=codeword_log if codeword_log is not None else HINOKI["padded_log"],
        rate_logs=(0,) if codeword_log is not None else HINOKI["rate_logs"],
    )
    return sum(hinoki_parts(counts, HINOKI_RATES).values())


# ---- Hinoki on circuits that it has not been run on ---------------------------------------
# A circuit is an inventory of gadgets, and the census gives what each gadget compiles to in
# the prototype: witness bits outside the binary relation, products, and bits of the binary
# relation. A circuit with curve arithmetic is priced as the prototype builds the
# IronwoodJoinSplit: fixed-base multiplications in windows of four bits with incomplete
# additions but for the last, variable-base ones as Orchard's, and Sinsemilla with incomplete
# additions. What the gadgets do not cover, range checks and reductions and the like, is taken
# from the IronwoodJoinSplit for each note that a circuit handles.
HINOKI_WINDOW_BITS = 4
HINOKI_DESIGNS = {
    "built": "a circuit as the prototype builds them",
    "hashes": "a circuit of hashes in the binary relation",
}


def hinoki_inventory(app):
    """An application's gadgets, by count, and the notes that it handles."""
    if app == "ironwood_joinsplit":
        part = IRONWOOD_JOINSPLIT
        # every level of each input's path, hashed
        blake3 = IRONWOOD_JOINSPLIT_INPUTS * (IRONWOOD_JOINSPLIT_TREE_HEIGHT + 1)
        notes = IRONWOOD_JOINSPLIT_INPUTS + IRONWOOD_JOINSPLIT_OUTPUTS
    else:
        assert app == "recovery", app
        part = RECOVERY
        blake3 = part[Op.BLAKE3] + RECOVERY_PATH_HASHES  # H^qk, and the path with no cap
        notes = 1
    return (
        dict(
            fixed_base_full=part[Op.FIXED_BASE],
            variable_base=part[Op.VARIABLE_BASE],
            sinsemilla_chunk=part[Op.CHUNK],
            poseidon=part[Op.POSEIDON_PALLAS],
            blake2b=part[Op.BLAKE2B],
            blake3=blake3,
        ),
        notes,
    )


def hinoki_gadget_costs():
    """What each gadget compiles to in the prototype, by the census of the IronwoodJoinSplit:
    (witness bits outside the binary relation, products, bits of the binary relation)."""
    js = HINOKI_CENSUS["joinsplit"]

    def each(region, count=None):
        r = js[region]
        count = r["regions"] if count is None else count
        return r["bits"] / count, r["products"] / count

    def plus(*terms):
        return tuple(sum(n * cost[i] for n, cost in terms) for i in (0, 1))

    windows = ceil_div(BITS_PER_VALUE, HINOKI_WINDOW_BITS)
    chunks = js["Sinsemilla symbol"]["regions"]
    curve = dict(
        # a window's selection each, and an addition between each two: the last is complete
        fixed_base_full=plus(
            (windows, each("select fixed-base window")),
            (windows - 2, each("incomplete fixed-base addition")),
            (1, each("complete point addition")),
        ),
        variable_base=plus((1, each("variable-base scalar mul")), (1, each("overflow check"))),
        # a hash's additions are one region, so they are shared over the circuit's chunks
        sinsemilla_chunk=plus(
            (1, each("Sinsemilla symbol")), (1, each("Sinsemilla additions", chunks))
        ),
    )
    binary = {
        k.removeprefix("binary relation: "): v
        for k, v in js.items()
        if k.startswith("binary relation: ")
    }
    blake2b = [v for k, v in binary.items() if k.startswith("BLAKE2b of")]
    blake2b_compressions = hinoki_inventory("ironwood_joinsplit")[0]["blake2b"]
    (path,) = [v for k, v in binary.items() if k.startswith("BLAKE3 path")]
    cells = js["ZIP 2005 BLAKE2b"]["bits"] + js["ZIP 32 internal rivk"]["bits"]
    return {
        **{name: (*cost, 0) for name, cost in curve.items()},
        "poseidon": (*each("permute state"), 0),
        "blake2b": (
            cells / blake2b_compressions,
            0,
            sum(v["bits"] for v in blake2b) / blake2b_compressions,
        ),
        "blake3": (0, 0, path["bits"] / path["regions"] / (HINOKI["tree_levels"] + 1)),
    }


def hinoki_counts(app, rest=None):
    """An application's witness bits outside the binary relation, products, and bits of the
    binary relation, by its inventory; `rest` is what each note adds beside its gadgets."""
    inventory, notes = hinoki_inventory(app)
    costs = hinoki_gadget_costs()
    rest = HINOKI_REST if rest is None else rest
    return tuple(
        sum(n * costs[g][i] for g, n in inventory.items()) + (notes * rest[i] if i < 2 else 0)
        for i in (0, 1, 2)
    )


# What the IronwoodJoinSplit has beside its gadgets, for each of its notes: the census's
# totals less its inventory.
HINOKI_REST = tuple(
    (HINOKI_CENSUS["joinsplit"]["(total)"][k] - gadgets) / hinoki_inventory("ironwood_joinsplit")[1]
    for k, gadgets in zip(("bits", "products"), hinoki_counts("ironwood_joinsplit", rest=(0, 0)))
)
# A proof's growth with its witness's length at one profile, in bytes a doubling: the opening
# and the arithmetic reduction of the replayed recovery circuit over the Action circuit's, at
# the replay's revision.
HINOKI_DOUBLING_BYTES = statistics.mean(
    sum(
        next(
            r[k] * sign
            for r in HINOKI_RATE_ROWS
            if r["circuit"] == circuit and r["first_rate_log"] == e
        )
        for circuit, sign in (("recovery", 1), ("action", -1))
        for k in ("opening_bytes", "reduction_bytes")
    )
    for e in sorted({r["first_rate_log"] for r in HINOKI_RATE_ROWS if r["circuit"] == "recovery"})
)
# A verifier's time on another circuit, from a measured circuit's stages: the opening's
# verification as it is, since the grid's rows set it; the bit sum-check's replay by the
# padded witness; the batching and the checks over Pallas by the products; and the binary
# relation by its gates, which at the model's revision are its bits. The two replayed
# circuits check the rule, with the earlier record's stages.
HINOKI_VERIFY_PRODUCT_STAGES = ("batch", "products", "lookups", "project", "pallas")


def hinoki_verify_ms(products, binary_gates, padded_log, stages=None, record=None):
    stages = HINOKI_VERIFY_STAGE_MS if stages is None else stages
    record = HINOKI if record is None else record
    by_products = sum(ms for k, ms in stages.items() if k in HINOKI_VERIFY_PRODUCT_STAGES)
    return (
        stages["opening_weights"]
        + stages["opening"]
        + stages["bits"] * 2 ** (padded_log - record["padded_log"])
        + by_products / record["products"] * products
        + stages["binary"] / record["binary_gates"] * binary_gates
    )


# A circuit of hashes alone is priced by the AND gates of its Boolean circuit, which the model
# counts for every hash: the bits that the prototype's binary relation takes for each AND gate,
# by the two hashes that it builds. Such a circuit is priced where its witness pads to a
# length within HINOKI_PRICED_PADDED_LOGS, which is from half the measured circuit's length to
# four times it; the others extrapolate the rates, and a circuit beyond the range has no
# estimate.
HINOKI_AND_BITS = {
    name: hinoki_gadget_costs()[name][2] / ands
    for name, ands in (("blake3", BLAKE3_ANDS), ("blake2b", BLAKE2B_ANDS))
}
HINOKI_PRICED_PADDED_LOGS = range(21, 25)


def hinoki_hash_applications():
    """The applications that are hashes alone and one node, with their AND gates."""
    return {
        app: units[HashPolicy.BLAKE3]
        for app, mults in APPLICATION_MULTS.items()
        if not mults
        for units in [APPLICATIONS[app][Arithmetization.BOOLEAN]]
        if not isinstance(units[HashPolicy.BLAKE3], (list, tuple))
    }


def hinoki_application(app, design):
    """An estimate of Hinoki on an application built to a design: its counts, its proof's
    time on one thread untraced, its proof's size, and its verifier's time."""
    if design == "hashes":
        ands = hinoki_hash_applications()[app]
        bits, products = 0, 0
        binary_bits = ands * statistics.mean(HINOKI_AND_BITS.values())
    else:
        assert design == "built", design
        bits, products, binary_bits = hinoki_counts(app)
    witness = bits + binary_bits
    padded_log = math.ceil(math.log2(witness))
    gates = binary_bits  # a gate of the binary relation is a bit of it, at this revision
    traced = hinoki_estimate_ms(
        witness, products, gates, binary_bits, codeword_log=padded_log + HINOKI["rate_logs"][0]
    )
    return dict(
        witness_bits=witness,
        padded_log=padded_log,
        products=products,
        binary_bits=binary_bits,
        prove_ms=traced * HINOKI_PROVE_S * 1000 / HINOKI["traced_prove_ms"],
        proof_bytes=HINOKI["proof_bytes"]
        + (padded_log - HINOKI["padded_log"]) * HINOKI_DOUBLING_BYTES,
        verify_ms=hinoki_verify_ms(products, gates, padded_log),
    )


# The estimates that the page shows. The IronwoodJoinSplit is the measured configuration, so
# it has no estimated one: its estimate would be the measurement.
HINOKI_ESTIMATED_APPS = ("ironwood_joinsplit", "recovery")
HINOKI_ESTIMATES = {
    (app, "built"): hinoki_application(app, "built")
    for app in HINOKI_ESTIMATED_APPS
    if app != "ironwood_joinsplit"
} | {
    (app, "hashes"): estimate
    for app in hinoki_hash_applications()
    for estimate in [hinoki_application(app, "hashes")]
    if estimate["padded_log"] in HINOKI_PRICED_PADDED_LOGS
}
HINOKI_APP_TITLES = {
    "ironwood_joinsplit": "The IronwoodJoinSplit",
    "recovery": "A recovery transaction of one input",
    "bonsai": "A Bonsai verifier",
    "bonsai_blake3": "A Bonsai verifier with BLAKE3 for BLAKE2s",
    "bonsai_lite": "A Bonsai Lite verifier",
    "leansphincs_blake3": "A leanSPHINCS verifier with BLAKE3",
    "leansphincs_blake2s": "A leanSPHINCS verifier with BLAKE2s",
    "leansphincs_keccak": "A leanSPHINCS verifier with SHA-3",
    "zoodles_merkle_preimage": "Zoodles with Merkle paths, by preimage",
    "zoodles_merkle_bonsai": "Zoodles with Merkle paths, by Bonsai",
    "zoodles_merkle_leansphincs_blake3": "Zoodles with Merkle paths, by leanSPHINCS (BLAKE3)",
    "zoodles_merkle_leansphincs_blake2s": "Zoodles with Merkle paths, by leanSPHINCS (BLAKE2s)",
    "zoodles_merkle_leansphincs_keccak": "Zoodles with Merkle paths, by leanSPHINCS (SHA-3)",
}


# ---- Tanuki: Kishu's arithmetization over Hinoki's commitment --------------------------------
# A design that has not been built. Its variables are slots, as Hinoki's are: intervals of a
# committed string of bits, of whatever width a value needs, so no range check is proved and
# nothing is cut into digits of a fixed size. Its constraints are of degree two over the 64-bit
# field's quadratic extension, as Kishu's are, with a Pallas value entering by limbs or by its
# residue (the fingerprint route). A slot of up to 63 bits is its integer exactly in that
# field; a wider one is a residue. The commitment and the opening are Hinoki's, and the exponent
# lift carries a claim over the extension, two coordinates of 64 bits, where Hinoki's carries a
# Pallas element in three digits. Every part of its price is taken from somewhere else, which
# is the reason that its configurations rank as estimated:
#   - the product trees: the hybrid prover's measured trees, which are of two digits, for each
#     column of the grid that the witness fills. They are measured masked;
#   - the bit sum-check: the Booleanity draft's measured sum-check over the 64-bit field
#     (CONSTRAINT_TERM_WORD_MULTS a bit), where Hinoki's is over Pallas;
#   - the rest of the opening, BEEP, the commitment, and the grinding: Hinoki's measured rates;
#   - the witness's bits: Kishu's digits for the circuit, read as bits. Kishu holds a value of
#     k bits as floor(k / 3) tribits and a bit for each bit left over (word_digits), so its
#     digits are k bits exactly, and the two designs count the same bits;
#   - the constraints: Kishu's own count for the circuit, less its range checks' products. A
#     slot is one variable where Kishu recomposes a value from its digits, so Tanuki's linear
#     forms have fewer coefficients and this is an upper estimate.
TANUKI_OPENING_DIGITS = 2
# The applications priced: those that Hinoki's estimates cover, and the SproutRecovery
# circuit, each from Kishu's counts for it. Tanuki's price needs nothing of an application
# but those counts, so a circuit with no estimate in Hinoki can have one here.
TANUKI_APP_TITLES = {
    "ironwood_joinsplit": HINOKI_APP_TITLES["ironwood_joinsplit"],
    **IJS_VARIANT_TITLES,
    "recovery": HINOKI_APP_TITLES["recovery"],
    "sprout_recovery": "A SproutRecovery",
    "sapling_recovery": "A SaplingRecovery",
    "orchard_recovery": "An OrchardRecovery",
    **HINOKI_APP_TITLES,
}
TANUKI_APPS = tuple(TANUKI_APP_TITLES)

# The route that Tanuki's configurations take for a Pallas multiplication: the limb route nearly
# doubles the bits, and every cost but the grinding follows the bits.
TANUKI_ROUTE = KishuMulRoute.FINGERPRINT


# Zero knowledge for Tanuki is Hinoki's compact masking, since the commitment and the opening
# are Hinoki's. It is priced from Hinoki's measured circuit at one profile with the masking and
# without: what the masking does to each part that the two profiles' traces both time. A
# masked proof's sum-checks over Pallas, its binary sum-check, and its opening but for BEEP
# are one traced stage, so they have one ratio (`rest`). Further masking optimizations could
# lower these estimates.
def hinoki_masking():
    masked, plain = HINOKI_VARIANTS[HINOKI_MASKED], HINOKI_VARIANTS[HINOKI_UNMASKED]
    beep = lambda v: v["opening_BEEP_opening_ms"] - v["opening_BEEP_grinding_ms"]
    rest_plain = (
        plain["product_sumcheck_ms"]
        + plain["lookup_reduction_ms"]
        + plain["binary_sumcheck_ms"]
        + plain["opening_ms"]
        - plain["opening_BEEP_opening_ms"]
    )
    return dict(
        commitment=masked["commit_ms"] / plain["commit_ms"],
        sumcheck=masked["bit_sumcheck_ms"] / plain["bit_sumcheck_ms"],
        beep=beep(masked) / beep(plain),
        rest=(masked["opening_ms"] - masked["opening_BEEP_opening_ms"]) / rest_plain,
        grinding_ms=masked["opening_BEEP_grinding_ms"]
        * masked["prove_ms"]
        / masked["traced_prove_ms"],
        proof_bytes=masked["proof_bytes"] - plain["proof_bytes"],
        verify_ms=masked["verify_ms"] - plain["verify_ms"],
    )


HINOKI_MASKING = hinoki_masking()


def tanuki_application(app, route, hp=HashPolicy.BLAKE3, zk=False):
    """An estimate of Tanuki on an application, with its Pallas multiplications by `route`:
    Kishu's counts, the bits that its slots take, and the time on one thread by part, in
    milliseconds; with `zk`, under Hinoki's masking."""
    arith = KISHU_ARITH[route]
    digits = APPLICATIONS[app][arith][hp]
    assert not isinstance(digits, list), app  # an application of one circuit
    tribits = PIOP_WORK[app].tribits[arith][hp]
    circuit_bits = digits + 2 * tribits
    # A circuit with Pallas multiplications by the fingerprint route also commits the route's
    # column sums for its witness, each a word, and the shared quotient.
    route_bits = (
        tanuki_fingerprint_sums(math.log2(circuit_bits)) * COLUMN_SUM_BITS + SHARED_QUOTIENT_BITS
        if APPLICATION_MULTS[app] and route == KishuMulRoute.FINGERPRINT
        else 0
    )
    bits = circuit_bits + route_bits
    padded_log = math.ceil(math.log2(bits))
    stages = HINOKI["stage_ms"]
    untraced = HINOKI_PROVE_S * 1000 / HINOKI["traced_prove_ms"]
    by_bit = lambda ms: untraced * ms * bits / HINOKI["witness_bits"]
    hybrid = HINOKI_HYBRID_VARIANTS[HINOKI_HYBRID]
    assert hybrid["rows_log"] == HINOKI["rows_log"]
    columns_filled = math.ceil(bits / 2 ** HINOKI["rows_log"])
    parts = dict(
        witness=bits * WITNESS_BIT_NS / 1e6,
        trees=hybrid["opening_product_reduction_ms"]
        * hybrid["prove_ms"]
        / hybrid["traced_prove_ms"]
        * columns_filled
        / HINOKI_HYBRID_ARITHMETIC_COLUMNS,
        bit_sumcheck=2**padded_log * SUMCHECK_BIT_NS / 1e6,
        opening=by_bit(stages["rest"] + stages["beep"] - stages["beep_grinding"]),
        commitment=untraced
        * HINOKI_RATES["codeword_ns"]
        * 2 ** (padded_log + HINOKI["rate_logs"][0])
        / 1e6,
        grinding=untraced * HINOKI_RATES["profile_ms"],
        constraints=PIOP_WORK[app].constraints[arith][hp] / WORD_MULTS_PER_MS,
    )
    masking = HINOKI_MASKING if zk else None
    if zk:
        parts = dict(
            witness=parts["witness"],
            trees=parts["trees"],  # measured masked already
            # the sum-checks' rate is measured on a masked proof
            bit_sumcheck=parts["bit_sumcheck"],
            opening=by_bit(stages["rest"]) * masking["rest"]
            + by_bit(stages["beep"] - stages["beep_grinding"]) * masking["beep"],
            commitment=parts["commitment"] * masking["commitment"],
            grinding=masking["grinding_ms"],
            constraints=parts["constraints"],
        )
    columns = 2 ** (padded_log - HINOKI["rows_log"])
    return dict(
        digits=digits,
        tribits=tribits,
        route_bits=route_bits,
        witness_bits=bits,
        padded_log=padded_log,
        parts=parts,
        prove_ms=sum(parts.values()),
        proof_bytes=HINOKI["proof_bytes"]
        + (padded_log - HINOKI["padded_log"]) * HINOKI_DOUBLING_BYTES
        - (HINOKI_OPENING_DIGITS - TANUKI_OPENING_DIGITS) * HINOKI_FOLD_BYTES * columns
        + (masking["proof_bytes"] if zk else 0),
    )


def tanuki_verify_parts(app, route, hp=HashPolicy.BLAKE3):
    """An estimate of Tanuki's verifier by part, in milliseconds. The opening is Hinoki's
    measured stage for the IronwoodJoinSplit, the part that the lift's digits set taken at two
    digits of three; it is not scaled with the witness, since the rows set it and Tanuki's
    grid has Hinoki's rows. The constraints are one pass over Kishu's coefficients for the
    circuit, at the prover's cost for a coefficient, and a field multiplication for each
    product term: a verifier that evaluates the constraints at a point itself, as Hinoki's
    does, with no commitment to them."""
    stages = HINOKI_VERIFY_STAGE_MS
    parts = dict(
        opening=stages["opening_weights"]
        + stages["opening"] * TANUKI_OPENING_DIGITS / HINOKI_OPENING_DIGITS,
        constraints=PIOP_WORK[app].verifier[KISHU_ARITH[route]][hp] / WORD_MULTS_PER_MS,
    )
    if APPLICATION_MULTS[app] and route == KishuMulRoute.FINGERPRINT:
        # the fingerprint route's row weights and its sums' combination, a multiplication
        # modulo a prime each, taken as two word multiplications
        log_len = math.log2(tanuki_application(app, route, hp)["witness_bits"])
        parts["sums"] = (
            2
            * (
                fingerprint_row_weights(log_len, COLUMN_TERMS_LOG_BITS)
                + tanuki_fingerprint_sums(log_len)
            )
            / WORD_MULTS_PER_MS
        )
    return parts


# An application with no Pallas multiplication is the same by either route, and has one entry.
# As for Hinoki, a circuit is priced where its witness pads to a length within two doublings of
# the measured circuits'.
TANUKI_ESTIMATES = {
    (app, route): estimate
    for app in TANUKI_APPS
    for route in MULT_ROUTES
    if APPLICATION_MULTS[app] or route == TANUKI_ROUTE
    for estimate in [
        dict(tanuki_application(app, route), verify_parts=tanuki_verify_parts(app, route))
    ]
    if estimate["padded_log"] in HINOKI_PRICED_PADDED_LOGS
}
# The same with zero knowledge, by the route that the configurations take. The verifier has
# what the masking adds to Hinoki's whole verification.
TANUKI_ZK_ESTIMATES = {
    app: dict(
        tanuki_application(app, TANUKI_ROUTE, zk=True),
        verify_parts=dict(
            TANUKI_ESTIMATES[app, TANUKI_ROUTE]["verify_parts"],
            masking=HINOKI_MASKING["verify_ms"],
        ),
    )
    for app, route in TANUKI_ESTIMATES
    if route == TANUKI_ROUTE
}


# The measurements behind BitZ's configurations, by profile, rate exponent, and the logarithm of the
# committed bits. Each entry is (commit ms, prove ms, the grand-product GKR's part of the prove
# ms, verify ms, non-Ligerito bytes, Ligerito bytes). They are the proof of concept's
# (albert-garreta/BitZ-PoC at 8ced3b98) on one thread of this machine, by
# scripts/bitz-st-sweep.sh.
#
# One thread means RAYON_NUM_THREADS=1. The benchmark's own --threads 1 sizes only its main
# pool, and the library keeps a second pool of every core. Four phases hop onto that pool:
# the Merkle trees, from 8 Mbytes of data; the encoder's deep pass, from 64 Mbytes; the
# opening's combine step; and the lincheck's fold. A commit measured without the variable is
# about 1.6 times too fast at the sizes here, and more at the lower rates.
#
# "udr" is the unique-decoding regime with fold grinding at 128 bits, the proof of concept's
# profile udrg:<r>:4:128. It is what the proof of concept certifies at that level.
#
# "beep" is its Johnson profile at a 128-bit target (custom:<r>:4:128), under the diagnostic
# switch of scripts/patches/bitz/. The switch drops three checks that the profile cannot meet
# in a 128-bit field:
#   - the folding-phase target, a proximity-gap term of 86 to 97 bits here, which the code
#     otherwise makes up by grinding the fold challenges;
#   - the level-0 binding target, 118.7 bits at rate 1/2; and
#   - the outer round's grinding against an out-of-domain collision bound of 95 to 100 bits.
# BEEP (ePrint 2026/2930) is what would meet them. It takes several DEEP samples before each
# fold, in place of mutual correlated agreement. With affine folding challenges its folding
# error is 2/|F| (its Theorem 5.3), which is 127 bits. Its batching error is L/|F|, about 120
# bits, which a few bits of grinding cover. The proof of concept does not implement BEEP. So these
# configurations are the profile's measured sizes and times plus BEEP's samples
# (bitz_beep_overhead). They are at the 128-bit floor alone, since the 147-bit floor would require
# excessive grinding, and is mainly a hedge against attacks on lattices.
#
# A configuration whose committed bits fall outside the measured sizes is not priced.
BITZ_MEASURED = {
    "udr": {
        1: {
            22: (0.9, 37.3, 31.5, 2.94, 20981, 174292),
            23: (1.9, 50.8, 42.7, 2.92, 29865, 204068),
            24: (3.8, 74.9, 62.7, 3.25, 30921, 226796),
            25: (8.1, 113.8, 97.4, 3.16, 47961, 255860),
            26: (16.3, 188.0, 159.4, 4.49, 49173, 295228),
            27: (32.9, 355.4, 296.5, 6.77, 50349, 324956),
            28: (67.1, 647.6, 531.7, 7.11, 83853, 358436),
            29: (137.2, 1226.1, 1041.6, 12.28, 85185, 406716),
        },
        3: {
            22: (3.5, 48.4, 35.5, 2.37, 20981, 138516),
            23: (7.4, 69.1, 41.1, 2.42, 29865, 169100),
            24: (15.2, 89.9, 64.2, 2.98, 30921, 184596),
            25: (31.7, 123.8, 96.2, 2.96, 47961, 208700),
            26: (63.2, 215.5, 164.8, 4.25, 49173, 248460),
            27: (129.5, 454.7, 299.4, 6.58, 50349, 270764),
            28: (268.3, 772.1, 531.4, 6.96, 83853, 297100),
            29: (560.1, 1672.1, 1054.1, 11.97, 85185, 344116),
        },
    },
    "beep": {
        1: {
            22: (1.1, 42.8, 35.0, 2.51, 21118, 130708),
            23: (2.0, 52.8, 41.5, 2.28, 29770, 153356),
            24: (3.9, 84.3, 67.3, 2.60, 30914, 169260),
            25: (8.2, 115.1, 95.5, 2.81, 48170, 185420),
            26: (16.5, 195.2, 163.7, 3.77, 49150, 209092),
            27: (32.9, 349.3, 294.5, 6.17, 50414, 226308),
            28: (67.8, 621.1, 527.4, 6.71, 84134, 243300),
        },
        2: {
            22: (1.8, 41.3, 33.0, 2.21, 21118, 85844),
            23: (3.8, 48.0, 40.3, 2.08, 29770, 102444),
            24: (7.6, 86.0, 69.1, 2.45, 30914, 113836),
            25: (15.8, 121.8, 97.4, 2.56, 48170, 123276),
            26: (32.3, 194.0, 160.2, 3.58, 49150, 141388),
            27: (64.4, 358.5, 295.0, 5.83, 50414, 152876),
            28: (135.0, 654.8, 532.1, 6.49, 84134, 164620),
        },
        3: {
            22: (3.6, 46.2, 33.9, 2.15, 21118, 69788),
            23: (7.5, 53.6, 41.3, 1.99, 29770, 85244),
            24: (15.1, 87.2, 67.8, 2.47, 30914, 91740),
            25: (31.3, 116.1, 92.7, 2.47, 48170, 99516),
            26: (63.3, 202.7, 161.9, 3.64, 49150, 116524),
            27: (129.3, 371.8, 295.5, 5.77, 50414, 124908),
            28: (267.6, 668.4, 530.0, 6.53, 84134, 133356),
        },
        4: {
            22: (7.2, 38.3, 30.9, 2.18, 21118, 61676),
            23: (14.9, 54.3, 39.9, 1.93, 29770, 74844),
            24: (30.1, 78.7, 62.5, 2.54, 30914, 81308),
            25: (61.7, 130.0, 99.4, 2.51, 48170, 87164),
            26: (126.3, 213.5, 162.5, 3.44, 49150, 102324),
            27: (259.8, 395.2, 297.6, 5.78, 50414, 108340),
            28: (542.5, 716.3, 528.8, 6.38, 84134, 116596),
        },
        5: {
            22: (14.1, 48.6, 34.1, 2.15, 21118, 56260),
            23: (29.4, 58.0, 41.9, 2.02, 29770, 69724),
            24: (59.7, 90.5, 63.6, 2.24, 30914, 74556),
            25: (123.4, 145.4, 100.9, 2.41, 48170, 80316),
            26: (253.3, 233.9, 160.2, 3.47, 49150, 94684),
            27: (529.3, 447.1, 298.2, 5.74, 50414, 100316),
            28: (1095.7, 815.9, 533.9, 6.20, 84134, 107292),
        },
        6: {
            22: (28.5, 52.2, 35.8, 1.98, 21118, 53220),
            23: (58.2, 61.6, 39.4, 1.82, 29770, 65252),
            24: (120.7, 103.8, 65.2, 2.19, 30914, 69412),
            25: (247.5, 166.4, 100.4, 2.34, 48170, 75524),
            26: (510.2, 294.0, 167.7, 3.44, 49150, 89684),
            27: (1075.1, 540.7, 298.4, 5.65, 50414, 94708),
            28: (2217.2, 1019.3, 541.3, 6.22, 84134, 100180),
        },
    },
}
BITZ_MEASURED_FLOOR = 128
# Queries a level by its rate exponent, from the profiles' resolved configurations at 128
# bits. Under unique decoding a query is worth under one bit. Under the Johnson bound it is
# worth half of log2(1/rate) bits, and each level also grinds 16 bits on its queries.
BITZ_QUERIES = {
    "udr": {1: 309, 2: 190, 3: 156, 4: 143, 5: 136, 6: 132, 7: 130, 8: 129},
    "beep": {1: 244, 2: 119, 3: 79, 4: 60, 5: 48, 6: 41, 7: 35, 8: 32, 9: 29, 10: 27},
}
BITZ_INITIAL_K = 4  # the first level folds 2^4 interleaved rows
BITZ_RECURSIVE_K = 3  # each later level 2^3
BITZ_FINAL_LOG = 5  # the final block's variables, at most
BITZ_ELEMENT_BYTES = BITZ_FIELD_BITS // 8
BITZ_PROFILE_LABEL = {"udr": "unique decoding", "beep": "Johnson bound with BEEP (derived)"}


def bitz_levels(profile, log_bits, r):
    """Ligerito's levels for a witness of 2^log_bits bits packed in 128-bit elements, from a
    first level at rate 2^-r: (log2 message columns, log2 interleaved rows, rate exponent), by
    the proof of concept's two ladders. The unique-decoding one stops at a final block of
    exactly BITZ_FINAL_LOG variables; the Johnson one folds BITZ_RECURSIVE_K at every level."""
    run = math.ceil(log_bits) - 7 - BITZ_INITIAL_K
    levels = [(run, BITZ_INITIAL_K, r)]
    while run > BITZ_FINAL_LOG:
        k = min(BITZ_RECURSIVE_K, run - BITZ_FINAL_LOG) if profile == "udr" else BITZ_RECURSIVE_K
        r += 1
        run -= k
        levels.append((run, k, r))
    return levels


def bitz_level_hashes(profile, log_bits, r, floor):
    """The verifier's hashes at each level: for each query, the opened column's elements at
    BLAKE3's block and its path, unpruned; the queries scale with the floor."""
    return [
        ceil_div(BITZ_QUERIES[profile][e] * floor, BITZ_MEASURED_FLOOR)
        * (2**k * BITZ_ELEMENT_BYTES / BLAKE3_BLOCK + cols + e)
        for cols, k, e in bitz_levels(profile, log_bits, r)
    ]


def bitz_queries(profile, log_bits, r, floor):
    return sum(
        ceil_div(BITZ_QUERIES[profile][e] * floor, BITZ_MEASURED_FLOOR)
        for _, _, e in bitz_levels(profile, log_bits, r)
    )


def bitz_beep_overhead(log_bits, r):
    """What BEEP adds to the measured Johnson profile: (proof bytes, prover ms). Each fold, one
    per halving, sends the two halves' evaluations at BEEP_SAMPLES points, and computing them
    costs a multiplication an element a sample, over folds whose sizes halve."""
    folds = sum(k for _, k, _ in bitz_levels("beep", log_bits, r))
    mults = 2 * BEEP_SAMPLES * 2 ** (log_bits - 7)
    return folds * 2 * BEEP_SAMPLES * BITZ_ELEMENT_BYTES, mults * GF128_MEASURED_NS / 1e6


def bitz_measured(profile, r, log_bits):
    """The profile's measurement at the rate, interpolated in the bits' logarithm between the
    two measured sizes around it; None outside the measured sizes."""
    table = BITZ_MEASURED[profile][r]
    lo, hi = math.floor(log_bits), math.ceil(log_bits)
    if lo not in table or hi not in table:
        return None
    t = log_bits - lo
    return [a + t * (b - a) for a, b in zip(table[lo], table[hi])]


# Zero knowledge for BitZ is derived, since its paper offers succinctness only: Ligero's random
# row per Ligerito level, whose symbol appears in every opened column, so that the columns
# reveal nothing; and a Libra-style mask polynomial per sum-check (Flock's zero-check and
# lincheck, Zinc+'s PIOP, and each layer of the GKR), a sum of univariates of degree three in
# each variable, committed as extra rows of the same Ligerito matrix under those random rows
# and opened with the witness, so that each sum-check runs over the masked polynomial. The
# masks are 4 × (3 log N + log N (log N + 1) / 2) field elements for a witness of N bits,
# 1,600 at 2^25, under a percent of the step, charged in the fold once per transaction; the
# random rows cost 16 bytes per opened column, in the decider's proof under ARC with its three
# first-round trees and nothing under recursion; the masks' claimed sums and evaluations are a
# few hundred bytes. Zook-style spot-checked mask oracles would cost about 100 KB here, one
# oracle per sum-check round over the GKR's 325 rounds, so they are not used. Whether ARC's
# accumulation preserves zero knowledge is not examined, as for the other hash-based configurations.
BITZ_ZK_ELEM = (
    16  # a field element of 𝔽₂^128: a random row's symbol in an opened column, a mask's coefficient
)
BITZ_ZK_SUMCHECKS = 3  # the zero-check, the lincheck and Zinc+'s PIOP, each over log N variables; the GKR adds a layer per variable


def bitz_mask_elements(log_bits):
    n = math.ceil(log_bits)
    return ZOOK_MASK_COEFFS * (BITZ_ZK_SUMCHECKS * n + n * (n + 1) / 2)


def bitz_native_extra(bits, inv, verifier_hashes):
    """(prover's, verifier's) word multiplications that BitZ's own hashing adds under another
    hash than BLAKE3. Its measured times are with BLAKE3, and do not have the hashing apart.
    So under BLAKE2s each compression is charged the difference of the two native costs, which
    is an ESTIMATE, until BitZ is measured with BLAKE2s. The prover's compressions are those
    of the commitment's tree: the codeword of `bits` bits over the rate, in leaves of 256
    bytes, four compressions a leaf and one for its node. The verifier's are its paths'."""
    extra = boolean_native() - BLAKE3_NATIVE
    return bits * inv * 5 / 2048 * extra, verifier_hashes * extra


def bitz_alone(rate, step_rank, floor, zk, profile):
    """A step proved alone, with no merge in its witness: the measurement at the step's own
    bits, whose prover's time includes the opening; a stand-alone proof, with no decider's
    trees, and its verifier; None each where the step's bits are outside the measured sizes."""
    r = int(rate.split("/")[1]).bit_length() - 1
    alone = bitz_measured(profile, r, step_rank)
    if alone is None:
        return dict.fromkeys(
            ("nopcd_step", "nopcd_fold", "nopcd_bytes", "nopcd_verify", "nopcd_label")
        )
    commit_ms, prove_ms, _, verify_ms, nonlig, lig = alone
    scale = floor / BITZ_MEASURED_FLOOR
    deep_bytes, deep_ms = bitz_beep_overhead(step_rank, r) if profile == "beep" else (0, 0)
    extra_prover, extra_verify = bitz_native_extra(
        2**step_rank, int(rate.split("/")[1]), sum(bitz_level_hashes(profile, step_rank, r, floor))
    )
    prover = (commit_ms + prove_ms + deep_ms) * (1 + BITZ_PIOP["prover"]) * WORD_MULTS_PER_MS
    prover += extra_prover
    zk_bytes_ = (
        bitz_queries(profile, step_rank, r, floor) * BITZ_ZK_ELEM
        + 3 * (BITZ_ZK_SUMCHECKS + 1) * BITZ_ZK_ELEM
        if zk
        else 0
    )
    return dict(
        nopcd_step=round(prover),
        nopcd_fold=round(prover * bitz_mask_elements(step_rank) * 128 / 2**step_rank) if zk else 0,
        nopcd_bytes=round(
            nonlig + lig * scale + deep_bytes + BITZ_PIOP["bytes"] + zk_bytes_ + 32 + 4
        ),
        nopcd_verify=round(
            (verify_ms * scale + BITZ_PIOP["verify_ms"]) * WORD_MULTS_PER_MS + extra_verify
        ),
        nopcd_label=f"step rank {step_rank}, rate {rate}, {BITZ_PROFILE_LABEL[profile]}, one proof of 2^{step_rank} bits"
        + (", ZK, derived" if zk else "")
        + boolean_label()
        + floor_label(floor),
    )


def bitz_point(mode, rate, step_rank, floor, grind=None, zk=False, profile="udr"):
    app_bits = (
        2**step_rank
    )  # the step's application witness: 2^(step rank) committed bits, as a step commits 2^(step rank) coefficients elsewhere
    inv = int(rate.split("/")[1])
    r = inv.bit_length() - 1
    beep = profile == "beep"
    bits = app_bits + 2**25
    hashes = 0
    for _ in range(40):
        if mode == "rec":
            log_now = math.log2(bits)
            hashes = 2 * sum(bitz_level_hashes(profile, log_now, r, floor))
            if beep:
                hashes += 2 * bitz_beep_overhead(log_now, r)[0] / BLAKE3_BLOCK
        else:
            depth = math.log2(bits / 128 * inv) + 1
            hashes = 2 * arc_openings(rate, floor, grind or 0) * depth + (2 if grind else 0)
        verifier = 2 * bitz_piop_verifier_mults(math.log2(bits)) * BITZ_FIELD_BITS
        new = app_bits + hashes * boolean_block() + verifier
        if abs(new - bits) < 1:
            break
        bits = new
    log_bits = math.log2(bits)
    measured = bitz_measured(profile, r, log_bits)
    nopcd = bitz_alone(rate, step_rank, floor, zk, profile)
    if measured is None:
        # The merge's bits are outside the measured sizes. Where the step alone is within
        # them, the configuration exists for a proof with no proof-carrying data alone
        # (nopcd_only), under the family that has no ARC, with the stand-alone proof's figures.
        if mode != "rec" or nopcd["nopcd_step"] is None:
            return None
        return dict(
            **nopcd,
            nopcd_only=True,
            frontier=False,  # it is in no frontier of the model's own
            family=Family.BITZ_REC,
            hashes=BOOLEAN_POLICY,
            profile=profile,
            pq=True,
            step_rank=step_rank,
            E=None,
            binders=None,
            floor=floor,
            grind=grind,
            groups=2,
            packing=None,
            circuits=None,
            change="design",
            zk=zk,
            rate=rate,
            bytes=nopcd["nopcd_bytes"],
            memory=nopcd["nopcd_bytes"],
            prover=nopcd["nopcd_step"],
            step_prover=nopcd["nopcd_step"],
            fold=nopcd["nopcd_fold"],
            accumulation=ARC_ATOMS,
            gates=0,
            verify=nopcd["nopcd_verify"],
            folded=2,
            label=nopcd["nopcd_label"],
        )
    commit_ms, prove_ms, _, verify_ms, nonlig, lig = measured
    scale = floor / BITZ_MEASURED_FLOOR  # the Ligerito bytes and the verifier, as queries do
    deep_bytes, deep_ms = bitz_beep_overhead(log_bits, r) if beep else (0, 0)
    prover_ms = (commit_ms + prove_ms + deep_ms) * (1 + BITZ_PIOP["prover"])
    # the decider's extra first-round trees, on the Ligerito part and, as a bound, on the whole verifier
    level_hashes = bitz_level_hashes(profile, log_bits, r, floor)
    extra = (ARC_DECIDER_TREES - 1) * level_hashes[0] / sum(level_hashes) if mode == "arc" else 0
    proof = nonlig + (lig * scale + deep_bytes) * (1 + extra) + BITZ_PIOP["bytes"]
    verify_ms = verify_ms * scale * (1 + extra)
    extra_prover, extra_verify = bitz_native_extra(bits, inv, sum(level_hashes))
    prover = (
        prover_ms * WORD_MULTS_PER_MS + extra_prover + grind_prover(boolean_native(), grind or 0)
    )
    # The zero-knowledge configurations: the random rows' symbols and the masks' values in the
    # decider's proof under ARC; the masks' share of the witness in the fold, once per transaction.
    zk_bytes_ = (
        (
            bitz_queries(profile, log_bits, r, floor) * BITZ_ZK_ELEM * (1 + extra)
            + 3 * (BITZ_ZK_SUMCHECKS + 1) * BITZ_ZK_ELEM
        )
        if zk and mode == "arc"
        else 0
    )
    fold = round(prover * bitz_mask_elements(log_bits) * 128 / bits) if zk else 0
    return dict(
        **nopcd,
        family=Family.BITZ_REC if mode == "rec" else Family.BITZ_ARC,
        hashes=BOOLEAN_POLICY,
        profile=profile,
        pq=True,
        step_rank=step_rank,
        E=None,
        binders=None,
        floor=floor,
        grind=grind,
        groups=2,
        packing=None,
        circuits=None,
        change="design",
        zk=zk,
        rate=rate,
        bytes=round(proof + zk_bytes_ + 2 * 32 + (10 * 32 if mode == "arc" else 0) + 4),
        # Under ARC the packed codeword and its tree of 256-byte leaves; under recursion the previous proof.
        memory=round(bits * inv * 5 / 32)
        if mode == "arc"
        else round(proof + zk_bytes_ + 2 * 32 + 4),
        prover=round(prover),
        step_prover=round(app_bits * (prover_ms * WORD_MULTS_PER_MS + extra_prover) / bits),
        fold=fold,
        accumulation=ARC_ATOMS,
        gates=round(hashes * boolean_block() + verifier),
        verify=round((verify_ms + BITZ_PIOP["verify_ms"]) * WORD_MULTS_PER_MS + extra_verify),
        folded=2,
        label=f"step rank {step_rank}, rate {rate}, {BITZ_PROFILE_LABEL[profile]}, {round(hashes):,} hashes/merge, 2^{log_bits:.1f} bits"
        + (", ZK, derived" if zk else "")
        + boolean_label()
        + floor_label(floor),
    )


for hp in BOOLEAN_POLICIES:
    with boolean_hash(hp):
        for mode in ("arc", "rec"):
            for grind in GRINDS if mode == "arc" else (None,):
                shapes = [
                    ("udr", floor, rate) for floor in LOWER_FLOORS for rate in ("1/2", "1/8")
                ] + [("beep", BITZ_MEASURED_FLOOR, rate) for rate in RATES]
                for profile, floor, rate in shapes:
                    for zk in (False, True):
                        for step_rank in BITZ_STEP_RANKS:
                            point = bitz_point(mode, rate, step_rank, floor, grind, zk, profile)
                            if point is not None:
                                points.append(point)

# Kishu, a bit-decomposed witness over Akita (an internal research draft of 2026-09-23 on
# Booleanity checking via structured modular projections, provisional): the application's
# values are committed one bit per digit over Akita's 64-bit modulus. The claims are in the
# 64-bit field itself, Akita's native profile, and a Pasta value is held as
# digits, its arithmetic a relation over them. So there is no decoupled commitment, and
# the soundness obligations are Akita's own plus the Booleanity check's (the soundness note).
# BitZ's exponent-lift GKR is not needed: Booleanity of the committed table is certified over
# the prime field by the conventional weighted sum-check, or by one unweighted quadratic
# identity plus an integer norm bound, which a structured random projection supplies by
# revealing 160 coordinates. The
# draft's single-thread measurements at 2^27 bits over 2^64 - 59 on an M4 Max: the projection
# prover 113 ms, the optimized conventional Booleanity sumcheck 438 ms; verifiers 0.85 and
# 0.023 ms; reduction payloads 2,592 and 1,744 bytes; no commitment opening or hiding. Per
# bit that is 2.5 and 9.8 word multiplications. A step commits 2^(step rank) digits, one bit each. The merge is Akita's, costed in digits
# as the recovery circuit is in recovery_cost. Its arithmetic is over the 64-bit field F_q and
# its quadratic extension E, the PIOP's own field. As in BitZ, the constraint PIOP runs over
# the ring itself, and only the final linear claim is proved on the bits. So a multiplication
# there is one constraint, with no bit decomposition and no quotient. But every wire of the
# constraint system is committed as its bits, 64 digits for an F_q value and 128 for an E
# value. So a bit
# gate is one digit, a BLAKE3 compression of the transcript is 15,072 digits and the images'
# reductions one per bit; the sum-check's arithmetic is 400 multiplications in E, each
# circuit's claim four and the Booleanity sum-check's verifier about 3,000, at 128 digits each.
# The transcript's elements and the claims are E values of 16 bytes (CLAIM_BYTES[LatticeVariant.KISHU]),
# and the Booleanity sum-check's own transcript is absorbed with them. A prover-supplied word
# is not checked to be canonical (the comment above absorb_digits says why).
# Under the Poseidon option the transcript is hashed by Poseidon over F_q at width 12 and rate
# 8, eight 8-byte words a permutation, with the x^3 S-box, a permutation of F_q since 3 does
# not divide q - 1. Its round numbers are R_F = 8 and R_P = 42 at 128 bits with the security
# margin, from the official round-number script (calc_round_numbers.py, as for the study's
# Goldilocks and 65-bit configurations): 138 S-boxes of two multiplications, 276 a permutation, each
# a 64-digit wire. On
# committed digits that is about a sixth more than BLAKE3 per absorbed byte. But a permutation
# is 276 constraints where a BLAKE3 compression is 7,904 (BLAKE3_PIOP), and the digit
# measure charges no constraints. Too close to call: both policies stay as variants of Kishu,
# the BLAKE3 configurations under either option and the Poseidon configurations under the
# arithmetic-hash option, and the frontier decides. The projection verifier scans 3.1 million
# sampled coefficients, a digit each, so
# under recursion the sum-check form is the usable one and the projection form is shown for its
# prover. Each coefficient the merge scans is a committed digit, about 26 word
# multiplications for the accumulation prover. The projection saves the prover 7.3 word
# multiplications per bit. It is therefore ahead only where a step commits about 3.6 bits per
# coefficient: 2^(step rank) ≳ 3.6 V − 4.6 V_s − H, with V_s the sum-check verifier's digits and H
# the rest of the merge. That is step rank 23 at the draft's geometry. Separately, step ranks of 21 and
# up are too slow for a Zcash transaction, which puts the frontier's Kishu configurations at 19 and
# 20, where the sum-check form wins. The geometry cannot move this much. The widths are set by
# the error target, and the first layer's coefficients times its retained prefix entries is
# the invariant (g c_1)^2 n, which makes a smaller description cost prover memory. One digit
# per coefficient is generous besides: the circuit must also regenerate each coefficient and
# apply it to an extension-field accumulator, of the order of a hundred digits. The
# frontier's Kishu configurations thus take the sum-check form, whose soundness is the ordinary
# sum-check's; the projection's certificate is not on Kishu's path. Revealing the
# projection gives no zero knowledge, and the draft's certificates are conditional and not
# yet formalized.
# The error of the projection's lower-tail certificate, as bits: 2^-136, conditional on
# CertifiedJL's estimates (kishu-soundness.md, Theorem B′).
PROJECTION_ERROR_BITS = 136
# Akita's target for every Fiat-Shamir query: it grinds a proof of work before a challenge
# whose error, a loss factor over the challenge set's size, would exceed 2^-128, with the least
# bits that bring it within (TRANSCRIPT_SECURITY_BITS and grind_bits_for_loss in its
# akita-params crate, at the pinned revision). The 147-bit and 170-bit patches leave the target
# at 128. So at the 128- and 147-bit floors the transcript's soundness is 128 bits, and the
# 147-bit floor is the lattice assumption's alone. At the 170-bit floor the model enlarges the
# checking field instead (LEVEL3_CLAIM_BYTES), which needs no grinding.
TRANSCRIPT_SECURITY_BITS = 128
BOOL_CHECK = {  # (word multiplications per bit, payload bytes, verifier ms, merge multiplications, merge bit gates)
    "projection": (113 / 2**27 * WORD_MULTS_PER_MS, 2592, 0.85, 0, 3_109_760),
    "sumcheck": (437.7 / 2**27 * WORD_MULTS_PER_MS, 1744, 0.023, 3000, 0),
}
assert abs(RANGE_PRODUCT_WORD_MULTS - BOOL_CHECK["sumcheck"][0]) < 1e-9
BIT_GATE_PIOP = (1, 3, 0)
PIOP_ROUND_ELEMENTS = 4  # degree three with the eq weights
PIOP_ROUND_MULTS = 4


def piop_rounds(entries):
    return math.ceil(math.log2(entries)) + 1


def frontend_merge(
    K, circuits, step_rank, hp, bool_mults, bool_bits, bool_bytes, zk=False, fold=True
):
    """Kishu's merge of one step: its digits and the word multiplications of its own constraint
    PIOP. A merge is two things. The first is the succinct part of the verifier of the step
    that it takes in: that step's commitment images, its claim, its constraint PIOP's
    transcript, and its Booleanity check's transcript are absorbed, and the two verifiers'
    arithmetic is run. The second is the accumulation verifier, which checks the fold of that
    step's claim into the accumulator: the fold's sum-check elements are absorbed, with the
    zk-layer merge's 18 more under zero knowledge, its arithmetic is run, and the images of
    the two things folded are reduced. A merge that takes in a first step has no accumulator
    to fold with, since the first step's claim is carried on as it is; `fold` false leaves
    the second part out."""
    rounds = piop_rounds(circuits * 2**step_rank)
    claim = claim_bytes(LatticeVariant.KISHU, hp)
    absorbed = (
        (
            akita_absorbed_bytes(LatticeVariant.KISHU, K, circuits, zk, hp)
            if fold
            else circuits * claim + K * image_bytes(hp)
        )
        + bool_bytes
        + rounds * PIOP_ROUND_ELEMENTS * claim
    )
    folded_images = 2 * K if fold else 0
    mults = (
        (SUMCHECK_GATES if fold else 0)
        + CLAIM_GATES * circuits
        + bool_mults
        + rounds * PIOP_ROUND_MULTS
    )
    digits = (
        absorb_digits(absorbed, hp, whole=True)
        + folded_images * fold_gates_per_image(hp)
        + mults * e_mult_digits(hp)
        + bool_bits
    )
    piop = piop_sum(
        (1, absorb_piop(absorbed, hp, whole=True)),
        (folded_images * fold_gates_per_image(hp), BIT_GATE_PIOP),
        (mults, e_mult_piop(hp)),
        (bool_bits, BIT_GATE_PIOP),
    )
    return digits, piop_word_mults(piop)


def frontend_merge_digits(K, circuits, step_rank, hp, bool_mults, bool_bits, bool_bytes, zk=False):
    return frontend_merge(K, circuits, step_rank, hp, bool_mults, bool_bits, bool_bytes, zk)[0]


def kishu_step_overhead_digits(log_len, hp):
    """Digits a step of 2^log_len digits, the whole step and not one circuit of it, adds by
    either route: its PIOP transcript over the 64-bit field, absorbed and verified in the
    merge above."""
    rounds = piop_rounds(2**log_len)
    transcript = rounds * PIOP_ROUND_ELEMENTS * claim_bytes(LatticeVariant.KISHU, hp)
    return absorb_digits(transcript, hp) + rounds * PIOP_ROUND_MULTS * e_mult_digits(hp)


def kishu_fingerprint_step_extra_digits(log_len, hp):
    """The fingerprint route's digits on a step of 2^log_len digits that has multiplications:
    the column sums of its instances, the merge's multiplications for the grid's weights, and
    the instances' transcripts absorbed and verified in
    the merge above. A step of hashes alone runs no instance and pays nothing, so the routes
    tie there."""
    rounds = piop_rounds(2**log_len)
    transcripts = FINGERPRINT_INSTANCES * rounds * PIOP_ROUND_ELEMENTS * FINGERPRINT_PRIME_BYTES
    return (
        kishu_fingerprint_step_digits(log_len, hp)
        + absorb_digits(transcripts, hp)
        + (
            FINGERPRINT_INSTANCES * rounds * PIOP_ROUND_MULTS
            + kishu_fingerprint_step_merge_mults(log_len, hp)
        )
        * e_mult_digits(hp)
    )


# The step lengths offered, in digits: eight to each doubling, those at which the application's
# room, the step less its merge and its own transcript's digits, is a share of the step within
# KISHU_APPLICATION_SHARE. The lower end leaves out steps that are nearly all merge. The
# transaction measure takes the least work over them.
KISHU_STEP_MULTIPLES = tuple(1 + k / 8 for k in range(8))
KISHU_STEP_RANKS = range(19, 26)
KISHU_STEP_LENGTHS = tuple(round(k * 2**r) for r in KISHU_STEP_RANKS for k in KISHU_STEP_MULTIPLES)
# The step lengths of the circuits page's table of a step's costs.
STEP_TABLE_LENGTHS = tuple(round(k * 2**r) for r in KISHU_STEP_RANKS for k in (1, 1.5))
KISHU_APPLICATION_SHARE = (1 / 16, 1)
# A bare leaf, handed over without a fuse, is a step with no merge in it: the application's
# digits alone. Its length is taken as the least power of two that holds the hardware wallet's
# statement, the one application handed over so (LEAF_HANDOFF; define_figures checks the fit).
KISHU_LEAF_DIGITS = 2**15


def step_label(length):
    """A step's length as a multiple of a power of two, as the configurations' labels write it."""
    r = math.floor(math.log2(length))
    k = length / 2**r
    return f"2^{r}" if k == 1 else f"{k:g} × 2^{r}"


def step_text(length):
    """A step's length in binary scientific notation, a mantissa in [1, 2) to three significant
    figures times a power of two, for a length that is not one of the configurations' labelled
    ones."""
    r = math.floor(math.log2(length))
    k = round(length / 2**r, 2)
    if k == 2:
        r, k = r + 1, 1
    return f"2^{r}" if k == 1 else f"{k:g} × 2^{r}"


def handoff_merge_digits(K, circuits, hp):
    """Kishu's handoff merge under the note's §5.8 deferral (handoff_merge_gates for the lattice
    configurations): its digits and its PIOP's word multiplications, for the mask's K images and
    claim evaluations absorbed, the images' reductions, and the claims' fold."""
    absorbed = K * image_bytes(hp) + circuits * claim_bytes(LatticeVariant.KISHU, hp)
    mults = CLAIM_GATES * circuits
    digits = (
        absorb_digits(absorbed, hp, whole=True)
        + K * fold_gates_per_image(hp)
        + mults * e_mult_digits(hp)
    )
    piop = piop_sum(
        (1, absorb_piop(absorbed, hp, whole=True)),
        (K * fold_gates_per_image(hp), BIT_GATE_PIOP),
        (mults, e_mult_piop(hp)),
    )
    return digits, piop_word_mults(piop)


# A Kishu step is a slot of some circuits of 2^(step rank) digits that the merge and the application
# share: the merge's digits and the step's own transcript digits take the first part, and the
# application's nodes fill the rest, as many as fit. The step has the circuits of
# frontend_circuits, the least that keep STEP_HEADROOM circuits for the application, so that
# the step rank sets the capacity and the merge's slack adds to it; the transaction measure packs
# the application into that capacity, and the frontier chooses the step rank per application. The
# padding is charged as it costs: the application's digits are committed and range-checked at
# their own number (unit_cost per digit), since a zero digit costs the Ajtai hash and the range
# sum-check nothing, while the fold's sum-checks and the mask run over the whole slot, the
# accumulator's length (accumulator_coefficients: circuits × 2^(step rank) and the stages' values).


# Zero knowledge for Kishu is Akita's, as the lattice configurations have it: the masked rank on
# every step's digits, the zk-layer merge's 18 more atoms, and the user's masking fold at the
# handoff, whose rejection sampling runs over the accumulator's digits. The projection form
# reveals coordinates and has no zero-knowledge configurations.
def kishu_costs(
    K,
    circuits,
    step_rank,
    hp,
    check,
    floor,
    zk,
    route,
    alpha=MASK_ALPHA,
    sample=MASK_SAMPLE_WORD_MULTS,
    alone=False,
):
    """A Kishu configuration's work, and the parts of its masking fold. With `alone` the step
    may be too short to hold a merge beside an application: such a configuration is for one
    proof with no proof-carrying data, and its step has no room as a step with a merge. The merge's commitments, its
    own digits and the step's transcript digits, are the prover measure; with its constraint PIOP
    and the fold's sum-checks over the slot they are the accumulation prover. The application's
    digits are charged per digit (unit_cost), and the step's capacity for them is step_units,
    less the fingerprint route's digits on a step with multiplications (step_units_mults, None
    where those leave no room); the application's constraint PIOP itself is per application,
    DATA.piop. The fold is the
    expected rejection-sampling attempts, each a commitment of a mask of the accumulator's
    digits under the masked matrix and as many Gaussian samples, plus the handoff's merge;
    `fold_leaf` masks one circuit's 2^(step rank) digits instead, for a bare leaf handed over without
    a fuse (LEAF_HANDOFF). `alpha` and `sample` stand in for the mask's Gaussian width and the
    sampler's cost, for the page's sweep of the two."""
    bool_per_bit, bool_bytes, _, bool_mults, bool_bits = BOOL_CHECK[check]
    in_field = sumcheck_factor(
        LatticeVariant.KISHU, hp
    )  # the sum-checks at the configuration's checking field
    bool_per_bit *= in_field
    digits, merge_piop = frontend_merge(
        K, circuits, step_rank, hp, bool_mults, bool_bits, bool_bytes, zk
    )
    merge_piop *= in_field
    first_digits, first_piop = frontend_merge(
        K, circuits, step_rank, hp, bool_mults, bool_bits, bool_bytes, zk, fold=False
    )
    first_piop *= in_field
    accumulator = accumulator_coefficients(LatticeVariant.KISHU, step_rank, circuits)
    log_n = math.log2(accumulator)  # the bounds' N: this configuration's accumulator in digits
    bits = DIGIT_MAX[LatticeVariant.KISHU]
    per_digit = (
        ajtai_per_coefficient(LatticeVariant.PASTA_Q64, zk, floor, alpha, log_n, bits)
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    masked_digit = (
        ajtai_per_coefficient(LatticeVariant.PASTA_Q64, True, floor, alpha, log_n, bits, mask=True)
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    # A bare leaf's mask has the leaf's own σ and bound.
    leaf_masked_digit = (
        ajtai_per_coefficient(
            LatticeVariant.PASTA_Q64,
            True,
            floor,
            alpha,
            math.log2(KISHU_LEAF_DIGITS),
            bits,
            mask=True,
        )
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    per_step_digit = per_digit + bool_per_bit + WITNESS_DIGIT_WORD_MULTS
    step_log = step_rank + math.log2(circuits)  # the whole step's length, for its own transcript
    overhead = kishu_step_overhead_digits(step_log, hp)
    capacity = math.floor(circuits * 2**step_rank - digits - overhead)
    assert capacity > 0 or alone, (step_rank, circuits, digits, overhead)
    # A step with no room for an application beside its merge is a step of no chain: its room is
    # None, and it serves one proof with no proof-carrying data alone.
    chained = capacity > 0 and not alone
    capacity = max(capacity, 0)
    route_extra = (
        kishu_fingerprint_step_extra_digits(step_log, hp)
        if route == KishuMulRoute.FINGERPRINT
        else 0
    )
    commitments = (digits + overhead) * per_step_digit
    attempts = mask_attempts(alpha, log_n) if zk else 0
    handoff_digits, handoff_piop = handoff_merge_digits(K, circuits, hp)
    handoff = handoff_digits * per_step_digit + handoff_piop * in_field
    parts = dict(
        sampling=attempts * accumulator * sample,
        masks=attempts * accumulator * masked_digit,
        merge=handoff if zk else 0,
    )
    acc_rate = in_field * accumulation_sumchecks(
        LatticeVariant.PASTA_Q64, 1, digits=1, word_mults=WORD_MULTS[LatticeVariant.PASTA_Q64]
    )
    fields = dict(
        prover=round(commitments),
        accumulation_prover=round(commitments + merge_piop + acc_rate * accumulator),
        # The same with the fold's sum-checks over the merge's own digits alone, for a step
        # whose application pays for the digits it uses (tx_work), and the rate a digit.
        accumulation_own=round(commitments + merge_piop + acc_rate * (accumulator - capacity)),
        sumcheck_rate=acc_rate,
        # The merge of a first step: no fold, so no sum-checks of the fold either, and the
        # step that holds it has the fold's digits as room.
        accumulation_first=round((first_digits + overhead) * per_step_digit + first_piop),
        second_extra=math.floor(digits - first_digits),
        # A step with no merge in it, a leaf, has the merge's digits as room too.
        leaf_units=math.floor(capacity + digits) if chained else None,
        leaf_units_mults=(
            math.floor(capacity + digits - route_extra)
            if chained and capacity + digits > route_extra
            else None
        ),
        step_prover=round(capacity * per_step_digit),
        unit_cost=per_step_digit,
        opening=opening_work(LatticeVariant.KISHU, accumulator, floor, zk, alpha),
        step_units=capacity if chained else None,
        step_units_mults=(
            math.floor(capacity - route_extra) if chained and capacity > route_extra else None
        ),
        route_step=(
            round(
                route_extra * per_step_digit
                + kishu_fingerprint_step_range_mults(step_log, hp)
                + piop_word_mults(
                    piop_sum((kishu_fingerprint_step_merge_mults(step_log, hp), e_mult_piop(hp)))
                )
            )
            if route == KishuMulRoute.FINGERPRINT
            else 0
        ),
        # A proof with no proof-carrying data has no merge above it, so its step holds no
        # merge and neither its own transcript's digits nor the fingerprint route's, which
        # are absorbed and verified in that merge. The whole step is the application's room,
        # less the route's column sums where the application has multiplications.
        nopcd_units=math.floor(circuits * 2**step_rank),
        nopcd_units_mults=math.floor(
            circuits * 2**step_rank
            - (
                kishu_fingerprint_proof_digits(step_log)
                if route == KishuMulRoute.FINGERPRINT
                else 0
            )
        ),
        nopcd_route_step=(
            round(
                kishu_fingerprint_proof_digits(step_log) * per_step_digit
                + kishu_fingerprint_proof_range_mults(step_log)
            )
            if route == KishuMulRoute.FINGERPRINT
            else 0
        ),
        fold=round(sum(parts.values())),
        fold_leaf=round(
            attempts * KISHU_LEAF_DIGITS * (sample + leaf_masked_digit) + parts["merge"]
        ),
        gates=round(digits),
    )
    return fields, parts


for (check, (_, bool_bytes, bool_verify_ms, bool_mults, bool_bits)), hp in itertools.product(
    BOOL_CHECK.items(), (*HASH_POLICIES, *LEVEL3_POLICIES)
):
    K = STAGES + 1
    for floor in FLOORS:
        if hp not in floor_policies(floor):
            continue
        # The projection's certificate has error 2^-PROJECTION_ERROR_BITS, short of the 170-bit
        # level, so the level has the sum-check form alone. The 128- and 147-bit floors keep
        # it: Akita's transcript there is held to TRANSCRIPT_SECURITY_BITS, which the
        # projection's error is within.
        if check == "projection" and floor == LEVEL3_FLOOR:
            continue
        for zk in (False,) if check == "projection" else (False, True):
            for length in KISHU_STEP_LENGTHS:
                # A Kishu step is one committed witness of `length` digits with one evaluation
                # claim: its constraints are a sum-check over the whole table, which ends in
                # one claim. So the step's step rank is the logarithm of its length, whole or not,
                # and what the model's shared functions call its circuits is one.
                step_rank, circuits = math.log2(length), 1
                room = (
                    length
                    - frontend_merge_digits(
                        K, 1, step_rank, hp, bool_mults, bool_bits, bool_bytes, zk
                    )
                    - kishu_step_overhead_digits(step_rank, hp)
                )
                if room / length > KISHU_APPLICATION_SHARE[1]:
                    continue  # the application's share of the step is outside the range
                # A step that is nearly all merge, or shorter than a merge, is no step of a
                # chain. It is still a proof's whole witness where there is no proof-carrying
                # data, so the configuration exists for that alone (nopcd_only).
                alone = room / length < KISHU_APPLICATION_SHARE[0]
                atoms = akita_atoms(LatticeVariant.KISHU, K, circuits, zk)
                # Kishu's claims are at the 64-bit profile in a small extension, as the Goldilocks
                # variant's are, so its opening and decider follow that variant's plan and
                # measurement at Kishu's digit count; the extra bytes of the plan over Pasta are
                # Pasta-width elements that Kishu does not have.
                log_len = step_rank + math.log2(circuits) - math.log2(DIGITS[LatticeVariant.FP64])
                module_rank_scale = MODULE_RANK_SCALE[floor][LatticeVariant.FP64]
                opening = akita_bytes(LatticeVariant.FP64, K - 1, log_len, floor)
                instance = (
                    K * image_bytes(hp)
                    + 2 * K * 32
                    + 4
                    + circuits * claim_bytes(LatticeVariant.KISHU, hp)
                )
                accumulator = accumulator_coefficients(LatticeVariant.KISHU, step_rank, circuits)
                for route in MULT_ROUTES:
                    fields, _ = kishu_costs(
                        K, circuits, step_rank, hp, check, floor, zk, route, alone=alone
                    )
                    points.append(
                        dict(
                            family=Family.KISHU_FP64_POSEIDON
                            if hp == HashPolicy.POSEIDON
                            else Family.KISHU_FP64_CONVENTIONAL,
                            pq=True,
                            step_rank=step_rank,
                            E=None,
                            binders=None,
                            floor=floor,
                            hashes=hp,
                            groups=K,
                            packing=None,
                            circuits=circuits,
                            change="design",
                            zk=zk,
                            check=check,
                            route=route,
                            arith=KISHU_ARITH[route],
                            bytes=round(opening + instance + bool_bytes),
                            memory=accumulator_bytes(
                                LatticeVariant.PASTA_Q64, accumulator, digits=1
                            ),
                            peak_memory=round(
                                peak_fuse_bytes(
                                    accumulator_bytes(
                                        LatticeVariant.PASTA_Q64, accumulator, digits=1
                                    ),
                                    accumulator,
                                    CLAIM_BYTES[LatticeVariant.KISHU],
                                    zk,
                                    mask_coordinate_bits(
                                        log_n=math.log2(accumulator),
                                        digit_max=DIGIT_MAX[LatticeVariant.KISHU],
                                    ),
                                )
                            ),
                            accumulation=atoms,
                            verify=akita_verify(
                                LatticeVariant.FP64,
                                log_len,
                                zk,
                                module_rank_factor_share(LatticeVariant.FP64, module_rank_scale),
                            )
                            + round(bool_verify_ms * WORD_MULTS_PER_MS),
                            folded=K,
                            label=(
                                f"step of {step_label(length)} digits with no merge"
                                if alone
                                else f"step of {step_label(length)} digits, {fields['gates'] / 1e6:.1f}M of them the merge"
                            )
                            + f", {K} groups, Booleanity by {check}, multiplication by {route.value}"
                            + claim_field_label(LatticeVariant.KISHU, hp)
                            + HASH_LABEL[hp]
                            + (", ZK" if zk else "")
                            + floor_label(floor),
                            **fields,
                            **({"nopcd_only": True, "frontier": False} if alone else {}),
                        )
                    )

# ---- Flock-Akita: Flock-style Boolean circuits over Akita's binary groups (experimental) ----
# Akita's development branch commits a dense binary source as a group kind inside one
# ordinary grouped opening (LayerZero-Labs/akita#285, the `binary` feature; it replaces the
# LaBinius root reduction and nested commitment of its PR #229): the bits are packed into
# 128-bit carriers, the claim is a multilinear evaluation over a binary field, and the
# opening switches to the proof field inside. So the 𝔽₂ family's arithmetization, Boolean
# circuits with Flock's PIOP over 𝔽₂^128, can commit with Akita instead of FRI-Binius and
# accumulate with Akita's fold instead of ARC. The configuration prices that from the branch's
# measurements (specs/binary-p64-root.md there, scripts/binary-full-size.sh at 8046b4cd2,
# 2026-11): a binary-claim opening of 2^22 carriers, 2^29 bits, at the P128 root is 82,764 B,
# committed in 174 ms, opened in 648 ms and verified in 8.5 ms on an M4 Max under load with
# the `parallel` feature on; the P64 root is 1 to 4 percent smaller with times within noise.
#   - The merge is Akita's fold in a Boolean circuit, our estimate: the transcript absorbed by
#     BLAKE3 in blocks of 8,192 committed bits per compression, native in a Boolean circuit
#     under either hash policy; the fold of each child's 128-byte image by a ternary challenge of the page's
#     weight, one adder bit per image bit per unit of weight; and one proof-field
#     multiplication per sum-check element, counted in AND gates with XOR free by the cheapest
#     of schoolbook, Karatsuba and Toom-Cook 3 at each width (mult_ands), which dominates;
#     and the two inputs' Flock PIOP verifiers at the merge's own size, as the 𝔽₂ family's
#     merge counts them.
#   - Bytes: the measured opening extrapolated from 2^29 bits down to the merge's witness at
#     the planner's growth per doubling for the 128-bit field, with the stage groups at that
#     field's growth with K, plus the instance. The measured pair a doubling apart differ by
#     1.8 KB, which would make the proof about 8 KB smaller, but a one-doubling difference
#     between single runs is not a slope.
#   - Prover: the measured commit time per committed bit, at BINARY_THREADS times the measured
#     time for one thread, since BitZ's benchmark gave four to five times on ten threads of
#     this machine; plus Flock's PIOP. The accumulation prover adds the fold's sum-checks over
#     the accumulator (the merge's bits and the stages' values as bits), as the lattice
#     configurations count them, at the binary field's multiplication cost (CLMULS[128] carry-less
#     64-bit multiplications, one word multiplication each). The measured open time is the
#     opening's, which the accumulation prover does not count for the lattice configurations either.
#   - Verify: the measured decider scaled to the merge's bits at Akita's single-thread slope.
#   - Atoms: Akita's at the 128-bit claim width; the transaction measure as the 𝔽₂ family's.
# Not modelled: zero knowledge (the groups are not hiding) and the higher floor (the q24
# Module-SIS certificate and the security ledger are open; the branch makes no security
# claim), so the configuration is at the 128-bit floor only; and the binary carrier field switch.
BINARY_MEASURED = dict(
    bytes=82764, commit_ms=174, prove_ms=648, verify_ms=8.5, log_bits=29, field=128
)
BINARY_THREADS = (
    10  # the measurements ran with the `parallel` feature; one thread is taken as ten times slower
)
BINARY_VERIFY_SLOPE = AKITA_VERIFY_MS[LatticeVariant.FP128][1]


def reduce_ands(n):
    """AND gates of the reduction of a 2n-bit product modulo a prime 2^n - c with a small c
    of a few bits: the shifted additions of the high half by c's bits, a short second pass,
    and the final conditional subtraction, about 6n."""
    return 6 * n


def flock_akita_merge_parts(K, circuits, field):
    """AND gates of Akita's merge in a Boolean circuit, by part: the transcript hashed by
    BLAKE3, the fold of the children's images, the sum-check verifier's field multiplications,
    the claims, and the two inputs' Flock PIOP verifiers at the merge's own size, as the 𝔽₂
    family's merge counts them, at a fixed point."""
    parts = dict(
        hashing=transcript_compressions(
            akita_absorbed_bytes(LatticeVariant.FP128, K, circuits, False)
        )
        * boolean_block(),
        fold=2 * K * FOLD_GATES_PER_IMAGE * (MASK_CHALLENGE_L1 + 2),
        sumcheck=SUMCHECK_ATOMS * (mult_ands(field) + reduce_ands(field)),
        claims=CLAIM_GATES * circuits,
    )
    base = sum(parts.values())
    ands = base
    for _ in range(40):
        verifier = 2 * f2_piop_verifier_mults(math.log2(ands)) * CLMUL_ANDS[128]
        new = base + verifier
        if abs(new - ands) < 1:
            break
        ands = new
    parts["verifier"] = verifier
    return parts


def flock_akita_merge_ands(K, circuits, field):
    return sum(flock_akita_merge_parts(K, circuits, field).values())


def binary_open_bytes(log_bits, K):
    """The measured binary-source opening at the merge's bits, extrapolated at the 128-bit
    field's slope, with K - 1 further groups at that field's growth."""
    opening = BINARY_MEASURED["bytes"] - SLOPE[128][LatticeVariant.FP128] * (
        BINARY_MEASURED["log_bits"] - log_bits
    )
    return (
        opening * akita_bytes(LatticeVariant.FP128, K - 1, 14) / AKITA[128][LatticeVariant.FP128][0]
    )


for hp in BOOLEAN_POLICIES:
    with boolean_hash(hp):
        K = STAGES + 1
        flock_akita_ands = flock_akita_merge_ands(K, 1, BINARY_MEASURED["field"])
        flock_akita_log = math.log2(flock_akita_ands)
        flock_akita_accumulator = accumulator_coefficients(
            LatticeVariant.FLOCK_AKITA, flock_akita_log, 1
        )
        flock_akita_per_bit = (
            BINARY_MEASURED["commit_ms"]
            * BINARY_THREADS
            * WORD_MULTS_PER_MS
            / 2 ** BINARY_MEASURED["log_bits"]
        )
        flock_akita_prover = flock_akita_ands * flock_akita_per_bit + f2_piop(flock_akita_ands, 128)
        flock_akita_accumulation = flock_akita_prover + accumulation_sumchecks(
            LatticeVariant.FP128,
            flock_akita_accumulator,
            digits=1,
            word_mults=CLMULS[128] * CLMUL_WORD_MULTS,
        )
        points.append(
            dict(
                family=Family.FLOCK_AKITA_Q128,
                pq=True,
                step_rank=None,
                E=None,
                binders=None,
                floor=128,
                hashes=hp,
                groups=K,
                packing=None,
                circuits=None,
                change="design",
                zk=False,
                bytes=round(
                    binary_open_bytes(flock_akita_log, K)
                    + K * 128
                    + 2 * K * 32
                    + 4
                    + CLAIM_BYTES[LatticeVariant.FP128]
                ),
                memory=round(flock_akita_accumulator / 8),  # the accumulator's bits, packed
                peak_memory=round(
                    peak_fuse_bytes(
                        flock_akita_accumulator / 8,
                        flock_akita_accumulator,
                        CLAIM_BYTES[LatticeVariant.FP128],
                        False,
                        0,
                    )
                ),
                prover=round(flock_akita_prover),
                accumulation_prover=round(flock_akita_accumulation),
                step_prover=round(BOOL_STEP_BITS * flock_akita_prover / flock_akita_ands),
                fold=0,
                accumulation=akita_atoms(LatticeVariant.FP128, K, 1, False),
                gates=round(flock_akita_ands),
                verify=round(
                    (
                        BINARY_MEASURED["verify_ms"]
                        - BINARY_VERIFY_SLOPE * (BINARY_MEASURED["log_bits"] - flock_akita_log)
                    )
                    * WORD_MULTS_PER_MS
                ),
                folded=K,
                label=f"P128 root, 2^{flock_akita_log:.1f} committed bits, {flock_akita_ands / 1e6:.1f}M AND gates, {K} groups, experimental"
                + boolean_label(),
            )
        )
FIELD[Family.FLOCK_AKITA_Q128] = Arithmetization.BOOLEAN


# What every one-proof configuration has: no accumulation, and none of a merge's measures. The
# opening is BEEP's, so such a configuration is ranked with the configurations derived from BEEP.
ONE_PROOF = {
    "profile": "beep",
    "pq": True,
    "step_rank": None,
    "E": None,
    "binders": None,
    "floor": 128,
    "groups": None,
    "packing": None,
    "circuits": None,
    "change": "design",
    "memory": 0,
    "accumulation_prover": 0,
    "fold": 0,
    "accumulation": 0,
    "gates": 0,
    "folded": 0,
    "frontier": False,  # it is in no frontier of the model's own, which are over a merge's measures
    "measures": ("transaction", "verify"),
}


# Hinoki's configurations, measured in Zakura Common: one for each statement that is timed there
# with BLAKE2s and 32 levels, carrying that statement's application alone. A proof there is
# masked, and there is no other prover, so a configuration is shown whether zero knowledge is
# required or not. It is measured with BLAKE2s and is shown under every hash policy. Its time
# leaves synthesis out, as every family's does, and it carries the synthesis for the page's
# popup. The prover's peak memory is not measured.
def hinoki_point(app):
    r = zakura_plotted_record(app)
    work = round(r["prove_ms"] * WORD_MULTS_PER_MS)
    verify = round(r["verify_ms"] * WORD_MULTS_PER_MS)
    return dict(
        ONE_PROOF,
        family=Family.HINOKI_PASTA,
        zk=None,
        hashes=HashPolicy.ANY,
        bytes=r["proof_bytes"],
        peak_memory=None,
        prover=work,
        step_prover=work,
        verify=verify,
        measured={app: work},
        # A one-proof configuration's verifier is of the circuit that it carries.
        verify_by_app={app: verify},
        synthesis=round(r["synthesis_ms"] * WORD_MULTS_PER_MS),
        label=f"{r['name']} as built, in a layout of 2^{r['packed_log']} words, BLAKE2s"
        + (", a tree of 32 levels" if r["join_split"] else "")
        + ", measured, zero-knowledge masking",
    )


for _app in ZAKURA_PLOTTED:
    points.append(hinoki_point(_app))
assert len({p["label"] for p in points if p["family"] == Family.HINOKI_PASTA}) == len(
    ZAKURA_PLOTTED
)
FIELD[Family.HINOKI_PASTA] = Arithmetization.PASTA
# Tanuki's configurations, all estimated: one for each padded length of the witness, carrying
# the applications whose witnesses pad to it. Each has a transaction's time and a proof's
# size, and a verifier's time, and no memory; it is plotted against the transaction and the
# verifier alone.
for _zk in (False, True):
    _tanuki_by_length = {}
    for _app in TANUKI_ZK_ESTIMATES:
        _e = TANUKI_ZK_ESTIMATES[_app] if _zk else TANUKI_ESTIMATES[_app, TANUKI_ROUTE]
        _tanuki_by_length.setdefault(_e["padded_log"], {})[_app] = _e
    for _padded_log, _apps in sorted(_tanuki_by_length.items()):
        _work = {a: round(e["prove_ms"] * WORD_MULTS_PER_MS) for a, e in _apps.items()}
        points.append(
            dict(
                ONE_PROOF,
                family=Family.TANUKI,
                zk=_zk,
                bytes=round(max(e["proof_bytes"] for e in _apps.values())),
                peak_memory=0,
                prover=max(_work.values()),
                step_prover=max(_work.values()),
                verify=round(
                    max(sum(e["verify_parts"].values()) for e in _apps.values()) * WORD_MULTS_PER_MS
                ),
                measured=_work,
                verify_by_app={
                    a: round(sum(e["verify_parts"].values()) * WORD_MULTS_PER_MS)
                    for a, e in _apps.items()
                },
                measures=("transaction", "verify"),
                estimated="tanuki",
                label=f"2^{_padded_log} witness bits in 2^{HINOKI['rows_log']} rows, Pallas by fingerprint, estimated from Hinoki's measured rates and Kishu's counts, "
                + ("using Hinoki's zero-knowledge masking" if _zk else "no zero knowledge"),
            )
        )
FIELD[Family.TANUKI] = KISHU_ARITH[TANUKI_ROUTE]

# Endoscaling capacity beyond the points to walk changes nothing; keep the smallest E of
# each set of identical Pedersen-IPA results.
for p in points:
    p.setdefault(
        "hashes", HashPolicy.ANY
    )  # the 𝔽₂ family and BitZ are priced with BLAKE3 as their own hash, under every policy

seen, deduped = set(), []
for p in points:
    key = (
        p["family"],
        p["step_rank"],
        p["binders"],
        p["packing"],
        p["floor"],
        p["hashes"],
        p["zk"],
        p.get("zkv"),
        p.get("grind"),
        p.get("rate"),
        p.get("field"),
        p.get("route"),
        p["bytes"],
        p["prover"],
        p["accumulation"],
    )
    if key in seen:
        continue
    seen.add(key)
    deduped.append(p)

points = deduped

# How a family realises the Pasta arithmetic that the Ironwood recovery circuit needs: native,
# a gate over Pasta's field; relation, integer relations over committed bits with the result,
# the quotient and any carries committed and no committed intermediate wires (BitZ, Kishu);
# limbs, limb products as committed wires in another field; bits, a Boolean circuit. The first
# two enter the dominance test as a requirement: such a configuration is dominated only by
# another such, while a limbs or bits configuration can be dominated by any.
PASTA_ARITH = {
    Family.RAGU_PEDERSEN: PastaArithmetic.NATIVE,
    Family.AKITA_FP128: PastaArithmetic.LIMBS,
    Family.AKITA_FP64: PastaArithmetic.LIMBS,
    Family.AKITA_PASTA_Q64: PastaArithmetic.NATIVE,
    Family.AKITA_PASTA_SIS: PastaArithmetic.NATIVE,
    Family.AKITA_PASTA: PastaArithmetic.NATIVE,
    Family.WHIR_PASTA_ARC: PastaArithmetic.NATIVE,
    Family.WHIR_GOLD_ARC: PastaArithmetic.LIMBS,
    Family.WHIR_PASTA_GOLD_ARC: PastaArithmetic.NATIVE,
    Family.PLONKY3_GOLD_ARC: PastaArithmetic.LIMBS,
    Family.FLOCK_ARC: PastaArithmetic.BITS,
    Family.WHIR_PASTA_REC: PastaArithmetic.NATIVE,
    Family.WHIR_GOLD_REC: PastaArithmetic.LIMBS,
    Family.WHIR_PASTA_GOLD_REC: PastaArithmetic.NATIVE,
    Family.PLONKY3_GOLD_REC: PastaArithmetic.LIMBS,
    Family.FLOCK_REC: PastaArithmetic.BITS,
    Family.BITZ_ARC: PastaArithmetic.RELATION,
    Family.BITZ_REC: PastaArithmetic.RELATION,
    Family.KISHU_FP64_CONVENTIONAL: PastaArithmetic.RELATION,
    Family.KISHU_FP64_POSEIDON: PastaArithmetic.RELATION,
    Family.FLOCK_AKITA_Q128: PastaArithmetic.BITS,
    Family.HINOKI_PASTA: PastaArithmetic.NATIVE,
    Family.TANUKI: PastaArithmetic.RELATION,
}
# BitZ checks its relations by fingerprint always; a Kishu configuration carries its own route.
FIXED_MUL_ROUTE = {
    Family.BITZ_ARC: KishuMulRoute.FINGERPRINT,
    Family.BITZ_REC: KishuMulRoute.FINGERPRINT,
}
PASTA_COUNTS = (PastaArithmetic.NATIVE, PastaArithmetic.RELATION)
# The security assumption is the dominance test's second requirement: a configuration is
# dominated only by one that assumes no more. The hash-based families rest on a random oracle
# alone; Akita's and Kishu's on Module-SIS as well; the Boolean-over-Akita configuration's security
# ledger is open, so it step ranks above both and removes nothing (the user, 2026-11-21: a lattice
# scheme must not dominate a hash-based one, and a configuration that is not baked must not dominate
# the others). Pedersen-IPA is its own class, so its level never meets another.
LATTICE_FAMILIES = (
    Family.RAGU_PEDERSEN,
    Family.AKITA_FP128,
    Family.AKITA_FP64,
    Family.AKITA_PASTA_Q64,
    Family.AKITA_PASTA_SIS,
    Family.AKITA_PASTA,
    Family.KISHU_FP64_CONVENTIONAL,
    Family.KISHU_FP64_POSEIDON,
)
ASSUMPTION_LEVEL = {
    f: 2 if f == Family.FLOCK_AKITA_Q128 else 1 if f in LATTICE_FAMILIES else 0 for f in PASTA_ARITH
}
# The changes a configuration needs are the third requirement, parameters only below code
# changes below design changes (the user, 2026-11-21): a configuration is dominated only by one
# that needs no more, which keeps the best parameter-only configurations on the frontier beside
# what the changes buy.
CHANGE_LEVEL = {"none": 0, "code": 1, "design": 2}
# Where a family's prover times come from (the frontier table's "Time basis" column, and the
# page's section of that name). The page shows every family's work in one unit, so the unit
# does not say which figures are a stopwatch's and which are a count at an assumed rate:
#   - measured: times from runs of the scheme's implementation at or near a configuration's size;
#   - calibrated: a count of operations, with its rate fitted to a measured or published run
#     of the scheme's implementation at one size;
#   - modelled: a count of operations at the page's rates, with no prover of the scheme run.
# The lattice configurations at the 64-bit commitment modulus are calibrated for their commitments
# (AKITA_MATVEC_US); their sum-checks are counted.
TIME_BASES = ("measured", "calibrated", "modelled")
TIME_BASIS_GROUPS = {
    "pedersen": ("calibrated", (Family.RAGU_PEDERSEN,)),
    "akita": ("modelled", (Family.AKITA_FP128, Family.AKITA_PASTA_SIS, Family.AKITA_PASTA)),
    "akita_q64": ("calibrated", (Family.AKITA_FP64, Family.AKITA_PASTA_Q64)),
    "kishu": ("calibrated", (Family.KISHU_FP64_CONVENTIONAL, Family.KISHU_FP64_POSEIDON)),
    "bitz": ("measured", (Family.BITZ_ARC, Family.BITZ_REC)),
    "flock": ("calibrated", (Family.FLOCK_ARC, Family.FLOCK_REC)),
    "whir": (
        "modelled",
        (
            Family.WHIR_PASTA_ARC,
            Family.WHIR_GOLD_ARC,
            Family.WHIR_PASTA_GOLD_ARC,
            Family.PLONKY3_GOLD_ARC,
            Family.WHIR_PASTA_REC,
            Family.WHIR_GOLD_REC,
            Family.WHIR_PASTA_GOLD_REC,
            Family.PLONKY3_GOLD_REC,
        ),
    ),
    "flock_akita": ("calibrated", (Family.FLOCK_AKITA_Q128,)),
    "hinoki": ("measured", (Family.HINOKI_PASTA,)),
    "tanuki": ("modelled", (Family.TANUKI,)),
}
TIME_BASIS = {
    family: basis for basis, families in TIME_BASIS_GROUPS.values() for family in families
}
assert set(TIME_BASIS) == set(Family) and set(TIME_BASIS.values()) <= set(TIME_BASES)
# How well a configuration's figures are founded, as a requirement of the dominance test
# beside the assumption: a configuration is dominated only by one whose figures are at least
# as well founded. The levels are the time bases in their order, and last "estimated", for a
# configuration priced from another's measured rates and not from a run or a count of its own.
CONFIDENCE_BASES = (*TIME_BASES, "estimated")

for p in points:
    mul_route = p.get("route") or FIXED_MUL_ROUTE.get(p["family"])
    p["pasta_arith"] = PASTA_ARITH[p["family"]].value + (
        f", {mul_route.value}" if mul_route else ""
    )
    p["pasta"] = PASTA_ARITH[p["family"]] in PASTA_COUNTS
    # A configuration derived from an analysis that its measured implementation does not use
    # (BitZ under BEEP) is ranked with the strongest assumption, so that it removes no certified
    # configuration from the frontier. The 170-bit floor's configurations keep their families'
    # own assumptions (the user, 2026-12-09); every one of them needs design changes.
    derived = p.get("profile") == "beep"
    p["assumption"] = 2 if derived else ASSUMPTION_LEVEL[p["family"]]
    p["basis"] = "estimated" if p.get("estimated") else TIME_BASIS[p["family"]]
    p["confidence"] = CONFIDENCE_BASES.index(p["basis"])

# Each point's arithmetization and its step's capacity in that arithmetization's unit, for
# the transaction measure (see APPLICATIONS); Kishu's configurations set theirs in kishu_costs.
for p in points:
    p["arith"] = p.get("arith") or FIELD[p["family"]]
    if p.get("step_units") is not None:
        continue
    if "nopcd_units" in p:
        continue  # a Kishu step of no chain: its room as a step with a merge is None
    if p["step_rank"] is None:
        p["step_units"] = BOOL_STEP_BITS  # a Boolean step, in AND gates
    elif p["arith"] == Arithmetization.BITZ or p["arith"] in KISHU_ARITHS:
        p["step_units"] = 2 ** p["step_rank"]  # bits or digits, one per committed coefficient
    else:
        p["step_units"] = gate_budget(p["step_rank"])  # gates of four coefficients


# The frontier is taken to a tolerance (the user, 2026-11-25). A configuration that is ahead
# of another by a hair on one measure is not thereby a different choice, and the low step ranks of
# a hash-based family, whose proofs differ in the fifth digit, crowded the frontier.
#
# This is epsilon-dominance (Laumanns, Thiele, Deb and Zitzler, 2002): q epsilon-dominates p
# when q is no more than a factor 1 + eps worse than p on every measure, and no worse on the
# three requirements. The paper keeps its set on a grid of boxes, which has an artifact: two
# configurations within the tolerance of each other on every measure both stay when a box
# boundary falls between them. So the set is built without a grid (the user's construction,
# 2026-11-26). The configurations are taken in increasing order of the product of their
# measures, and one is kept unless a configuration already kept epsilon-dominates it. Then:
#   - every configuration left out is epsilon-dominated by a kept one;
#   - every kept configuration is undominated in the exact sense, since one that dominated it
#     would have a smaller product, and either was kept before it or was left out for a kept
#     one that epsilon-dominates both; and
#   - of two kept configurations with the same requirements, the one taken later is better
#     than the other by more than the tolerance on some measure.
# The product orders the configurations whatever the measures' units, and ties in it go by
# family and then by label, so the order is fixed. Two configurations alike on every measure
# and requirement both stay if they are of different families, since neither is a reason to
# hide the other's scheme; of one family, the first stands for both. At eps = 0 this is exact
# dominance. The page's frontierAmong is the same rule on the measures selected there.
FRONTIER_TOLERANCES = (0, 0.02, 0.05)
FRONTIER_TOLERANCE = 0.02


def pareto(pts, eps=FRONTIER_TOLERANCE):
    measures = ("bytes", "prover", "accumulation")

    def requirements(p):
        return (-p["pasta"], p["assumption"], p["confidence"], CHANGE_LEVEL[p["change"]])

    def product(p):
        return sum(math.log(p[m]) if p[m] > 0 else -math.inf for m in measures)

    def beats(q, p):
        """q epsilon-dominates p. Two configurations alike on every measure and requirement
        are a tie: of one family, the earlier in the order stands for both; of two families,
        both stay."""
        if not all(q[m] <= (1 + eps) * p[m] for m in measures):
            return False
        if not all(a <= b for a, b in zip(requirements(q), requirements(p))):
            return False
        tie = requirements(q) == requirements(p) and all(q[m] == p[m] for m in measures)
        return not tie or q["family"] == p["family"]

    order = sorted(
        range(len(pts)), key=lambda i: (product(pts[i]), pts[i]["family"].value, pts[i]["label"], i)
    )
    kept, keep = [], [False] * len(pts)
    for i in order:
        if not any(beats(q, pts[i]) for q in kept):
            kept.append(pts[i])
            keep[i] = True
    return keep


# ---- Grinding chosen per configuration ---------------------------------------------------------
# Each bit of grinding removes about one opening in a hundred, so about a percent of the
# circuits and of the prover, while the grinding's own cost doubles; the prover is least where
# the two cross, at 17 to 19 bits for the Poseidon families and 12 to 14 for the BLAKE3 ones,
# and the minimum is shallow. "best per configuration" takes, for every hash-based configuration,
# the measured setting with the smallest prover; the fixed settings stay selectable.
def grind_key(p):
    return (
        p["family"],
        p["floor"],
        p["zk"],
        p.get("rate"),
        p["step_rank"],
        p.get("packing"),
        p.get("field"),
        p.get("zkv"),
        p["hashes"],
        p.get("profile"),
    )


best = {}
for p in points:
    if p.get("grind") is None:
        continue
    k = grind_key(p)
    if k not in best or p["prover"] < best[k]["prover"]:
        best[k] = p

for p in list(best.values()):
    q = dict(
        p, grind="auto", grind_bits=p["grind"], label=p["label"] + f", {p['grind']}-bit grinding"
    )
    points.append(q)

# The page offers the settings the text discusses; the other measured settings serve only
# the best-per-configuration choice above.
GRIND_OPTIONS = (0, 16, 20, 24)
points = [p for p in points if p.get("grind") in (None, "auto") or p["grind"] in GRIND_OPTIONS]

for (cls, zk, floor), hp in itertools.product(
    (
        (True, False, 128),
        (True, True, 128),
        (True, False, 147),
        (True, True, 147),
        (False, None, 128),
    ),
    HASH_POLICIES,
):
    for grind in (None, "auto", *GRINDS):
        sub = [
            p
            for p in points
            if p["pq"] == cls
            and p["zk"] in (zk, None)
            and p["floor"] == floor
            and (
                p["hashes"] in (conventional_policy(hp), HashPolicy.ANY)
                or (hp == HashPolicy.POSEIDON and p["hashes"] == HashPolicy.POSEIDON)
            )
            and p.get("grind") in (None, grind)
            and not p.get("measured")  # one proof, with none of a merge's measures
            and not p.get("nopcd_only")
        ]
        for p, on in zip(sub, pareto(sub)):
            p["frontier"] = p.get("frontier", False) or on

# The 170-bit floor's frontiers, one for each reading of the transcript's hash.
for zk, hp in itertools.product((False, True), LEVEL3_POLICIES):
    sub = [
        p
        for p in points
        if p["floor"] == LEVEL3_FLOOR
        and p["zk"] in (zk, None)
        and p["hashes"] in (hp, HashPolicy.ANY)
    ]
    for p, on in zip(sub, pareto(sub)):
        p["frontier"] = p.get("frontier", False) or on

# The configurations that add no sum-check work have the merge's commitments as their accumulation
# prover (see accumulation_sumchecks), and the sum-check rate is the measured one.
for p in points:
    p.setdefault("accumulation_prover", p["prover"])
    p.setdefault(
        "memory", p["bytes"]
    )  # the configurations under their own recursion hold only the previous proof
    p.setdefault(
        "fold_leaf", p["fold"]
    )  # only the lattice configurations' masks scale with the accumulator
    p.setdefault("peak_memory", 2 * p["memory"])  # two accumulators, the output over one of them
assert (
    abs(
        BOOL_CHECK["sumcheck"][0] / WORD_MULTS[LatticeVariant.PASTA_Q64]
        - SUMCHECK_FIELD_MULTS_PER_DIGIT
    )
    < 0.2
)

# ---- Pruning ---------------------------------------------------------------------------
# A point that another point of its family beats or equals on every measure the page can
# plot (bytes, prover, accumulation prover, atoms, gates, verifier, and the transaction
# measure at every transaction size, which is monotone in the per-step prover plus the
# accumulation prover and in the fold) is never on any frontier, provided the two are
# selectable only together: the
# same floor, zero-knowledge variant, hash policy, grinding, step rank, packing, field design,
# endoscalings and binders. Within such a group the configurations differ by rate. The header is not
# a configuration attribute: the page adds the application's header to every configuration's bytes
# alike, at HEADER_ELEMENT_BYTES an element. This keeps the page's size down without removing
# anything that a knob could isolate.
PRUNE_MEASURES = (
    "bytes",
    "prover",
    "accumulation_prover",
    "accumulation",
    "gates",
    "verify",
    "memory",
    "peak_memory",
)


def prune_key(p):
    return (
        p["family"],
        p["floor"],
        p["zk"],
        p.get("zkv"),
        p["hashes"],
        p.get("grind"),
        p["step_rank"],
        p.get("packing"),
        p.get("field"),
        p.get("route"),
        p.get("E"),
        p.get("binders"),
        p.get("profile"),  # a derived configuration does not prune a certified one
        # A one-proof configuration's measures are of the circuits it carries, so one such
        # configuration does not prune another that carries other circuits or another design.
        p["label"] if p.get("measured") else None,
    )


def prune_measures(p):
    return tuple((p[m] or 0) for m in PRUNE_MEASURES) + (
        (p["step_prover"] or 0) + p["accumulation_prover"],
        p["fold"] or 0,
        p["fold_leaf"] or 0,
    )


def dominates(q, p):
    a, b = prune_measures(q), prune_measures(p)
    return all(x <= y for x, y in zip(a, b)) and a != b


prune_groups = {}
for p in points:
    prune_groups.setdefault(prune_key(p), []).append(p)
before = len(points)
points = [
    p
    for grp in prune_groups.values()
    for p in grp
    if not any(q is not p and dominates(q, p) for q in grp)
]
pruned = before - len(points)

budget = [
    dict(
        step_rank=r,
        gates=gate_budget(r),
        endoscalings=max_endoscalings(r),
        binders=min_binders(r) if _model["challenges_per_binder"](r) >= 1 else None,
        fixed=fixed_counts(r, True),
    )
    for r in STEP_RANKS
]

# ---- Prose figures and claims ----------------------------------------------------------
# The page's text and pasta-proof-size.md quote figures that the model computes. Each sits
# between markers in the tracked file, <!--fig:NAME-->value<!--/fig-->, invisible when the
# file is rendered. Writing pareto.html fills the markers from FIGURES; `--fill` writes the
# values back into the tracked files; the default run fails when a tracked value is stale, so
# the prose cannot drift from the model. Wording that a figure cannot carry, such as which
# configuration dominates which, is covered by the guards below, which fail the run when the model
# no longer supports them.

RATE_PER_S = 1000 * WORD_MULTS_PER_MS  # word multiplications per second of one core


def pack_nodes(nodes, cap, own, leaf_extra=0, second_extra=0):
    """The page's packNodes: a proof tree's nodes into steps of capacity `cap`, a node larger
    than a step taking whole steps and its remainder joining the rest, which fill steps
    first-fit decreasing; the tree's last `own` nodes, a Tachyon tree's rerandomization
    fuses, are steps of their own. One of the packed steps is the tree's first, a leaf, which
    holds no merge and so has `leaf_extra` more room: where that takes the emptiest step's
    content as well, there is a step fewer. The step after it holds a merge with no fold and so
    has `second_extra` more room, and takes the next emptiest step's content likewise. Returns
    (steps, packed steps)."""
    whole, items = 0, []
    for node in nodes[:-own] if own else nodes:
        whole += node // cap
        if node % cap:
            items.append(node % cap)
    bins = []
    for item in sorted(items, reverse=True):
        for i, b in enumerate(bins):
            if b + item <= cap:
                bins[i] += item
                break
        else:
            bins.append(item)
    packed = whole + len(bins)
    spare = sorted(bins)
    if packed >= 2 and spare and spare[0] <= leaf_extra:
        packed -= 1
        spare = spare[1:]
    if packed >= 3 and spare and spare[0] <= second_extra:
        packed -= 1
    return own + packed, packed


def step_capacity(p, app):
    """A step's capacity for the application's units: step_units_mults where the application
    has Pasta multiplications and the configuration has one (Kishu's fingerprint route; None where
    the route's per-step digits leave the step no room), else step_units."""
    if APPLICATION_MULTS[app] and "step_units_mults" in p:
        return p["step_units_mults"]
    return p["step_units"]


def leaf_extra(p, app):
    """The room a step with no merge has beyond a step with one: the merge's digits, for a
    configuration whose step shares its room between the two (Kishu), and none otherwise or for an
    application whose leaf is made elsewhere (LEAF_HANDOFF)."""
    if "leaf_units" not in p or app in LEAF_HANDOFF:
        return 0
    return p["leaf_units"] - p["step_units"]


def second_extra(p, app):
    """The room that the step after a transaction's first has beyond a later step: the digits of
    the fold that its merge lacks, for a configuration whose step shares its room between the
    merge and the application (Kishu). None for an application whose first merge has a fold
    or takes in a leaf made elsewhere."""
    if app in LEAF_HANDOFF or app in WALLET_HANDOFF:
        return 0
    return p.get("second_extra", 0)


def app_sizings(p, app, policy):
    """The page's appSizings: the sizings of the application that the configuration chooses among,
    each its units in the configuration's arithmetization and Kishu's application PIOP work. A Kishu
    configuration has several where the application has fixed-base multiplications (ALTERNATIVES),
    and every other configuration the one."""
    hp = application_policy(p["hashes"], policy)
    several = ALTERNATIVES.get(app, {}).get(p["arith"])
    if several:
        return several[hp]
    work = PIOP_WORK.get(app, {}).get(p["arith"], {}).get(hp, 0)
    return [(APPLICATIONS[app][p["arith"]][hp], work)]


def packing_of(p, app, units, count, nopcd=False):
    """(steps, packed steps) of a sizing's units on the configuration: the steps in all, and those
    of them that hold the application's units, the rest being steps of their own; None where the
    configuration's step has no room left for the application's units."""
    if nopcd and "nopcd_units" in p:
        # One proof with no merge above it: the whole step is the application's (nopcd_units).
        room = p["nopcd_units_mults"] if APPLICATION_MULTS[app] else p["nopcd_units"]
        total = sum(units) if isinstance(units, list) else units * count
        return (1, 1) if total <= room else None
    cap = step_capacity(p, app)
    if cap is None:
        return None
    extra, extra2 = leaf_extra(p, app), second_extra(p, app)
    if not isinstance(units, list):
        total = units * count
        packed = 1 if total <= cap + extra else max(2, math.ceil((total - extra - extra2) / cap))
        return packed + (1 if app in WALLET_HANDOFF else 0), packed
    return pack_nodes(units, cap, OWN_LAST_STEPS.get(app, 0), extra, extra2)


def parts_of(p, app, units, piop, count, nopcd=False):
    """The parts of a sizing's transaction on the configuration, with its steps; None where the
    configuration's step has no room left for the application's units. The parts are the
    application's units at the configuration's cost per unit where it has one (Kishu, whose steps
    the merge and the application share), with the steps' merges; or else the per-step cost of as
    many steps, which holds both; the fingerprint route's per-step cost on an application with
    multiplications; the masking fold; and Kishu's application PIOP.

    A configuration with a measured opening (`opening`: Kishu and Akita's two fields) pays it
    once, for the opening that makes the transaction's proof succinct, of the masked accumulator
    under zero knowledge; None where that opening is outside the measured shapes. A leaf that is
    handed over (LEAF_HANDOFF) is not opened by the party that makes it.

    With `nopcd` the transaction is one proof with no proof-carrying data: None unless one step
    holds it, and for an application whose leaf is handed over or taken in. It pays no merge.
    A configuration that prices a step alone (nopcd_step, BitZ and the 𝔽₂ family) pays that,
    whose prover's time includes the opening, and its own masks. The other configurations have
    no proof of a step alone in this model and are priced as with proof-carrying data."""
    packing = packing_of(p, app, units, count, nopcd)
    if packing is None:
        return None
    steps, packed = packing
    if nopcd and (steps != 1 or app in LEAF_HANDOFF or app in WALLET_HANDOFF):
        return None
    alone = nopcd and "nopcd_step" in p
    if alone and p["nopcd_step"] is None:
        return None
    opening = 0
    if "opening" in p and app not in LEAF_HANDOFF:
        if p["opening"] is None:
            return None
        opening = p["opening"]
    if p.get("unit_cost") is not None:
        total = sum(units) if isinstance(units, list) else units * count
        # A transaction's first step has no children and holds no merge, unless its leaf is
        # made elsewhere and the configuration's step is the merge that takes it in (LEAF_HANDOFF).
        # A merge's sum-checks run over the accumulator's digits in use, the prover skipping
        # the zeros it knows of: the merge's own, and the application's, which are all of
        # the transaction's where one step holds it and a full step's room otherwise.
        # The steps are a chain, so the first merge takes in a first step and has no fold.
        # A wallet handoff's merge is not such a one: it takes in the wallet's leaf beside
        # the circuit's own step, and folds the two. It is charged one succinct verifier, as
        # every merge is, though it takes in two steps.
        merges = steps if app in LEAF_HANDOFF else steps - 1
        in_use = total if packed == 1 else step_capacity(p, app)
        application = total * p["unit_cost"]
        unfolded = 1 if merges and app not in WALLET_HANDOFF else 0
        merge = unfolded * p["accumulation_first"] + (merges - unfolded) * (
            p["accumulation_own"] + p["sumcheck_rate"] * in_use
        )
    elif alone:
        application, merge = p["nopcd_step"], 0
    else:
        application = steps * (p["step_prover"] + p["accumulation_prover"])
        merge = 0
    parts = dict(
        application=application,
        merges=merge,
        route=(
            p["nopcd_route_step"]
            if nopcd and "nopcd_route_step" in p
            else (packed if app in WALLET_HANDOFF else steps) * p.get("route_step", 0)
        )
        if APPLICATION_MULTS[app]
        else 0,
        fold=p["nopcd_fold"] if alone else app_fold(p, app),
        piop=piop * count,
        opening=opening,
    )
    return parts, steps


def tx_choice(p, app, policy, count=1, nopcd=False):
    """The page's txChoice: the configuration's transaction for the application at the sizing of
    least work, as (parts, steps, the sizing's index), the first of equals; None where the
    configuration's step has no room left for the application's units at any sizing. A figure that
    quotes a share of a transaction takes it from the parts, so that the shares sum to the whole."""
    if p.get("measured") is not None:
        # A configuration with measured transactions has one for the applications that it has a
        # circuit for, in one step, and none for any other.
        work = p["measured"].get(app) if count == 1 else None
        return None if work is None else ({"measured": work}, 1, 0)
    best = None
    for index, (units, piop) in enumerate(app_sizings(p, app, policy)):
        found = parts_of(p, app, units, piop, count, nopcd)
        if found is not None and (best is None or sum(found[0].values()) < sum(best[0].values())):
            best = (*found, index)
    return best


def tx_steps(p, app, policy, count=1, nopcd=False):
    """The page's txStepsFor (pareto-template.html): the steps of the configuration's transaction
    for the application, a proof tree packed by pack_nodes; infinite where the configuration's step
    has no room left for the application's units."""
    choice = tx_choice(p, app, policy, count, nopcd)
    return math.inf if choice is None else choice[1]


def app_fold(p, app):
    """The application's masking fold: over the leaf alone for a bare leaf handed over without
    a fuse (LEAF_HANDOFF), over the chain's accumulator otherwise, and both for a transaction
    that takes such a leaf in (WALLET_HANDOFF)."""
    if app in WALLET_HANDOFF:
        return p["fold"] + p["fold_leaf"]
    return p["fold_leaf"] if app in LEAF_HANDOFF else p["fold"]


def tx_parts(p, app, policy, count=1, nopcd=False):
    """The parts of the page's txWork, whose sum it is, at the sizing the configuration chooses;
    None where the configuration's step has no room left for the application's units."""
    choice = tx_choice(p, app, policy, count, nopcd)
    return None if choice is None else choice[0]


def tx_work(p, app, policy, count=1, nopcd=False):
    """The page's txWork, the sum of tx_parts; infinite where the configuration's step has no room
    left for the application's units."""
    parts = tx_parts(p, app, policy, count, nopcd)
    return math.inf if parts is None else sum(parts.values())


def shown(family, policy=HashPolicy.BLAKE3, zk=False, floor=DEFAULT_FLOOR, nopcd=False, **where):
    """A family's configurations as the page shows them under a hash policy (the arithmetic-hash
    option adds the Poseidon-priced configurations to the BLAKE3 ones), a zero-knowledge setting and
    a floor, with the grinding chosen per configuration; `where` pins further fields. A
    configuration that exists only for a proof with no proof-carrying data is among them only
    with `nopcd`."""
    allowed = (HashPolicy.ANY, conventional_policy(policy), *LEVEL3_POLICIES) + (
        (HashPolicy.POSEIDON,) if policy == HashPolicy.POSEIDON else ()
    )
    # A view that pins the hash to one of the conventional hashes has that hash's configurations.
    if where.get("hashes") in (HashPolicy.BLAKE3, HashPolicy.BLAKE2S):
        allowed += (where["hashes"],)
    return [
        p
        for p in points
        if p["family"] == family
        and p["hashes"] in allowed
        and p["zk"] in (zk, None)
        and p["floor"] in (floor, None)
        and p.get("grind") in (None, "auto")
        and (nopcd or not p.get("nopcd_only"))
        and all(p.get(k) == v for k, v in where.items())
    ]


def pick(family, **where):
    """The one configuration that `where` picks out."""
    found = shown(family, policy=HashPolicy.POSEIDON, **where)
    assert len(found) == 1, (family, where, [p["label"] for p in found])
    return found[0]


tx_checks = []  # the configurations whose transaction figures the text quotes, for the page's self-check


def best_for(family, app, policy=HashPolicy.BLAKE3, count=1, nopcd=False, **kw):
    """The configuration of a family with the least transaction work for an application, which is
    where the page's frontier puts the family, and its work."""
    p = min(
        (p for p in shown(family, policy, nopcd=nopcd, **kw) if p["step_prover"] is not None),
        key=lambda p: tx_work(p, app, policy, count, nopcd),
    )
    work = tx_work(p, app, policy, count, nopcd)
    if math.isinf(work):
        return None, work  # no configuration of the family proves it so
    tx_checks.append(
        dict(
            family=family,
            label=p["label"],
            app=app,
            policy=policy,
            count=count,
            nopcd=nopcd,
            transaction=work,
        )
    )
    return p, work


# Kishu alone has its transcript hash in the family, where every other family has it as a
# configuration setting: its two variants are close enough that it is useful to see which Kishu
# points are BLAKE3 and which Poseidon in the list and the plot (the user, 2026-11-28).
KISHU = (
    Family.KISHU_FP64_CONVENTIONAL,
    Family.KISHU_FP64_POSEIDON,
)  # Kishu's two hash variants, a family each on the page
KISHU_DEFAULT = (
    Family.KISHU_FP64_CONVENTIONAL,
)  # the variant shown with arithmetic hashes excluded, the default


def step_rank_text(p):
    """A configuration's step rank as the figures write it: a Kishu step's length in digits, which
    need not be a power of two, and the whole step rank otherwise."""
    return step_label(round(2 ** p["step_rank"])) if p["family"] in KISHU else p["step_rank"]


def kishu_best(app, policy=HashPolicy.BLAKE3, **kw):
    """Kishu's least-transaction configuration under the page's default, which excludes arithmetic
    hashes: the BLAKE3 variant's. The text quotes these, so that a reader with the page at its
    defaults finds them."""
    configurations = {k: v for k, v in kw.items() if k != "count"}
    return min(
        (
            best_for(f, app, policy, **kw)
            for f in KISHU_DEFAULT
            if shown(f, policy, **configurations)
        ),
        key=lambda pw: pw[1],
    )


def kishu_zk_costs(p, alpha=MASK_ALPHA, sample=MASK_SAMPLE_WORD_MULTS):
    """A Kishu zero-knowledge configuration's costs and fold parts at another Gaussian width or
    sampler cost: the configuration's merge stays, since the zk-layer merge's extra atoms depend
    only on the rounded log of the mask's length, which is 3 for 6 to 11 slices a coordinate. None
    where the width and the step's length together take the mask past that, at the widest masks on
    the longest steps: the merge would grow there, and the sweep leaves the configuration out."""
    return kishu_zk_costs_of(
        p["groups"],
        p["circuits"],
        p["step_rank"],
        p["hashes"],
        p["check"],
        p["floor"],
        p["route"],
        alpha,
        sample,
    )


@functools.cache
def kishu_zk_costs_of(groups, circuits, step_rank, hashes, check, floor, route, alpha, sample):
    """kishu_zk_costs by the fields of a configuration that it reads. The costs do not depend on
    the application, and the sweep of the mask's width asks for the same ones for every
    application, so they are computed once."""
    log_n = math.log2(accumulator_coefficients(LatticeVariant.KISHU, step_rank, circuits))
    slices = mask_length(alpha, log_n=log_n, digit_max=DIGIT_MAX[LatticeVariant.KISHU])
    if round(math.log2(slices)) != MASK_SUMCHECK_ATOMS // 6:
        return None
    return kishu_costs(
        groups, circuits, step_rank, hashes, check, floor, True, route, alpha, sample
    )


def kishu_zk_best(app, alpha=MASK_ALPHA, sample=MASK_SAMPLE_WORD_MULTS, count=1):
    """Kishu's least zero-knowledge transaction over both routes of its BLAKE3 variant, the
    page's configurations with their mask-dependent costs recomputed at `alpha` and `sample`; at the
    page's values it is kishu_best(app, zk=True, count=count) without the self-check's record."""
    best = None
    for f in KISHU_DEFAULT:
        for p in shown(f, HashPolicy.BLAKE3, zk=True):
            costs = kishu_zk_costs(p, alpha, sample)
            if costs is None:
                continue
            q = dict(p, **costs[0])
            w = tx_work(q, app, HashPolicy.BLAKE3, count)
            if best is None or w < best[1]:
                best = (q, w)
    return best


# The applications the page offers, with their counts (the application select).
PAGE_APPLICATIONS = (
    ("recovery", 1),
    ("recovery", 4),
    ("ironwood_joinsplit", 1),
    *((app, 1) for app in IJS_VARIANTS),
    ("sprout_recovery", 1),
    ("sapling_recovery", 1),
    ("orchard_recovery", 1),
    *((app, 1) for app in MIGRATIONS),
    ("qk", 1),
    *((f"leansphincs_{h.value}", 1) for h in LEANSPHINCS_VERIFY),
    *((app, 1) for app in BONSAI_APPS),
    *((f"zoodles_{auth}", 1) for auth in ZOODLES_AUTHS),
    *((f"zoodles_merkle_{auth}", 1) for auth in ZOODLES_AUTHS),
    ("zoodles_epoch", 1),
    *((f"tachyon{n}", 1) for n in sorted(TACHYON_TRANSACTIONS)),
    *(("path", n) for n in (1, 2, 4, 8, 16, 64)),
)
MASK_ALPHAS = (6, 12, 24, 48, 96)  # the page's sweep of the mask's Gaussian width
MASK_ALPHA_GRID = tuple(2 ** (k / 4) for k in range(8, 41))  # 4 to 1024 by quarter octaves
MASK_FAST_SAMPLE_WORD_MULTS = 300  # a sampler at 100 ns a coordinate, for the sweep
SAMPLER_RATES = {  # word multiplications a coordinate, for the sweeps of the mask's width
    "page": MASK_SAMPLE_WORD_MULTS,
    "karney": KARNEY_SAMPLE_WORD_MULTS,
    "fast": MASK_FAST_SAMPLE_WORD_MULTS,
    "free": 0,
}
KARNEY_MSAMPLES_PER_S = (2.109, 3.502)  # Karney's RandomLib sampler, million a second (Table 1)
# The least Pasta configurations at the masked bound 2^42.2 from Akita's Euclidean estimator, 128
# quantum bits at 2^22 columns: `pasta_rank 128 4194304 42.2` in the estimator checkout (the
# zero-knowledge note's §5.5); 356 at 2^42.6 and 366 at 2^43.2.
NOTE_MASKED_ROWS = 349
HLS18_CYCLES_PER_SAMPLE = (27672 / 1024, 47576 / 1024)  # without and with randomness, at 3.5 GHz
HLS18_GHZ = 3.5
DOUBLE_MANTISSA_BITS = 53


def rounded_gaussian_log_divergence(alpha=MASK_ALPHA, order=2):
    """log2 of (the Rényi divergence − 1) between the fold's mask as a rounded Gaussian with
    Sheppard's correction and the discrete Gaussian the proof assumes, over N coordinates
    (Jeudy, ePrint 2026/2583, Theorem 3.1)."""
    return math.log2(73 * order) + MASK_LOG_N - math.log2(33177600) - 8 * mask_log_sigma(alpha)


def double_undecided_log(alpha=MASK_ALPHA):
    """log2 of the fraction of coordinates that double-precision Box-Muller leaves within its
    error of a half-integer, 2 τσ 2^-53, the worst case over the tail."""
    return 1 + math.log2(MASK_TAIL) + mask_log_sigma(alpha) - DOUBLE_MANTISSA_BITS


KISHU_ZK_ALPHA = {}  # per application, the width that minimises Kishu's zk transaction (--figures)


def kishu_zk_optimum(app, count=1, sample=MASK_SAMPLE_WORD_MULTS):
    """The α on the grid at which Kishu's zero-knowledge transaction is least, with the
    configuration and its work there."""
    return min(
        ((a, *kishu_zk_best(app, a, sample, count)) for a in MASK_ALPHA_GRID),
        key=lambda t: t[2],
    )


def sig(x, n=2):
    """`x` to `n` significant figures, with thousands separators."""
    if x == 0:
        return "0"
    d = n - 1 - math.floor(math.log10(abs(x)))
    return f"{round(x, d):,.{max(d, 0)}f}"


def secs(work, n=3):
    return sig(work / RATE_PER_S, n)


def millis(work, n=3):
    return sig(work / WORD_MULTS_PER_MS, n)


def minutes(work):
    return sig(work / RATE_PER_S / 60, 3)


def sci(x):
    """`x` as the text writes word multiplications, to two significant figures: 7.5e7, 1.0e9."""
    e = math.floor(math.log10(x))
    m = round(x / 10**e, 1)
    if m >= 10:
        m, e = m / 10, e + 1
    return f"{m:.1f}e{e}"


def auto(v, n):
    """Three significant figures from 100 up, two below, unless `n` is given."""
    return n or (3 if v >= 100 else 2)


def duration(seconds):
    """A time in the unit that reads best: seconds, minutes, hours, or days."""
    for unit, size in (("days", 86400), ("hours", 3600), ("minutes", 60)):
        if seconds >= 2 * size:
            return f"{sig(seconds / size)}\u00a0{unit}"
    return f"{sig(seconds)}\u00a0s"


def large_count(x):
    """A count in full below a million, and above it to three figures in millions or billions."""
    if x < 1e6:
        return fmt(x)
    if x < 1e9:
        return f"{sig(x / 1e6, 3)}\u00a0million"
    return f"{sig(x / 1e9, 3)}\u00a0billion"


def kb(x, n=None):
    """Bytes in units of 1000, written kbytes, since KB is read as either 1000 or 1024 bytes."""
    return sig(x / 1000, auto(x / 1000, n)) + "\u00a0kbytes"


def mb(x, n=2):
    return sig(x / 1e6, n) + "\u00a0Mbytes"


def mil(x, n=None):
    """`x` in millions, the number alone."""
    return sig(x / 1e6, auto(x / 1e6, n))


def millions(x, n=None):
    return (
        f"{mil(x, n)}\u00a0million"
        if x >= 1e5
        else f"{sig(x / 1e3, auto(x / 1e3, n))}\u00a0thousand"
    )


def fmt(x):
    return f"{x:,}"


FIGURES = {}


def fig(name, value):
    assert name not in FIGURES, name
    FIGURES[name] = str(value)


def tex_step(text):
    """A step's length as the figures write it, in math: `step_label`'s or `step_text`'s
    "m × 2^e" as $m \\times 2^{e}$. A whole step rank, which is not a length, passes through."""
    if not isinstance(text, str):
        return text
    m = re.fullmatch(r"(?:([\d.]+) × )?2\^(\d+)", text)
    return "$" + (f"{m.group(1)} \\times " if m.group(1) else "") + f"2^{{{m.group(2)}}}$"


def tex_pow2(exponent):
    """A power of two as a LaTeX math span, for a figure that stands in the prose as a formula;
    a marker never sits inside a math span, so the figure carries the whole span."""
    return f"$2^{{{exponent}}}$"


GUARDS = {}  # name -> (text, holds): wording the figures cannot carry, checked against the model


def guard(name, text, holds):
    """A qualitative statement that the model checks. The sentence it guards sits in a prose
    file between `<!--guard:name:hash-->` and `<!--/guard-->`, the hash a digest of this text,
    so that rewording the guard stales the marker until the sentence has been looked at."""
    assert name not in GUARDS, f"two guards named {name}"
    GUARDS[name] = (text, bool(holds))


def define_figures():
    """The figures and claims, paragraph by paragraph; the locals stay out of the module."""
    # The application costs, in each arithmetization's unit (the Transaction prover paragraph).
    APP = APPLICATIONS
    fig(
        "app_recovery_pasta_poseidon",
        sig(APP["recovery"][Arithmetization.PASTA][HashPolicy.POSEIDON]),
    )
    fig(
        "app_recovery_pasta_blake3",
        millions(APP["recovery"][Arithmetization.PASTA][HashPolicy.BLAKE3], 3),
    )
    fig(
        "app_recovery_goldilocks_poseidon",
        mil(APP["recovery"][Arithmetization.FIELD64][HashPolicy.POSEIDON], 3),
    )
    fig(
        "app_recovery_goldilocks_blake3",
        mil(APP["recovery"][Arithmetization.FIELD64][HashPolicy.BLAKE3], 3),
    )
    fig(
        "app_recovery_field128_poseidon",
        mil(APP["recovery"][Arithmetization.FIELD128][HashPolicy.POSEIDON], 3),
    )
    fig(
        "app_recovery_field128_blake3",
        mil(APP["recovery"][Arithmetization.FIELD128][HashPolicy.BLAKE3], 3),
    )
    fig("recovery_mult_goldilocks", fmt(RECOVERY_MULT[Arithmetization.FIELD64]))
    fig("recovery_mult_field128", fmt(RECOVERY_MULT[Arithmetization.FIELD128]))
    fig("bitz_gate_bits", BITZ_GATE_BITS)
    fig("bits_per_value", BITS_PER_VALUE)
    fig("digits_pasta_q64", DIGITS[LatticeVariant.PASTA_Q64])
    fig("poseidon_ragu_gates", POSEIDON_RAGU_GATES)
    for group, (basis, _) in TIME_BASIS_GROUPS.items():
        fig(f"time_basis_{group}", basis)
    fig("mask_attempts", sig(MASK_ATTEMPTS))
    fig("mask_sample_word_mults", MASK_SAMPLE_WORD_MULTS)
    fig(
        "app_recovery_boolean",
        f"{sig(APP['recovery'][Arithmetization.BOOLEAN][HashPolicy.BLAKE3] / 1e9, 3)}\u00a0billion",
    )
    fig("app_recovery_bitz", millions(APP["recovery"][Arithmetization.BITZ][HashPolicy.BLAKE3]))
    for a in KISHU_ARITHS:
        fig(
            f"app_recovery_kishu_{kishu_route(a).value}",
            millions(APP["recovery"][a][HashPolicy.BLAKE3]),
        )
        recovery_piop_ = recovery_piop(kishu_route(a))
        fig(
            f"piop_recovery_kishu_{kishu_route(a).value}_s",
            secs(piop_word_mults(recovery_piop_) - piop_range_word_mults(recovery_piop_)),
        )
        fig(
            f"range_recovery_kishu_{kishu_route(a).value}_s",
            secs(piop_range_word_mults(recovery_piop_)),
        )
    fig("mult_limbs_digits", fmt(MULT_ROUTES[KishuMulRoute.LIMBS][0]))
    fig("mult_limbs_terms", MULT_LIMBS_TERMS)
    fig("mult_fingerprint_digits", MULT_FINGERPRINT_DIGITS)
    # The rows of the costs table of "Writing Kishu Circuits", in the page's order, by the
    # name of each row's figures. The two recovery circuits' rows are in millions.
    COSTS_TABLE = {
        "fp64_mult": (
            FP64_DIGITS,
            piop_sum((1, (1, 0, 0)), (1, word_range_piop(FP64_BITS))),
        ),
        "add32": (33, (1, 0, 0)),
        "add32_three": (34, (1, 0, 0)),
        "xor32_uncommitted": (0, (32, 0, 0)),
        "xor32_committed": (32, (32, 0, 0)),
        "xor32_committed_chain": (32, piop_sum((32, XOR3_PIOP))),
        "value": (VALUE_DIGITS, word_range_piop(BITS_PER_VALUE)),
        "mult_fingerprint": MULT_ROUTES[KishuMulRoute.FINGERPRINT],
        "mult_limbs": MULT_ROUTES[KishuMulRoute.LIMBS],
        "sinsemilla_chunk": (SINSEMILLA_CHUNK_DIGITS_KISHU, SINSEMILLA_CHUNK_PIOP),
        "poseidon_fp64": (FP64_POSEIDON_MULTS * FP64_DIGITS, POSEIDON_FP64_PIOP),
        "blake3": (BLAKE3_BITS, BLAKE3_PIOP),
        "blake2s": (BLAKE2S_BITS, BLAKE2S_PIOP),
        "sha256": (SHA256_BITS, SHA256_PIOP),
        "blake2b_384": (BLAKE2B_384_BITS_KISHU, BLAKE2B_384_PIOP),
        "blake2b": (BLAKE2B_BITS_KISHU, BLAKE2B_PIOP),
        "sha512": (SHA512_BITS_KISHU, SHA512_PIOP),
        "keccak": (KECCAK_BITS, KECCAK_PIOP),
        **{
            f"app_recovery_kishu_{route.value}": (
                APP["recovery"][KISHU_ARITH[route]][HashPolicy.BLAKE3],
                recovery_piop(route),
            )
            for route in (KishuMulRoute.FINGERPRINT, KishuMulRoute.LIMBS)
        },
    }
    costs_other = {f"app_recovery_kishu_{route.value}" for route in MULT_ROUTES}
    for zk, suffix in ((False, ""), (True, "_zk")):
        for name, digits, piop in (
            ("blake3_chained", BLAKE3_CHAINED_BITS, BLAKE3_CHAINED_PIOP),
            *((name, *row) for name, row in COSTS_TABLE.items() if name not in costs_other),
        ):
            fig(f"{name}_doodads{suffix}", fmt(doodads(digits, piop, zk)))
        for a in KISHU_ARITHS:
            fig(
                f"app_recovery_kishu_{kishu_route(a).value}_doodads{suffix}",
                millions(
                    doodads(
                        APP["recovery"][a][HashPolicy.BLAKE3], recovery_piop(kishu_route(a)), zk
                    ),
                    3,
                ),
            )
    fig("value_digits", VALUE_DIGITS)
    fig("mult_carry_digits", word_digits(MULT_CARRY_BITS))
    fig("column_sum_digits", word_digits(COLUMN_SUM_BITS))
    fig("shared_quotient_bits", SHARED_QUOTIENT_BITS)
    fig("relation_residual_bits", RELATION_RESIDUAL_BITS)
    fig("shared_quotient_log_relations", tex_pow2(SHARED_QUOTIENT_LOG_RELATIONS))
    fig("fingerprint_integer_bits", FINGERPRINT_INTEGER_BITS)
    fig("fingerprint_prime_bits", FINGERPRINT_PRIME_BITS)
    fig("fingerprint_prime_min", tex_pow2(FINGERPRINT_PRIME_BITS - 1))
    fig("column_terms_kishu", tex_pow2(COLUMN_TERMS_LOG_KISHU))
    fig("column_terms_bits", tex_pow2(COLUMN_TERMS_LOG_BITS))
    kishu_sum_max = (
        (2**FINGERPRINT_PRIME_BITS - 1)
        * 2**COLUMN_TERMS_LOG_KISHU
        * DIGIT_MAX[LatticeVariant.KISHU]
    )
    bits_sum_max = (2**FINGERPRINT_PRIME_BITS - 1) * 2**COLUMN_TERMS_LOG_BITS
    guard(
        "column_sum_exact",
        "a column sum cannot wrap around the 64-bit field's modulus: a weight below the prime, times the most terms that a sum has, times the digit's greatest magnitude, is below half the modulus for Kishu's signed digits and below the modulus for digits that are bits; one more doubling of the terms would break each bound; and a sum's word is no wider than the field",
        2 * kishu_sum_max < FP64_MODULUS <= 4 * kishu_sum_max
        and bits_sum_max < FP64_MODULUS <= 2 * bits_sum_max
        and COLUMN_SUM_BITS <= FP64_BITS,
    )
    shape_logs = range(18, 25)
    step_shapes = {e: kishu_fingerprint_step_terms_log(e, HashPolicy.BLAKE3) for e in shape_logs}
    fig("column_step_terms", tex_pow2(step_shapes[21]))
    fig("column_step_sums", fmt(kishu_fingerprint_step_sums(21, HashPolicy.BLAKE3)))
    fig("fingerprint_row_mults", FINGERPRINT_ROW_MULTS)
    fig("fingerprint_column_mults", FINGERPRINT_COLUMN_MULTS)
    fig(
        "column_step_merge_digits",
        fmt(
            round(
                kishu_fingerprint_step_merge_mults(21, HashPolicy.BLAKE3)
                * e_mult_digits(HashPolicy.BLAKE3)
            )
        ),
    )
    fig("column_step_sums_digits", fmt(round(kishu_fingerprint_step_digits(21, HashPolicy.BLAKE3))))
    guard(
        "column_sum_terms",
        "where a merge verifies a step of 2^18 to 2^24 digits, the grid that costs it fewest digits has columns of the square grid's length or twice it; for one proof a sum has as many terms as exactness allows, or the whole step if that is fewer",
        all(step_shapes[e] - e // 2 in (0, 1) for e in shape_logs)
        and any(step_shapes[e] > e // 2 for e in shape_logs)
        and all(
            kishu_fingerprint_proof_sums(e)
            == FINGERPRINT_INSTANCES * 2 ** (e - min(e, COLUMN_TERMS_LOG_KISHU))
            for e in range(16, 26)
        ),
    )
    guard(
        "column_merge_cost",
        "for a step of 2^21 digits that a merge verifies, the merge's multiplications for the route's weights take more digits than the column sums do, by over three times",
        kishu_fingerprint_step_merge_mults(21, HashPolicy.BLAKE3) * e_mult_digits(HashPolicy.BLAKE3)
        > 3 * kishu_fingerprint_step_digits(21, HashPolicy.BLAKE3),
    )
    fig("fingerprint_factors", fingerprint_factors(FINGERPRINT_INTEGER_BITS))
    fig("fingerprint_primes_log", sig(fingerprint_primes_log(), 3))
    fig(
        "fingerprint_error_bits",
        sig(fingerprint_error_bits(FINGERPRINT_INTEGER_BITS, FINGERPRINT_INSTANCES), 4),
    )
    fig(
        "fingerprint_error_bits_one",
        sig(fingerprint_error_bits(FINGERPRINT_INTEGER_BITS, 1), 3),
    )
    fig(
        "fingerprint_error_bits_own_quotients",
        sig(fingerprint_error_bits(RELATION_RESIDUAL_BITS, FINGERPRINT_INSTANCES), 4),
    )
    fig("tensor_weight_bits", TENSOR_WEIGHT_BITS)
    fig("tensor_integer_bits", fmt(TENSOR_INTEGER_BITS))
    fig(
        "tensor_error_bits",
        sig(fingerprint_error_bits(TENSOR_INTEGER_BITS, FINGERPRINT_INSTANCES), 4),
    )
    fig(
        "tensor_error_bits_fewer",
        sig(fingerprint_error_bits(TENSOR_INTEGER_BITS, FINGERPRINT_INSTANCES - 1), 3),
    )
    fig(
        "tensor_error_bits_shorter",
        sig(
            primes_error_bits(
                TENSOR_INTEGER_BITS, FINGERPRINT_PRIME_BITS - 1, FINGERPRINT_INSTANCES
            ),
            4,
        ),
    )
    fig("fingerprint_target_bits", FINGERPRINT_TARGET_BITS)
    guard(
        "shared_quotient_error",
        "with a weight drawn for each relation, the route's primes test the shared quotient's identity to over 128 bits, and to between one and two bits fewer than they give a relation with its own quotient",
        fingerprint_error_bits(FINGERPRINT_INTEGER_BITS, FINGERPRINT_INSTANCES) > 128
        and 1
        < fingerprint_error_bits(RELATION_RESIDUAL_BITS, FINGERPRINT_INSTANCES)
        - fingerprint_error_bits(FINGERPRINT_INTEGER_BITS, FINGERPRINT_INSTANCES)
        < 2,
    )
    guard(
        "shared_quotient_tensor",
        "with tensor weights, which the model prices, four primes of the route's length test the identity to the target of 128 bits; primes a bit shorter would not, and nor would three of this length",
        FINGERPRINT_INSTANCES == 4
        and fingerprint_error_bits(TENSOR_INTEGER_BITS, FINGERPRINT_INSTANCES)
        >= FINGERPRINT_TARGET_BITS
        == 128
        and primes_error_bits(
            TENSOR_INTEGER_BITS, FINGERPRINT_PRIME_BITS - 1, FINGERPRINT_INSTANCES
        )
        < FINGERPRINT_TARGET_BITS
        and fingerprint_error_bits(TENSOR_INTEGER_BITS, FINGERPRINT_INSTANCES - 1)
        < FINGERPRINT_TARGET_BITS
        and SHARED_QUOTIENT_BITS == TENSOR_INTEGER_BITS - (BITS_PER_VALUE - 1),
    )
    fig("quotient_weight_bits", QUOTIENT_WEIGHT_BITS)
    fig("sinsemilla_chunk_digits", fmt(SINSEMILLA_CHUNK_DIGITS_KISHU))
    fig("sinsemilla_chunk_terms", fmt(SINSEMILLA_CHUNK_PIOP[0] + SINSEMILLA_CHUNK_PIOP[4]))
    fig("sinsemilla_limb_constraints", 2 * SELECTION_LIMBS)
    fig("sinsemilla_limb_terms", 2 ** (SINSEMILLA_CHUNK_BITS // 2) - 1)
    fig("sinsemilla_chunk_nonzeros", fmt(SINSEMILLA_CHUNK_PIOP[5]))
    # What the recovery circuit's Sinsemilla chunks pay for their one table: each chunk's limb
    # constraints have a nonzero for every generator, where a lookup argument would pay for
    # the table once. The chunks are recovery_piop's 160.
    chunk_table = 2 * SELECTION_LIMBS * 2**SINSEMILLA_CHUNK_BITS * DOODADS_PER_NONZERO
    recovery_tables = 160 * chunk_table
    fig("sinsemilla_chunk_table_doodads", fmt(round(chunk_table)))
    fig("recovery_sinsemilla_table_doodads", fmt(round(recovery_tables)))
    recovery_table_shares = [
        recovery_tables
        / doodads(
            APP["recovery"][KISHU_ARITH[KishuMulRoute.FINGERPRINT]][HashPolicy.BLAKE3],
            recovery_piop(KishuMulRoute.FINGERPRINT),
            zk,
        )
        for zk in (False, True)
    ]
    fig("recovery_sinsemilla_table_pct", sig(100 * recovery_table_shares[0], 2))
    fig("recovery_sinsemilla_table_zk_pct", sig(100 * recovery_table_shares[1], 2))
    guard(
        "sinsemilla_table_share_small",
        "the Sinsemilla table's nonzeros over the recovery circuit's chunks are under a fifth of the circuit's doodads by the fingerprint route, with and without zero knowledge",
        max(recovery_table_shares) < 1 / 5,
    )
    for name in CURVE_OPERATIONS:
        for route in MULT_ROUTES:
            mults, widths, _ = curve_counts(name, route)
            fig(f"curve_{name}_mults_{route.value}", fmt(mults))
            if widths:
                fig(f"curve_{name}_windows_{route.value}", sum(widths.values()))
                fig(
                    f"curve_{name}_widths_{route.value}",
                    " and ".join(f"{n} of {w}\u00a0bits" for w, n in widths.items()),
                )
            for zk, suffix in ((False, ""), (True, "_zk")):
                fig(
                    f"curve_{name}_doodads_{route.value}{suffix}",
                    fmt(doodads(*curve_operation(name, route), zk)),
                )
    fig("curve_variable_base_mults_per_bit", VARIABLE_BASE_MULTS_PER_BIT)
    fig("curve_variable_base_incomplete_mults_per_bit", VARIABLE_BASE_INCOMPLETE_MULTS_PER_BIT)
    fig("curve_variable_base_complete_bits", VARIABLE_BASE_COMPLETE_BITS)
    fig("sinsemilla_chunk_mults", SINSEMILLA_CHUNK_MULTS)
    fig("nullifier_poseidon_mults", NULLIFIER_POSEIDON_MULTS)
    fig("recovery_single_additions", RECOVERY[Op.ADDITION])
    recovery_other_mults = ops_field_mults(
        {op: RECOVERY[op] for op in (Op.POSEIDON_PALLAS, Op.ADDITION)},
        RECOVERY_ESTIMATE_WINDOWS,
        False,
    )
    fig("recovery_other_mults", recovery_other_mults)
    fig("recovery_other_mults_pct", round(100 * recovery_other_mults / RECOVERY_MULTS))
    guard(
        "recovery_other_mults",
        "the nullifier's Poseidon and the two single additions are under a tenth of the recovery circuit's multiplications over a prime field",
        0 < recovery_other_mults < RECOVERY_MULTS / 10,
    )
    guard(
        "recovery_mults_by_arithmetization",
        "the recovery circuit's field multiplications are fewest in the Boolean circuits, more in BitZ and in Kishu by the limb route, which are within a fiftieth of each other, more still in Kishu by the fingerprint route, and most at the prime fields' windows of three bits",
        all(recovery_kishu_mults(route) < RECOVERY_MULTS for route in MULT_ROUTES)
        and all(and_logic_recovery_mults(field) < RECOVERY_MULTS for field in AND_LOGIC_ARITHS)
        and and_logic_recovery_mults(Arithmetization.BOOLEAN)
        < min(
            and_logic_recovery_mults(Arithmetization.BITZ),
            recovery_kishu_mults(KishuMulRoute.LIMBS),
        )
        and abs(
            and_logic_recovery_mults(Arithmetization.BITZ)
            / recovery_kishu_mults(KishuMulRoute.LIMBS)
            - 1
        )
        < 0.02
        and max(
            and_logic_recovery_mults(Arithmetization.BITZ),
            recovery_kishu_mults(KishuMulRoute.LIMBS),
        )
        < recovery_kishu_mults(KishuMulRoute.FINGERPRINT),
    )
    for route in MULT_ROUTES:
        fig(f"recovery_kishu_mults_{route.value}", fmt(recovery_kishu_mults(route)))
    fig("recovery_estimate_mults", fmt(RECOVERY_MULTS))
    for field in AND_LOGIC_ARITHS:
        windows = and_logic_windows(field)
        fig(
            f"recovery_{field.value}_windows",
            sum(windows.values()) // RECOVERY_FIXED_BASE_MULTIPLICATIONS,
        )
        fig(
            f"recovery_{field.value}_widths",
            " and ".join(
                f"{n // RECOVERY_FIXED_BASE_MULTIPLICATIONS} of {w}\u00a0bits"
                for w, n in windows.items()
            ),
        )
        fig(f"recovery_{field.value}_mults", fmt(and_logic_recovery_mults(field)))
    fig("max_window_bits", MAX_WINDOW_BITS)
    fig("recovery_estimate_windows", ceil_div(BITS_PER_VALUE, ESTIMATE_WINDOW_BITS))
    fig("estimate_window_bits", ESTIMATE_WINDOW_BITS)
    costs_table = tuple(COSTS_TABLE.values())
    guard(
        "costs_table_order",
        "the rows of the circuits page's costs table are in increasing order of doodads without zero knowledge",
        [doodads(*row) for row in costs_table] == sorted(doodads(*row) for row in costs_table),
    )
    fig("sinsemilla_committed_products", SINSEMILLA_COMMITTED_PRODUCTS)
    fig("mult_coefficients", MULT_COEFFICIENTS)
    fig("mult_carry_bits", MULT_CARRY_BITS)
    fig("fingerprint_instances", FINGERPRINT_INSTANCES)
    fig("column_sum_bits", COLUMN_SUM_BITS)
    fig("blake2b_bits_kishu", fmt(BLAKE2B_BITS_KISHU))
    fig("blake2b_384_bits_kishu", fmt(BLAKE2B_384_BITS_KISHU))
    fig("blake2b_384_piop_terms", fmt(piop_terms(BLAKE2B_384_PIOP)))
    for name, bits, piop, ands, gates in (
        ("sha256", SHA256_BITS, SHA256_PIOP, SHA256_ANDS, SHA256_GATES),
        ("sha512", SHA512_BITS_KISHU, SHA512_PIOP, SHA512_ANDS, SHA512_GATES),
    ):
        fig(f"{name}_bits", fmt(bits))
        fig(f"{name}_piop_terms", fmt(piop_terms(piop)))
        fig(f"{name}_ands", fmt(ands))
        fig(f"{name}_gates", fmt(gates))
    sha256_doodads, sha512_doodads = (
        doodads(SHA256_BITS, SHA256_PIOP),
        doodads(SHA512_BITS_KISHU, SHA512_PIOP),
    )
    fig("sha256_over_blake3_doodads", sig(sha256_doodads / doodads(BLAKE3_BITS, BLAKE3_PIOP)))
    fig(
        "sha512_over_blake2b_doodads",
        sig(sha512_doodads / doodads(BLAKE2B_BITS_KISHU, BLAKE2B_PIOP)),
    )
    guard(
        "sha2_among_the_hashes",
        "in Kishu's doodads a SHA-256 compression costs more than a BLAKE2s one and less than a BLAKE2b one, and a SHA-512 compression more than a BLAKE2b one and less than a Keccak permutation",
        doodads(BLAKE2S_BITS, BLAKE2S_PIOP)
        < sha256_doodads
        < doodads(BLAKE2B_BITS_KISHU, BLAKE2B_PIOP)
        < sha512_doodads
        < doodads(KECCAK_BITS, KECCAK_PIOP),
    )
    fig("blake2b_piop_terms", fmt(piop_terms(BLAKE2B_PIOP)))
    fig("constraint_term_mults", sig(CONSTRAINT_TERM_WORD_MULTS))
    fig("constraint_term_ns", sig(SUMCHECK_BIT_NS, 2))
    base64_ns = statistics.median(AKITA_STAGE1_NS[64])
    fig("akita_range_base64_ns", sig(base64_ns, 3))
    fig(
        "constraint_term_over_range_x",
        sig(CONSTRAINT_TERM_WORD_MULTS / RANGE_PRODUCT_WORD_MULTS, 2),
    )
    guard(
        "constraint_term_over_range",
        "a constraint's product term is charged between twice and three times what a product of the range check is",
        2 < CONSTRAINT_TERM_WORD_MULTS / RANGE_PRODUCT_WORD_MULTS < 3,
    )
    fig("range_base64_over_term_x", round(base64_ns / SUMCHECK_BIT_NS))
    guard(
        "range_base64_over_term",
        "Akita's measured range check at base 64 costs a digit between twelve and twenty times what a constraint's product term is charged",
        12 < base64_ns / SUMCHECK_BIT_NS < 20,
    )
    fig("nonzero_small_mults", NONZERO_SMALL_WORD_MULTS)
    fig("nonzero_field_mults", NONZERO_FIELD_WORD_MULTS)
    per_digit_default = (
        ajtai_per_coefficient(
            LatticeVariant.PASTA_Q64,
            log_n=math.log2(accumulator_coefficients(LatticeVariant.KISHU, 21, 1)),
            digit_max=DIGIT_MAX[LatticeVariant.KISHU],
        )
        / DIGITS[LatticeVariant.PASTA_Q64]
        + BOOL_CHECK["sumcheck"][0]
        + WITNESS_DIGIT_WORD_MULTS
    )
    blake3_64b = BLAKE3_BITS * per_digit_default + piop_word_mults(BLAKE3_PIOP)
    poseidon_64b = FP64_POSEIDON_MULTS * FP64_DIGITS * per_digit_default + piop_word_mults(
        POSEIDON_FP64_PIOP
    )
    fig("blake3_64b_mults", sig(blake3_64b))
    fig("poseidon_64b_mults", sig(poseidon_64b))
    fig("hash_64b_within_pct", round(100 * abs(blake3_64b / poseidon_64b - 1)))
    guard(
        "hash_blake3_dearer_by_under_half",
        "with commitments and constraints charged, BLAKE3 costs between one and a half times and twice what Poseidon over the 64-bit field does per 64 bytes absorbed in Kishu's merge",
        1.5 < blake3_64b / poseidon_64b < 2,
    )
    fig("blake3_piop_terms", fmt(piop_terms(BLAKE3_PIOP)))
    fig("blake3_piop_nonzeros", fmt(BLAKE3_PIOP[1] + BLAKE3_PIOP[5]))
    fig("poseidon_fp64_piop_nonzeros", fmt(POSEIDON_FP64_PIOP[2]))
    fig("app_path_pasta_poseidon", sig(APP["path"][Arithmetization.PASTA][HashPolicy.POSEIDON]))
    fig(
        "app_path_goldilocks_poseidon",
        sig(APP["path"][Arithmetization.FIELD64][HashPolicy.POSEIDON], 3),
    )
    fig("app_path_pasta_blake3", sig(APP["path"][Arithmetization.PASTA][HashPolicy.BLAKE3], 3))
    fig("app_path_boolean", sig(APP["path"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3]))
    fig("app_path_bitz", sig(APP["path"][Arithmetization.BITZ][HashPolicy.BLAKE3], 3))
    guard(
        "path_blake3_any_field",
        "a Merkle path costs the same gates in any prime field with BLAKE3",
        APP["path"][Arithmetization.PASTA][HashPolicy.BLAKE3]
        == APP["path"][Arithmetization.FIELD64][HashPolicy.BLAKE3]
        == APP["path"][Arithmetization.FIELD128][HashPolicy.BLAKE3],
    )
    guard(
        "path_bitz_boolean_equal",
        "a Merkle path costs BitZ as many committed bits as a Boolean circuit has AND gates",
        APP["path"][Arithmetization.BITZ][HashPolicy.BLAKE3]
        == APP["path"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3],
    )
    fig("app_path_kishu", sig(APP["path"][KISHU_ARITHS[0]][HashPolicy.BLAKE3], 3))
    guard(
        "path_gold_field128_equal",
        "the recovery circuit's 64-bit-field and 128-bit Poseidon paths cost the same gates",
        APP["path"][Arithmetization.FIELD64][HashPolicy.POSEIDON]
        == APP["path"][Arithmetization.FIELD128][HashPolicy.POSEIDON],
    )
    fig(
        "ands_per_pasta_gate",
        sig(
            APP["recovery"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3]
            / APP["recovery"][Arithmetization.PASTA][HashPolicy.BLAKE3],
            3,
        ),
    )
    fig("bool_mult_ands", sig((1 + BOOL_REDUCTION) * mult_ands(255)))

    # The hardware wallet's part of the Recovery Statement as applications: the device's own
    # statement, and a leanSPHINCS verifier with each of three hashes (the Transaction prover
    # section).
    fig("flock_akita_per_bit", sig(flock_akita_per_bit))
    fig("app_qk_gates", sig(APP["qk"][Arithmetization.PASTA][HashPolicy.BLAKE3], 3))
    fig("app_qk_boolean", sig(APP["qk"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3], 3))
    fig("app_qk_bits", fmt(round(APP["qk"][KISHU_ARITHS[0]][HashPolicy.BLAKE3])))
    fig("leansphincs_keccak_calls", LEANSPHINCS_VERIFY[ApplicationHash.KECCAK])
    fig("leansphincs_blake2s_calls", LEANSPHINCS_VERIFY[ApplicationHash.BLAKE2S])
    fig("leansphincs_blake3_calls", LEANSPHINCS_VERIFY[ApplicationHash.BLAKE3])
    fig("leansphincs_sig_bytes", fmt(LEANSPHINCS_SIG_BYTES))
    fig("bonsai_rev", BONSAI_REVISION)
    fig("bonsai_sig_bytes", fmt(BONSAI_SIG_BYTES))
    fig("bonsai_layer_steps", BONSAI_LAYER_STEPS)
    fig("bonsai_chain_steps", BONSAI_LAYERS * BONSAI_LAYER_STEPS)
    fig("bonsai_tree_parents", BONSAI_FORS_TREES * BONSAI_FORS_HEIGHT + BONSAI_TREE_LEVELS)
    fig("bonsai_sha256_compressions", sum(BONSAI_SHA256.values()))
    fig("bonsai_sha512_compressions", sum(BONSAI_SHA512.values()))
    fig(
        "bonsai_sha256_digits",
        millions(sum(n * sha2_bits(64, 32, 1, w) for w, n in BONSAI_SHA256.items())),
    )
    fig(
        "bonsai_sha512_digits",
        millions(sum(n * sha2_bits(80, 64, 2, w) for w, n in BONSAI_SHA512.items())),
    )
    fig("bonsai_signature_bits", fmt(8 * BONSAI_SIG_BYTES))
    fig("bonsai_signature_tribits", fmt(word_digits(8 * BONSAI_SIG_BYTES)))
    fig("bonsai_blake2s_compressions", sum(BONSAI_BLAKE2S.values()))
    fig("bonsai_blake2b_compressions", sum(BONSAI_BLAKE2B.values()))
    fig("bonsai_lite_blake2s_compressions", sum(BONSAI_LITE_BLAKE2S.values()))
    fig("bonsai_lite_blake2b_compressions", sum(BONSAI_LITE_BLAKE2B.values()))
    fig("bonsai_lite_context_bytes", BONSAI_LITE_CONTEXT_BYTES)
    # Bonsai Lite's parameters, as its page's table and prose have them.
    fig("bonsai_lite_node_bytes", BONSAI_LITE_NODE)
    fig("bonsai_lite_node_bits", 8 * BONSAI_LITE_NODE)
    fig("bonsai_lite_key_bytes", 2 * BONSAI_LITE_NODE)
    fig("bonsai_lite_fors", f"{BONSAI_LITE_FORS_TREES} trees of height {BONSAI_LITE_FORS_HEIGHT}")
    fig(
        "bonsai_lite_layers",
        "heights " + " and ".join(str(height) for height in reversed(BONSAI_LITE_HEIGHTS)),
    )
    fig("bonsai_lite_zero_bits", BONSAI_LITE_ZERO_BITS)
    fig("bonsai_lite_chains", BONSAI_LITE_CHAINS)
    fig("bonsai_lite_digit_sum", BONSAI_LITE_DIGIT_SUM)
    fig("bonsai_lite_layer_steps", BONSAI_LITE_LAYER_STEPS)
    fig("bonsai_lite_sig_bytes", fmt(BONSAI_LITE_SIG_BYTES))
    fig("bonsai_lite_signature_tribits", fmt(word_digits(8 * BONSAI_LITE_SIG_BYTES)))
    fig("bonsai_lite_narrow_words", ceil_div(8 * BONSAI_LITE_NODE, 32))
    fig("bonsai_lite_wide_words", ceil_div(8 * BONSAI_LITE_NODE, 64))
    for kind in ("chain_step", "fors_leaf", "digit_hash", "parent", "one_time_key"):
        fig(f"bonsai_lite_calls_{kind}", BONSAI_LITE_CALLS[kind][1])
    for kind in ("fors_roots", "one_time_key"):
        fig(f"bonsai_lite_each_{kind}", BONSAI_LITE_CALLS[kind][2])
    fig(
        "bonsai_blake2s_digits",
        millions(
            sum(n * blake_units(HashUnit.BITS, "blake2s", w) for w, n in BONSAI_BLAKE2S.items())
        ),
    )
    fig(
        "bonsai_blake2b_digits",
        millions(
            sum(n * blake_units(HashUnit.BITS, "blake2b", w) for w, n in BONSAI_BLAKE2B.items())
        ),
    )
    fig("blincs_rev", BLINCS_REVISION)
    fig("blincs_sig_bytes", fmt(BLINCS_SIG_BYTES))
    fig("blincs_verify_fixed", BLINCS_VERIFY_FIXED)
    fig("blincs_layer_steps_max", fmt(BLINCS_LAYER_STEPS_MAX))
    fig("blincs_layer_steps_mean", sig(BLINCS_LAYER_STEPS_MEAN, 4))
    fig("blincs_verify_max", fmt(BLINCS_VERIFY_MAX))
    fig("blincs_verify_mean", fmt(round(BLINCS_VERIFY_MEAN)))
    fig(
        "blincs_over_leansphincs",
        sig(BLINCS_VERIFY_MAX / LEANSPHINCS_VERIFY[ApplicationHash.BLAKE3]),
    )
    guard(
        "blincs_verifier_dearer",
        "BLINCS's verifier at its largest count is over twenty times leanSPHINCS's compressions of BLAKE3, and nearly twice its own mean",
        BLINCS_VERIFY_MAX > 20 * LEANSPHINCS_VERIFY[ApplicationHash.BLAKE3]
        and 1.8 < BLINCS_VERIFY_MAX / BLINCS_VERIFY_MEAN < 2,
    )
    fig("leansphincs_ethereum_perms", LEANSPHINCS_ETHEREUM_PERMS)
    # The CAPSS page: the paper's figures, and the Kishu estimates at the model's rates.
    fig("capss_short_bytes_min", fmt(min(CAPSS_BYTES.values())))
    fig("capss_fast_bytes_max", fmt(max(CAPSS_BYTES.values())))
    fig("capss_r1cs_min", fmt(min(CAPSS_R1CS.values())))
    fig("capss_r1cs_max", fmt(max(CAPSS_R1CS.values())))
    fig("capss_anemoi_default_bytes", fmt(CAPSS_BYTES["anemoi3_default"]))
    fig("capss_anemoi_default_r1cs", fmt(CAPSS_R1CS["anemoi3_default"]))
    fig("capss_poseidon_default_bytes", fmt(CAPSS_BYTES["poseidon3_default"]))
    fig("capss_poseidon_default_r1cs", fmt(CAPSS_R1CS["poseidon3_default"]))
    fig("capss_verify_calls", CAPSS_ANEMOI_CALLS["verify"])
    fig("capss_sign_calls", sig(CAPSS_ANEMOI_CALLS["sign"], 3))
    fig("capss_poseidon_verify_calls", CAPSS_POSEIDON_CALLS["verify"])
    fig("capss_poseidon_sign_calls", sig(CAPSS_POSEIDON_CALLS["sign"], 2))
    fig("capss_goldilocks_bytes", fmt(CAPSS_GOLDILOCKS["bytes"]))
    fig("capss_goldilocks_sign_ms", CAPSS_GOLDILOCKS["sign_ms"])
    fig("capss_goldilocks_verify_ms", CAPSS_GOLDILOCKS["verify_ms"])
    fig("capss_goldilocks_r1cs_min", fmt(CAPSS_GOLDILOCKS_R1CS[0]))
    fig("capss_goldilocks_r1cs_max", fmt(CAPSS_GOLDILOCKS_R1CS[1]))
    fig("capss_bn254_sign_ms", fmt(CAPSS_BN254_SIGN_MS))
    fig("capss_field_factor", CAPSS_FIELD_FACTOR)
    fig("capss_kishu_digits_est", millions(CAPSS_GOLDILOCKS_R1CS[1] * FP64_DIGITS, 2))
    capss_verify_64 = CAPSS_POSEIDON_CALLS["verify"] * CAPSS_FIELD_FACTOR
    fig(
        "capss_kishu_poseidon_digits_est",
        millions(capss_verify_64 * FP64_POSEIDON_MULTS * FP64_DIGITS, 3),
    )
    capss_sign_64 = CAPSS_POSEIDON_CALLS["sign"] * CAPSS_FIELD_FACTOR
    fig("capss_kishu_poseidon_sign_calls", sig(capss_sign_64, 2))
    fig(
        "capss_device_sign_s_est",
        sig(capss_sign_64 * FP64_POSEIDON_MULTS / DEVICE_WORD_MULTS_PER_S["mcu"], 2),
    )
    # A CAPSS signer's Merkle trees held in memory, taken at 2^12 leaves of 32 bytes, between
    # the paper's 2^10 and 2^14.
    CAPSS_TREE_LEAVES_LOG, CAPSS_LEAF_BYTES = 12, 32
    fig("capss_tree_kbytes", kb(2**CAPSS_TREE_LEAVES_LOG * CAPSS_LEAF_BYTES))
    fig("keccak_bits", fmt(KECCAK_BITS))
    fig("keccak_piop_terms", fmt(piop_terms(KECCAK_PIOP)))
    fig("keccak_round_lanes", KECCAK_ROUND_LANES)
    fig("keccak_rounds", KECCAK_ROUNDS)
    fig("blake2s_bits", fmt(BLAKE2S_BITS))
    fig("blake2s_piop_terms", fmt(piop_terms(BLAKE2S_PIOP)))
    keccak_kishu = APP["leansphincs_keccak"][KISHU_ARITHS[0]][HashPolicy.BLAKE3]
    blake2s_kishu = APP["leansphincs_blake2s"][KISHU_ARITHS[0]][HashPolicy.BLAKE3]
    blake3_kishu = APP["leansphincs_blake3"][KISHU_ARITHS[0]][HashPolicy.BLAKE3]
    fig("app_leansphincs_keccak_kishu", millions(keccak_kishu, 3))
    fig("app_leansphincs_blake2s_kishu", millions(blake2s_kishu, 3))
    fig("app_leansphincs_blake3_kishu", millions(blake3_kishu, 3))
    fig("leansphincs_keccak_over_blake2s", sig(keccak_kishu / blake2s_kishu))
    fig("leansphincs_blake3_of_blake2s_pct", round(100 * blake3_kishu / blake2s_kishu))
    guard(
        "leansphincs_blake3_cheaper",
        "the leanSPHINCS verifier with BLAKE3 costs about seven tenths of the one with BLAKE2s in Kishu's digits",
        0.65 <= blake3_kishu / blake2s_kishu <= 0.75,
    )
    fig(
        "leansphincs_keccak_over_blake2s_boolean",
        sig(
            APP["leansphincs_keccak"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3]
            / APP["leansphincs_blake2s"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3]
        ),
    )
    guard(
        "leansphincs_keccak_dearer",
        "the leanSPHINCS verifier with Keccak-256 costs between five and eight times the one with BLAKE2s in Kishu's digits",
        5 <= keccak_kishu / blake2s_kishu <= 8,
    )
    for app in ("qk", "leansphincs_blake2s", "leansphincs_keccak", "leansphincs_blake3"):
        p, w = kishu_best(app, zk=True)
        fig(f"tx_{app}_kishu_zk_s", secs(w))
        fig(f"tx_{app}_kishu_zk_rank", tex_step(step_rank_text(p)))
        if app == "qk":
            # The transaction that a wallet's user makes: the recovery circuit with the
            # wallet's leaf taken in.
            wallet_configuration, wallet_work = kishu_best("recovery_wallet", zk=True)
            _, alone = kishu_best("recovery", zk=True)
            wallet_parts = tx_parts(wallet_configuration, "recovery_wallet", HashPolicy.BLAKE3)
            assert sum(wallet_parts.values()) == wallet_work
            fig("tx_recovery_wallet_kishu_zk_s", secs(wallet_work))
            fig("tx_recovery_wallet_kishu_zk_rank", tex_step(step_rank_text(wallet_configuration)))
            fig(
                "tx_recovery_wallet_kishu_zk_steps",
                tx_steps(wallet_configuration, "recovery_wallet", HashPolicy.BLAKE3),
            )
            fig("tx_recovery_wallet_over_alone_pct", round(100 * (wallet_work / alone - 1)))
            fig("tx_recovery_wallet_merge_s", secs(wallet_parts["merges"]))
            fig("tx_recovery_wallet_fold_leaf_s", secs(wallet_configuration["fold_leaf"]))
            guard(
                "wallet_handoff_costs",
                "a zero-knowledge Kishu recovery transaction that takes in a wallet's leaf costs between 10% and 30% more than the recovery transaction alone, and the merge is more than half of the difference",
                1.1 < wallet_work / alone < 1.3
                and wallet_parts["merges"] > (wallet_work - alone) / 2,
            )
            parts = tx_parts(p, app, HashPolicy.BLAKE3)
            assert sum(parts.values()) == w
            merges, circuit = parts["merges"], parts["application"] + parts["piop"]
            fig("tx_qk_kishu_zk_merges_pct", sig(100 * merges / w, 3))
            fig("tx_qk_kishu_zk_fold_pct", sig(100 * parts["fold"] / w, 3))
            fig("tx_qk_kishu_zk_circuit_pct", sig(100 * circuit / w, 3))
            guard(
                "qk_merge_and_fold",
                "the merge is over three quarters of Kishu's zero-knowledge transaction for the device's statement alone, and the merge, the masking fold, and the circuit are all of it",
                merges / w > 0.75 and merges + parts["fold"] + circuit == w,
            )
            qk_fold = app_fold(p, app)

    # The wallet's own share of the device statement with the host proving the handoff (the
    # constants' comment): its digits, its online and idle work, the response's size, and the
    # times on the assumed devices and link.
    leaf = APP["qk"][KISHU_ARITHS[0]][HashPolicy.BLAKE3]
    # The chapter's figures are at the page's default floor; the other floor's padding is quoted.
    padding = HIDING_PADDING_BITS[DEFAULT_FLOOR]

    # The device's vector is the leaf's bits, the padding bits, and the digits of the
    # sum-check masking coefficients (the comment at RANDOMNESS_TAIL_LOG2). The base taken for
    # the coefficients is the one of least response among those that keep the vector's masked
    # matrix at the padding sweep's rows.
    def device_vector(floor):
        """The device's vector at `floor`: its digits, the log of the bound on its ℓ2 norm,
        its mask elements, their base and digits, its matrix's cost a digit and rows, and its
        response's bits a coordinate and bytes."""
        pad = HIDING_PADDING_BITS[floor]
        best = None
        for base in MASK_ELEMENT_BASES:
            # The two sum-checks run over the whole vector, whose length includes the digits of
            # their own masking coefficients, so the rounds are the least that are consistent.
            rounds = math.ceil(math.log2(leaf + pad))
            while True:
                mask_elements = 2 * rounds * (SUMCHECK_MASK_DEGREE + 1)
                digits = leaf + pad + mask_elements * element_digits(base)
                if math.ceil(math.log2(digits)) == rounds:
                    break
                rounds = math.ceil(math.log2(digits))
            # The leaf's digits at their worst case: a one in every bit, and the constant
            # digit, a tribit committed as -3, taken to be among them.
            randomness = randomness_square_bound(base, mask_elements, pad)
            log_l2 = math.log2(leaf - 1 + 9 + randomness) / 2
            cost, rank_, degree_, _ = accumulation_matrix(
                LatticeVariant.PASTA_Q64, floor, masked_log_beta_inf_l2(log_l2), math.log2(digits)
            )
            z_bits = math.ceil(
                math.log2(MASK_TAIL)
                + math.log2(MASK_ALPHA)
                + math.log2(challenge_l1(floor))
                + log_l2
            )
            vector = dict(
                digits=digits,
                log_l2=log_l2,
                mask_elements=mask_elements,
                base=base,
                element_digits=element_digits(base),
                cost=cost,
                rows=rank_ * degree_,
                z_bits=z_bits,
                z_bytes=digits * z_bits / 8,
            )
            DEVICE_VECTOR_CANDIDATES.setdefault(floor, {})[base] = vector | dict(
                randomness_square_bound=randomness
            )
            if vector["rows"] != HIDING_PADDING_SWEEP_ROWS[floor]:
                continue
            if best is None or vector["z_bytes"] < best["z_bytes"]:
                best = vector
        if best is None:
            raise ValueError(
                f"no mask-element base keeps the device's matrix at the sweep's rows at {floor}"
            )
        return best

    device = device_vector(DEFAULT_FLOOR)
    device_digits, device_log_l2 = device["digits"], device["log_l2"]
    mask_elements, matrix_cost = device["mask_elements"], device["cost"]
    device_rows = {floor: device_vector(floor)["rows"] for floor in HIDING_PADDING_SWEEP_ROWS}
    element_base_by_floor = {floor: device_vector(floor)["base"] for floor in LOWER_FLOORS}
    # The leaf is committed under the masked matrix for the device's own vector.
    masked_digit = matrix_cost * WORD_MULTS[LatticeVariant.PASTA_Q64]
    # The Booleanity check is on the leaf's and the padding's bits; the mask elements' digits
    # are under no range claim. The leaf's digits are built from the circuit's values, as a
    # step's are; the padding and the mask elements are sampled.
    device_online = (
        device_digits * masked_digit
        + leaf * WITNESS_DIGIT_WORD_MULTS
        + (leaf + padding) * BOOL_CHECK["sumcheck"][0]
        + piop_word_mults(BLAKE3_PIOP)
        + device_digits
    )
    device_idle = (
        mask_attempts(log_n=math.log2(device_digits))
        * device_digits
        * (MASK_SAMPLE_WORD_MULTS + masked_digit)
    )
    z_bits, z_bytes = device["z_bits"], device["z_bytes"]
    fig("qk_sumcheck_mask_elements", mask_elements)
    fig("qk_device_element_digits", device["element_digits"])
    fig("qk_device_element_base", device["base"])
    guard(
        "device_element_digit_sets",
        "the device's sum-check mask elements are written in base 5 at the two lower floors, the base of least response among those that keep its matrix at the padding sweep's rows",
        element_base_by_floor == {128: 5, 147: 5},
    )
    guard(
        "device_randomness_tail",
        "the wallet's randomness exceeds the bound on its squared norm with probability at most 2^-128",
        RANDOMNESS_TAIL_LOG2 == -128,
    )
    fig("hiding_padding_bits", fmt(padding))
    fig("hiding_padding_bits_128", fmt(HIDING_PADDING_BITS[128]))
    # The device's masked matrix at each floor's padding, and the note's leftover-hash padding
    # at its rows.
    statistical_padding = device_rows[DEFAULT_FLOOR] * 64 + 256
    fig("qk_device_matrix_rows", fmt(device_rows[DEFAULT_FLOOR]))
    fig("hiding_padding_attack_bits", round(HIDING_PADDING_SWEEP[padding]))
    fig("hiding_padding_attack_bits_128", round(HIDING_PADDING_SWEEP[HIDING_PADDING_BITS[128]]))
    fig("hiding_padding_attack_bits_1385", round(HIDING_PADDING_ATTACK_BITS[1385]))
    level_padding = HIDING_PADDING_BITS[LEVEL3_FLOOR]
    fig("hiding_padding_bits_level3", fmt(level_padding))
    fig("hiding_padding_bytes_level3", level_padding // 8)
    fig("hiding_padding_rows_level3", fmt(HIDING_PADDING_SWEEP_ROWS[LEVEL3_FLOOR]))
    fig("hiding_padding_attack_bits_level3", sig(HIDING_PADDING_SWEEP_2048[level_padding], 4))
    fig("hiding_padding_attack_bits_2048", round(HIDING_PADDING_ATTACK_BITS[2048]))
    fig("hiding_padding_least_bytes_level3", HIDING_PADDING_LEAST_BITS[LEVEL3_FLOOR] // 8)
    fig("hiding_padding_primal_bits_level3", sig(HIDING_PADDING_LEVEL3_PRIMAL_BITS, 4))
    # The table of the three paddings in the hardware-wallets note.
    for f, rows in HIDING_PADDING_SWEEP_ROWS.items():
        fig(f"hiding_padding_table_rows_{f}", fmt(rows))
        fig(
            f"hiding_padding_table_padding_{f}",
            f"{fmt(HIDING_PADDING_BITS[f])}\u00a0bits<br>({HIDING_PADDING_BITS[f] // 8}\u00a0bytes)",
        )
        fig(
            f"hiding_padding_table_attack_{f}",
            f"$2^{{{HIDING_PADDING_SWEEPS[rows][HIDING_PADDING_BITS[f]]:.1f}}}$",
        )
        # The handoff at the floor: the masked response for the floor's vector, at the width
        # that the floor's fold challenge gives.
        fig(f"hiding_padding_table_handoff_{f}", kb(device_vector(f)["z_bytes"], 3))
    guard(
        "hiding_padding_secure",
        "the device's matrix has its floor's sweep's rows, 1,024 at the two lower floors and 2,048 at the 170-bit floor; each floor's padding is a whole number of bytes whose cheapest attack reaches the floor, the least such on the grid at the two lower floors, the grid's previous point falling short, and two bytes above the least at the 170-bit floor, where the primal attack reaches 200 bits; at the note's 1,385 rows 5,000 bits reach the 128-bit floor alone, and at 2,048 rows not even that",
        all(rows == HIDING_PADDING_SWEEP_ROWS[f] for f, rows in device_rows.items())
        and all(
            HIDING_PADDING_BITS[f] % 8 == 0
            and HIDING_PADDING_SWEEPS[rows][HIDING_PADDING_BITS[f]] >= f
            and max(
                a
                for b, a in HIDING_PADDING_SWEEPS[rows].items()
                if b < HIDING_PADDING_LEAST_BITS[f]
            )
            < f
            for f, rows in HIDING_PADDING_SWEEP_ROWS.items()
        )
        and all(HIDING_PADDING_BITS[f] == HIDING_PADDING_LEAST_BITS[f] for f in LOWER_FLOORS)
        and HIDING_PADDING_BITS[LEVEL3_FLOOR] == HIDING_PADDING_LEAST_BITS[LEVEL3_FLOOR] + 16
        and HIDING_PADDING_LEVEL3_PRIMAL_BITS >= 200
        and 128 <= HIDING_PADDING_ATTACK_BITS[1385] < max(LOWER_FLOORS)
        and HIDING_PADDING_ATTACK_BITS[2048] < 128,
    )
    fig("hiding_padding_statistical_kbits", round(statistical_padding / 1000))
    fig("hiding_padding_statistical_over_statement", sig(statistical_padding / leaf))
    fig("qk_device_digits", fmt(round(device_digits)))
    fig("qk_device_online_ms", millis(device_online))
    fig("qk_device_idle_ms", millis(device_idle))
    fig("qk_device_z_bits", z_bits)
    fig("qk_device_z_kbytes", kb(z_bytes))
    # The witness packed: the leaf's and the padding's bits, and the mask elements at a
    # value's bits each.
    fig(
        "qk_device_witness_kbytes",
        kb((leaf + padding + mask_elements * FP64_BITS) / 8),
    )
    fig("device_mcu_rate", f"{sig(DEVICE_WORD_MULTS_PER_S['mcu'] / 1e6, 1)}\u00a0million")
    fig("device_se_rate", f"{sig(DEVICE_WORD_MULTS_PER_S['secure_element'] / 1e6, 1)}\u00a0million")
    fig("qk_device_mcu_s", sig(device_online / DEVICE_WORD_MULTS_PER_S["mcu"]))
    fig(
        "qk_device_secure_element_s", sig(device_online / DEVICE_WORD_MULTS_PER_S["secure_element"])
    )
    # The wallet's memory, an ESTIMATE from the protocol's shape, not from an implementation.
    # It holds the mask, which the response overwrites; the packed witness; the two commitments
    # being accumulated, a 64-bit coefficient for each of the matrix's rows; and working
    # buffers for the matrix products, taken as WALLET_MATRIX_BUFFERS vectors of that size.
    # Its two sum-checks run one after the other. A prover that runs in the time charged above
    # keeps, after the first round, WALLET_SUMCHECK_TABLES tables (the equality weights and two
    # factors) of half the vector's padded length, an element of the extension each. Where
    # those do not fit, the prover streams its first rounds: a streamed round keeps no table
    # and recomputes its sums in one pass over the whole vector, and the prover switches to
    # tables at the first round whose tables fit. A device that cannot hold even the mask
    # regenerates it from a seed, which takes two sampling passes more, for the rejection test
    # and for writing the response out.
    WALLET_MATRIX_BUFFERS = 3
    WALLET_SUMCHECK_TABLES = 3
    wallet_fixed = dict(
        mask=z_bytes,
        witness=(leaf + padding + mask_elements * FP64_BITS) / 8,
        commitments=2 * device["rows"] * FP64_BITS / 8,
        buffers=WALLET_MATRIX_BUFFERS * device["rows"] * FP64_BITS / 8,
    )
    wallet_rounds = math.ceil(math.log2(device_digits))
    wallet_sumcheck_work = (leaf + padding) * BOOL_CHECK["sumcheck"][0] + piop_word_mults(
        BLAKE3_PIOP
    )

    def wallet_tables(streamed):
        """The sum-check tables' bytes after `streamed` rounds without tables."""
        return (
            WALLET_SUMCHECK_TABLES
            * 2 ** (wallet_rounds - 1 - streamed)
            * CLAIM_BYTES[LatticeVariant.KISHU]
        )

    def wallet_sumcheck_passes(streamed):
        """The sum-checks' work with `streamed` rounds streamed, over the time-optimal
        prover's: a round with tables touches its table, which halves each round, and a
        streamed round touches the whole vector."""
        full = 2**wallet_rounds
        return (streamed * full + 2 ** (wallet_rounds - streamed + 1) - 2) / (2 * full - 2)

    def wallet_in(ram, seeded=False):
        """The wallet in `ram` bytes: its memory, the rounds it streams, and its online work,
        with the mask held or regenerated from a seed; None where it does not fit."""
        fixed = sum(v for part, v in wallet_fixed.items() if not (seeded and part == "mask"))
        for streamed in range(wallet_rounds):
            if fixed + wallet_tables(streamed) <= ram:
                return dict(
                    memory=fixed + wallet_tables(streamed),
                    streamed=streamed,
                    online=device_online
                    + (wallet_sumcheck_passes(streamed) - 1) * wallet_sumcheck_work
                    + (2 * device_digits * MASK_SAMPLE_WORD_MULTS if seeded else 0),
                )
        return None

    # The devices' memory: the Keystone 3 Pro's MH1903 has 1 MiB of SRAM, of which about
    # 200 kbytes is ASSUMED free for the wallet; the ST33K1M5 of the Ledger devices has 64 KiB of
    # user RAM (its data brief), shared with the operating system, an app's part not found.
    KIB = 1024
    KEYSTONE_FREE_RAM = 200_000
    ST33_USER_RAM = 64 * KIB
    wallet_fixed_bytes = sum(wallet_fixed.values())
    fig("wallet_commitments_kbytes", kb(wallet_fixed["commitments"], 3))
    fig("wallet_buffers_kbytes", kb(wallet_fixed["buffers"], 3))
    fig("wallet_fixed_kbytes", kb(wallet_fixed_bytes))
    fig("wallet_tables_kbytes", kb(wallet_tables(0)))
    fig("wallet_full_kbytes", kb(wallet_fixed_bytes + wallet_tables(0)))
    fig("wallet_rounds", wallet_rounds)
    fig("wallet_sumcheck_tables", WALLET_SUMCHECK_TABLES)
    keystone = wallet_in(KEYSTONE_FREE_RAM)
    fig("keystone_ram_kbytes", kb(KEYSTONE_FREE_RAM))
    fig("keystone_streamed", keystone["streamed"])
    fig("keystone_memory_kbytes", kb(keystone["memory"]))
    fig("keystone_online_s", sig(keystone["online"] / DEVICE_WORD_MULTS_PER_S["mcu"]))
    ledger = wallet_in(ST33_USER_RAM, seeded=True)
    least = sum(v for part, v in wallet_fixed.items() if part != "mask") + wallet_tables(
        wallet_rounds - 1
    )
    # The Trezor Safe 3, 5, and 7 run their firmware on an STM32U5, a Cortex-M33 at up to 160 MHz, a core of
    # the same generation as the ST33K1M5's Cortex-M35P at 63 MHz. So its rate is taken as the
    # secure element's scaled by the clocks. The exact part and its RAM are not confirmed; the
    # memory free for the wallet is ASSUMED to be the Keystone's.
    ST33_CLOCK_MHZ, STM32U5_CLOCK_MHZ = 63, 160
    trezor_rate = DEVICE_WORD_MULTS_PER_S["secure_element"] * STM32U5_CLOCK_MHZ / ST33_CLOCK_MHZ
    TREZOR_FREE_RAM = KEYSTONE_FREE_RAM
    trezor = wallet_in(TREZOR_FREE_RAM)
    fig("trezor_rate", f"{sig(trezor_rate / 1e6, 2)}\u00a0million")
    fig("trezor_ram_kbytes", kb(TREZOR_FREE_RAM))
    fig("trezor_streamed", trezor["streamed"])
    fig("trezor_memory_kbytes", kb(trezor["memory"]))
    fig("trezor_online_s", sig(trezor["online"] / trezor_rate))
    fig("trezor_idle_s", sig(device_idle / trezor_rate))
    fig("st33_user_ram_kib", ST33_USER_RAM // KIB)
    fig("wallet_least_kbytes", kb(least))
    fig(
        "ledger_least_online_s",
        sig(wallet_in(least, seeded=True)["online"] / DEVICE_WORD_MULTS_PER_S["secure_element"]),
    )
    guard(
        "wallet_memory_fits",
        "the wallet's time-optimal prover needs more memory than the Keystone's assumed 200 kbytes, where it fits with the mask held and its first rounds streamed; on the ST33K1M5's 64 KiB it fits only with the mask regenerated from a seed, and its least memory is over half of that chip's",
        wallet_fixed_bytes + wallet_tables(0) > KEYSTONE_FREE_RAM
        and keystone is not None
        and keystone["streamed"] > 0
        and wallet_in(ST33_USER_RAM) is None
        and ledger is not None
        and least > ST33_USER_RAM / 2,
    )
    fig("qk_device_idle_mcu_s", sig(device_idle / DEVICE_WORD_MULTS_PER_S["mcu"]))
    fig(
        "qk_device_idle_secure_element_s",
        sig(device_idle / DEVICE_WORD_MULTS_PER_S["secure_element"]),
    )
    fig("device_link_kbytes_s", round(DEVICE_LINK_BYTES_PER_S["measured"] / 1000))
    fig("qk_device_link_s", sig(z_bytes / DEVICE_LINK_BYTES_PER_S["measured"]))
    fig("qk_device_link_pipelined_s", sig(z_bytes / DEVICE_LINK_BYTES_PER_S["pipelined"]))
    fig("qk_device_share_pct", round(100 * device_online / qk_fold))
    guard(
        "qk_device_share_small",
        "with the host proving the handoff, the wallet's online work for the device statement is under a fifth of the handoff fold the measure charges the user",
        device_online < qk_fold / 5,
    )

    # For the hardware wallets page: the response's information-content floor (the leaf alone,
    # no padding and no masking elements), a succinct Kishu proof of the leaf at the least step rank
    # that holds it (one circuit, the opening at the planner's floor), the signature sizes, and
    # the loss of the collision-resistance reduction for the signature of knowledge.
    floor_log_sigma = math.log2(MASK_ALPHA) + math.log2(MASK_CHALLENGE_L1) + math.log2(leaf) / 2
    z_floor_bytes = leaf * math.ceil(math.log2(MASK_TAIL) + floor_log_sigma) / 8
    min_step_rank = math.ceil(math.log2(leaf))
    groups = STAGES + 1
    succinct = (
        akita_bytes(
            LatticeVariant.FP64,
            groups - 1,
            min_step_rank - math.log2(DIGITS[LatticeVariant.FP64]),
        )
        + groups * 128
        + 2 * groups * 32
        + 4
        + CLAIM_BYTES[LatticeVariant.KISHU]
        + BOOL_CHECK["sumcheck"][1]
    )
    fig("qk_z_floor_kbytes", kb(z_floor_bytes))
    fig("qk_min_rank", min_step_rank)
    fig("qk_succinct_proof_kbytes", kb(succinct))
    fig("qr_fragment_bytes", QR_FRAGMENT_BYTES)
    fig("qr_frames_per_s", QR_FRAMES_PER_S)
    fig("qr_kbytes_per_s", sig(QR_FRAGMENT_BYTES * QR_FRAMES_PER_S / 1000, 1))
    fig("qk_qr_current_s", sig(z_bytes / (QR_FRAGMENT_BYTES * QR_FRAMES_PER_S)))
    fig("qr_dense_fragment_bytes", QR_DENSE_FRAGMENT_BYTES)
    fig("qk_qr_dense_s", sig(z_bytes / (QR_DENSE_FRAGMENT_BYTES * QR_FRAMES_PER_S)))
    fig("qr_max_fragment_bytes", fmt(QR_MAX_FRAGMENT_BYTES))
    fig("qk_qr_max_s", sig(z_bytes / (QR_MAX_FRAGMENT_BYTES * QR_FRAMES_PER_S)))
    guard(
        "qk_qr_channel_too_big",
        "the leaf's masked response with no padding and no masking elements, and a succinct proof of the leaf, are each at least three times the largest leanSPHINCS signature",
        min(z_floor_bytes, succinct) >= 3 * LEANSPHINCS_ETHEREUM_BYTES,
    )
    fig("leansphincs_layered_sig_bytes", fmt(LEANSPHINCS_LAYERED_SIG_BYTES))
    fig("leansphincs_layered_keccak_calls", LEANSPHINCS_LAYERED_VERIFY[ApplicationHash.KECCAK])
    fig("leansphincs_layered_blake2s_calls", LEANSPHINCS_LAYERED_VERIFY[ApplicationHash.BLAKE2S])
    fig("leansphincs_ethereum_bytes", fmt(LEANSPHINCS_ETHEREUM_BYTES))
    fig("leansphincs_grind", fmt(LEANSPHINCS_GRIND))
    fig("leansphincs_lifetime", fmt(LEANSPHINCS_LIFETIME))
    fig(
        "leansphincs_grind_keccak_s",
        sig(LEANSPHINCS_GRIND / LEDGER_HASH_PER_S[ApplicationHash.KECCAK]),
    )
    fig(
        "leansphincs_grind_blake2s_s",
        sig(LEANSPHINCS_GRIND / LEDGER_HASH_PER_S[ApplicationHash.BLAKE2S]),
    )
    # The table of the pruned key's choices in the hardware-wallets note.
    fig("leansphincs_security_bits", LEANSPHINCS_SECURITY_BITS)
    fig("leansphincs_tree_height", LEANSPHINCS_TREE_HEIGHT)
    fig("leansphincs_table_sig", f"{fmt(LEANSPHINCS_SIG_BYTES)}\u00a0bytes")
    for b, lifetime in LEANSPHINCS_PRUNED_LIFETIME.items():
        grind = 2 ** (LEANSPHINCS_TREE_HEIGHT - b)
        fig(f"leansphincs_b{b}_lifetime", large_count(lifetime))
        keygen = LEANSPHINCS_KEYGEN_COMPRESSIONS[b]
        fig(
            f"leansphincs_b{b}_keygen",
            f"{large_count(keygen)}\u00a0compressions<br>({duration(keygen / LEDGER_HASH_PER_S[ApplicationHash.BLAKE2S])})",
        )
        fig(
            f"leansphincs_b{b}_grind",
            f"{fmt(grind)}\u00a0compressions<br>({sig(grind / LEDGER_HASH_PER_S[ApplicationHash.BLAKE2S])}\u00a0s)"
            if grind > 1
            else "none",
        )
    guard(
        "leansphincs_pruning_table",
        "the pruned key's grind and proved lifetime that the page prices are the table's row for a kept subtree of height 12, and a taller kept subtree has a longer proved lifetime, a longer key generation, and a shorter grind",
        LEANSPHINCS_GRIND == 2 ** (LEANSPHINCS_TREE_HEIGHT - 12)
        and LEANSPHINCS_PRUNED_LIFETIME[12] == LEANSPHINCS_LIFETIME
        and all(
            LEANSPHINCS_PRUNED_LIFETIME[a] > LEANSPHINCS_PRUNED_LIFETIME[b]
            and LEANSPHINCS_KEYGEN_COMPRESSIONS[a] > LEANSPHINCS_KEYGEN_COMPRESSIONS[b]
            for a, b in zip((26, 20, 14), (20, 14, 12))
        ),
    )

    # Zoodles: its tree's nodes, hashes, roots and openings; its transaction in Kishu's digits
    # and the families' transaction provers, by spend authorization and for the Merkle-path
    # variant; and Tachyon's four tachyactions beside them.
    nodes = zoodles_nodes(ZOODLES_INPUTS, ZOODLES_OUTPUTS)
    fig("zoodles_nodes", len(nodes))
    fig("tachyon_tree_nodes", len(tachyon_nodes(ZOODLES_INPUTS, ZOODLES_OUTPUTS)) - 2)
    # In words, as the sentence that carries it reads.
    fig("zoodles_signing_keys", {1: "one", 2: "two"}[ZOODLES_SIGNING_KEYS])
    fig("zoodles_blake3", sum(ZOODLES_NODES[n][0] for n in nodes))
    fig("zoodles_roots", sum(ZOODLES_NODES[n][1] for n in nodes))
    fig("zoodles_openings", sum(ZOODLES_NODES[n][2] for n in nodes))
    fig("zoodles_sighash_blake3", ZOODLES_SIGHASH_COMPRESSIONS)
    fig("zoodles_sighash_bytes", fmt(ZOODLES_SIGHASH_BYTES))
    # The digest's hashing against one step at the step rank the signature transaction favours.
    p_sig, _ = kishu_best("zoodles_leansphincs_blake3", zk=True)
    guard(
        "zoodles_sighash_small",
        "the transaction digest's hashing is under a tenth of one step at the step rank Kishu's signature transaction favours",
        hash_app_cost(p_sig["arith"], ApplicationHash.BLAKE3, ZOODLES_SIGHASH_COMPRESSIONS)
        < 0.1 * 2 ** p_sig["step_rank"],
    )
    fig(
        "zoodles_opening_kishu_digits",
        sig(zoodles_opening_cost(Arithmetization.KISHU_FINGERPRINT, HashPolicy.BLAKE3), 3),
    )
    # The Merkle-path variants carry only the figures the text quotes.
    zoodles_zk, zoodles_plain, zoodles_bitz_zk, zoodles_flock = {}, {}, {}, {}
    for app in (
        *(f"zoodles_{auth}" for auth in ZOODLES_AUTHS),
        *(f"zoodles_merkle_{auth}" for auth in ZOODLES_AUTHS),
    ):
        full = not app.startswith("zoodles_merkle")
        units = APP[app][KISHU_ARITHS[0]][HashPolicy.BLAKE3]
        digits = sum(units) if isinstance(units, list) else units
        if full or app == "zoodles_merkle_preimage":
            fig(f"app_{app}_kishu", millions(digits, 3) if digits >= 1e6 else fmt(round(digits)))
        p, w = kishu_best(app)
        zoodles_plain[app] = w
        p, w_zk = kishu_best(app, zk=True)
        zoodles_zk[app] = w_zk
        fig(f"tx_{app}_kishu_zk_s", secs(w_zk))
        zoodles_bitz_zk[app] = best_for(Family.BITZ_ARC, app, zk=True)[1]
        zoodles_flock[app] = best_for(Family.FLOCK_ARC, app)[1]
        if not full:
            continue
        fig(f"tx_{app}_kishu_s", secs(w))
        fig(f"tx_{app}_kishu_zk_rank", tex_step(step_rank_text(p)))
        fig(f"tx_{app}_kishu_zk_steps", tx_steps(p, app, HashPolicy.BLAKE3))
        fig(f"tx_{app}_bitz_zk_s", secs(zoodles_bitz_zk[app]))
        p, w = best_for(Family.FLOCK_AKITA_Q128, app, floor=128)
        fig(f"tx_{app}_flock_akita_s", secs(w))
        fig(f"tx_{app}_flock_s", secs(zoodles_flock[app]))
        p, w = best_for(Family.AKITA_FP64, app, HashPolicy.POSEIDON)
        fig(f"tx_{app}_fp64_s", secs(w))
    guard(
        "bonsai_between",
        "in Kishu with zero knowledge the Zoodles transaction by Bonsai costs more than the one by leanSPHINCS with BLAKE3 and less than the one by BLINCS",
        zoodles_zk["zoodles_leansphincs_blake3"]
        < zoodles_zk["zoodles_bonsai"]
        < zoodles_zk["zoodles_blincs"],
    )
    guard(
        "zoodles_preimage_quarter",
        "in Kishu with zero knowledge the Zoodles transaction by preimage costs about three quarters of the one by leanSPHINCS signature with BLAKE3, between 65% and 80%",
        0.65 < zoodles_zk["zoodles_preimage"] / zoodles_zk["zoodles_leansphincs_blake3"] < 0.80,
    )
    guard(
        "zoodles_merkle_paths_most",
        "the Merkle-path variant's two paths are more than half of its Kishu digits",
        2 * APP["path"][Arithmetization.BITZ][HashPolicy.BLAKE3]
        > APP["zoodles_merkle_preimage"][KISHU_ARITHS[0]][HashPolicy.BLAKE3] / 2,
    )
    p, tachyon4 = kishu_best("tachyon4")
    fig("tx_tachyon4_kishu_s", secs(tachyon4))
    p, tachyon4_zk = kishu_best("tachyon4", zk=True)
    fig("tx_tachyon4_kishu_zk_s", secs(tachyon4_zk))
    # The migrations (the Recovery from Tachyon page).
    kishu_limbs = Arithmetization.KISHU_LIMBS
    fig(
        "app_tachyon_recovery_kishu",
        millions(APP["tachyon_zoodles1"][kishu_limbs][HashPolicy.BLAKE3][0]),
    )
    fig(
        "app_tachyon_zoodles1_kishu",
        millions(sum(APP["tachyon_zoodles1"][kishu_limbs][HashPolicy.BLAKE3])),
    )
    for app in MIGRATIONS:
        fig(f"tx_{app}_kishu_zk_s", secs(kishu_best(app, zk=True)[1]))
    p, tachyon4_bitz_zk = best_for(Family.BITZ_ARC, "tachyon4", zk=True)
    fig("tx_tachyon4_bitz_zk_s", secs(tachyon4_bitz_zk))
    p, tachyon4_flock = best_for(Family.FLOCK_ARC, "tachyon4")
    fig("tx_tachyon4_flock_s", secs(tachyon4_flock))
    fig("tachyon4_over_zoodles_flock", sig(tachyon4_flock / zoodles_flock["zoodles_preimage"], 2))
    p, w = best_for(Family.RAGU_PEDERSEN, "tachyon4", HashPolicy.POSEIDON, floor=128)
    fig("tx_tachyon4_pedersen_s", secs(w))
    p, w = best_for(Family.RAGU_PEDERSEN, "zoodles_merkle_preimage", HashPolicy.POSEIDON, floor=128)
    fig("tx_zoodles_merkle_pedersen_s", secs(w))
    fig(
        "zoodles_preimage_of_tachyon_pct",
        round(100 * zoodles_zk["zoodles_preimage"] / tachyon4_zk),
    )
    fig(
        "zoodles_merkle_of_tachyon_pct",
        round(100 * zoodles_zk["zoodles_merkle_preimage"] / tachyon4_zk),
    )
    for app, name_, name in (
        ("zoodles_preimage", "zoodles_preimage", "Zoodles by preimage"),
        ("zoodles_merkle_preimage", "zoodles_merkle", "the Merkle-path variant of Zoodles"),
    ):
        guard(
            f"{name_}_beats_tachyon",
            f"{name} costs less than Tachyon's four tachyactions on the transaction prover in Kishu, with and without zero knowledge, and in BitZ",
            zoodles_zk[app] < tachyon4_zk
            and zoodles_plain[app] < tachyon4
            and zoodles_bitz_zk[app] < tachyon4_bitz_zk,
        )
    # Zoodles' lineage step: the tree's size and the step, the bucket it replaces, the
    # families' figures, and the spend at the lineage's step rank.
    fig("zoodles_bucket_coeffs", fmt(2**ZOODLES_BUCKET_LOG))
    fig("zoodles_bucket_digits", millions(ZOODLES_BUCKET_DIGITS, 3))
    fig("zoodles_epoch_blocks", fmt(ZOODLES_EPOCH_BLOCKS))
    fig("zoodles_epoch_days", sig(ZOODLES_EPOCH_BLOCKS * ZOODLES_BLOCK_SECONDS / 86400, 2))
    fig("zoodles_epoch_tachygrams", fmt(2**ZOODLES_EPOCH_LOG))
    fig("zoodles_epoch_per_block", fmt(2**ZOODLES_EPOCH_LOG // ZOODLES_EPOCH_BLOCKS))
    fig("zoodles_epoch_hashes", ZOODLES_EPOCH_LOG + 2)
    # The Zoodles page's packing in numbers: the nodes' digits by kind, and how many actions a
    # step holds beside the fee, each action a spend or an output with its merge.
    node_names = zoodles_nodes(ZOODLES_INPUTS, ZOODLES_OUTPUTS)
    node_digits = dict(zip(node_names, APP["zoodles_preimage"][KISHU_ARITHS[0]][HashPolicy.BLAKE3]))
    spend_digits = node_digits["SpendBind"] + node_digits["SpendAction"]
    output_digits = node_digits["OutputBind"] + node_digits["OutputAction"]
    fig("zoodles_spend_digits", fmt(spend_digits))
    fig("zoodles_output_digits", fmt(output_digits))
    fig("zoodles_merge_digits", fmt(node_digits["ActionMerge"]))
    fig("zoodles_fee_digits", fmt(node_digits["FeeFuse"]))
    sphincs_nodes = dict(
        zip(node_names, APP["zoodles_leansphincs_blake3"][KISHU_ARITHS[0]][HashPolicy.BLAKE3])
    )
    fig(
        "zoodles_leansphincs_blake3_spend_digits",
        millions(sphincs_nodes["SpendAuth"], 3),
    )
    action = (spend_digits + output_digits) / 2 + node_digits["ActionMerge"]
    # Actions in a step beside its merge and the fee node, at the zero-knowledge limb
    # configuration's capacity for the application at each step rank.
    for step_rank in (21, 22, 23):
        configuration = pick(
            Family.KISHU_FP64_CONVENTIONAL,
            step_rank=step_rank,
            zk=True,
            route=KishuMulRoute.LIMBS,
            floor=DEFAULT_FLOOR,
        )
        fig(
            f"zoodles_actions_per_step_{step_rank}",
            int((configuration["step_units"] - node_digits["FeeFuse"]) // action),
        )
    # The epoch-set page's comparison of the bucketed table with the sorted tree, whose
    # exclusion proof is the path and the leaf, log2 m + 1 hashes.
    gaps = []
    for log_m in sorted({row[0] for row in BUCKET_TABLE_ROWS}):
        fig(f"tree_hashes_{log_m}", log_m + 1)
    for log_m, B in BUCKET_TABLE_ROWS:
        for lam in BUCKET_TABLE_LAMBDAS:
            fig(f"bucket_k{lam}_{log_m}_{B}", bucket_capacity(log_m, B, lam))
        hashes = bucket_proof_hashes(B, bucket_capacity(log_m, B, 64))
        fig(f"bucket_hashes_{log_m}_{B}", hashes)
        gaps.append(hashes - (log_m + 1))
    fig("bucket_tag_bits_20_16", bucket_tag_bits(20, 16, 64))
    fig(
        "bucket_tag_hashes_20_16",
        bucket_proof_hashes(16, bucket_capacity(20, 16, 64), bucket_tag_bits(20, 16, 64)),
    )
    fig("bucket_mu_20_16", 2**20 // 2**16)
    guard(
        "bucket_table_dearer",
        "in every row of the epoch-set page's table the bucketed table's exclusion proof takes at least ten more hashes than the sorted tree's",
        min(gaps) >= 10,
    )
    fig("app_zoodles_epoch_kishu", sig(APP["zoodles_epoch"][KISHU_ARITHS[0]][HashPolicy.BLAKE3], 3))
    guard(
        "zoodles_tree_under_bucket",
        "the sorted tree's lineage step is under a sixth of the bucket's digits in Kishu",
        6 * APP["zoodles_epoch"][KISHU_ARITHS[0]][HashPolicy.BLAKE3] < ZOODLES_BUCKET_DIGITS,
    )
    p, w = kishu_best("zoodles_epoch")
    fig("tx_zoodles_epoch_kishu_s", secs(w))
    fig("tx_zoodles_epoch_kishu_rank", tex_step(step_rank_text(p)))
    lineage_step_rank = p["step_rank"]
    p, w = best_for(Family.BITZ_ARC, "zoodles_epoch")
    fig("tx_zoodles_epoch_bitz_s", secs(w))
    p, w = best_for(Family.FLOCK_ARC, "zoodles_epoch")
    fig("tx_zoodles_epoch_flock_s", secs(w))
    p, w = best_for(Family.AKITA_FP64, "zoodles_epoch", HashPolicy.POSEIDON)
    fig("tx_zoodles_epoch_fp64_s", secs(w))
    p, w = best_for(Family.RAGU_PEDERSEN, "zoodles_epoch", HashPolicy.POSEIDON, floor=128)
    fig("tx_zoodles_epoch_pedersen_s", secs(w))
    # The lineage step's length is set apart from the spend's. What sharing one would cost:
    # the spend at the lineage step's best length, or at the shortest zero-knowledge step
    # where that length has no zero-knowledge configuration, against the spend's own least.
    spend, spend_w = kishu_best("zoodles_preimage", zk=True)
    zk_lengths = sorted(
        {p["step_rank"] for f in KISHU for p in shown(f, HashPolicy.POSEIDON, zk=True)}
    )
    shared_step_rank = min(
        (r for r in zk_lengths if r >= lineage_step_rank), default=zk_lengths[-1]
    )
    p, w = kishu_best("zoodles_preimage", zk=True, step_rank=shared_step_rank)
    fig("tx_zoodles_preimage_kishu_zk_lineage_rank_s", secs(w))
    fig("zoodles_shared_step", tex_step(step_rank_text(p)))
    fig("zoodles_spend_own_step", tex_step(step_rank_text(spend)))
    fig("zoodles_spend_at_lineage_step_pct", sig(100 * (w / spend_w - 1), 2))
    guard(
        "zoodles_lineage_own_length",
        "the lineage step's best length is longer than the zero-knowledge spend's own, and at it the spend costs more than its least, by under a tenth",
        lineage_step_rank > spend["step_rank"] and spend_w < w < 1.1 * spend_w,
    )
    second_preimage = 1 - math.exp(-1)
    fig("sok_second_preimage_pct", round(100 * second_preimage))
    fig("sok_loss_factor", sig(2 / second_preimage))
    guard(
        "sok_loss_small",
        "the collision-resistance reduction for the signature of knowledge loses less than a factor of four",
        2 / second_preimage < 4,
    )

    # The recovery circuit per note on one core, at the default floor: each family's best
    # configuration, as the page's frontier shows it (the Transaction prover paragraph).
    checked_in = pick(
        Family.RAGU_PEDERSEN,
        floor=128,
        step_rank=PEDERSEN_FUSE_STEP_RANK,
        E=4,
        binders=4,
        packing=False,
    )
    p, w = kishu_best("recovery")
    fig("tx_recovery_kishu_route", p["route"].value)
    fig("tx_recovery_kishu_s", secs(w))
    fig("tx_recovery_kishu_rank", tex_step(step_rank_text(p)))
    recovery_steps = tx_steps(p, "recovery", HashPolicy.POSEIDON)
    fig("tx_recovery_kishu_steps", recovery_steps)
    fig(
        "tx_recovery_kishu_steps_text",
        "a step" if recovery_steps == 1 else f"{recovery_steps} steps",
    )
    p, w = best_for(Family.BITZ_ARC, "recovery")
    fig("tx_recovery_bitz_s", secs(w))
    fig("tx_recovery_bitz_rank", p["step_rank"])
    bitz_recovery_work = w
    guard(
        "bitz_recovery_one_step",
        "BitZ's best recovery configuration holds the circuit in one step",
        tx_steps(p, "recovery", HashPolicy.BLAKE3) == 1,
    )
    bitz_recovery_bytes = p["bytes"]
    p, w = best_for(
        Family.AKITA_PASTA_Q64, "recovery", HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON
    )
    fig("tx_recovery_pasta_q64_s", secs(w))
    fig("tx_recovery_pasta_q64_rank", p["step_rank"])
    p_blake3, w_blake3 = best_for(
        Family.AKITA_PASTA_Q64, "recovery", HashPolicy.BLAKE3, hashes=HashPolicy.BLAKE3
    )
    fig("tx_recovery_pasta_q64_blake3_s", secs(w_blake3))
    fig("tx_recovery_pasta_q64_blake3_rank", p_blake3["step_rank"])
    guard(
        "pasta_q64_recovery_sumchecks",
        "the recovery prover of Akita over Pasta with commitments over 𝔽_{2⁶⁴ − 59} is nearly all the fold's sum-checks",
        tx_steps(p, "recovery", HashPolicy.POSEIDON) * (p["accumulation_prover"] - p["prover"])
        > 0.8 * w,
    )
    p, w = best_for(Family.AKITA_FP64, "recovery", HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON)
    fig("tx_recovery_fp64_s", secs(w))
    w = tx_work(checked_in, "recovery", HashPolicy.POSEIDON)
    fig("tx_recovery_pedersen_minutes", minutes(w))
    fig("tx_recovery_pedersen_steps", tx_steps(checked_in, "recovery", HashPolicy.POSEIDON))
    tx_checks.append(
        dict(
            family=Family.RAGU_PEDERSEN,
            label=checked_in["label"],
            app="recovery",
            policy=HashPolicy.POSEIDON,
            count=1,
            transaction=w,
        )
    )
    p, w = best_for(Family.RAGU_PEDERSEN, "recovery", HashPolicy.POSEIDON, floor=128)
    fig("tx_recovery_pedersen_best_minutes", minutes(w))
    fig("tx_recovery_pedersen_best_rank", p["step_rank"])
    fig("tx_recovery_pedersen_best_E", p["E"])
    p, w = kishu_best("recovery", zk=True)
    fig("tx_recovery_kishu_zk_route", p["route"].value)
    fig("tx_recovery_kishu_zk_s", secs(w))
    fig("tx_recovery_kishu_zk_rank", tex_step(step_rank_text(p)))
    # The fingerprint route's column sums for a step of that configuration's length, which the
    # circuits page quotes beside the curve operations; the configuration is the fingerprint
    # route's.
    fp, _ = kishu_best("recovery", zk=True, route=KishuMulRoute.FINGERPRINT)
    fig("fingerprint_step_recovery_rank", tex_step(step_rank_text(fp)))
    recovery_sums = (
        kishu_fingerprint_step_digits(fp["step_rank"], HashPolicy.BLAKE3),
        (
            0,
            0,
            0,
            kishu_fingerprint_step_sums(fp["step_rank"], HashPolicy.BLAKE3)
            * word_range_products(COLUMN_SUM_BITS),
        ),
    )
    fig("fingerprint_step_recovery_digits", fmt(round(recovery_sums[0])))
    fig("fingerprint_step_recovery_doodads", fmt(doodads(*recovery_sums)))
    fig("fingerprint_step_recovery_doodads_zk", fmt(doodads(*recovery_sums, True)))
    _, parts = kishu_zk_costs(p)
    # The masked bound's N at this configuration, for the per-digit rates the text quotes.
    recovery_log_n = math.log2(
        accumulator_coefficients(LatticeVariant.KISHU, p["step_rank"], p["circuits"])
    )
    fig("tx_recovery_kishu_zk_sampling_s", secs(parts["sampling"]))
    fig("mask_sample_ns", sig(MASK_SAMPLE_NS, 2))
    fig("mask_sample_rng_ns", sig(MASK_SAMPLE_RNG_NS, 2))
    fig("mask_sample_chacha_ns", sig(MASK_SAMPLE_CHACHA_NS, 2))
    fig("mask_sample_chacha_rng_ns", sig(MASK_SAMPLE_CHACHA_RNG_NS, 2))

    # Where Kishu's zero-knowledge cost goes, and what moves it (the zero-knowledge section's
    # Kishu paragraphs): the fold's parts, the steps' part against the plain configuration's, the
    # per-digit commitment rate masked and plain; the sampler, the page's rounded Gaussian
    # against Karney's exact method and a 100 ns one; the sweep of the mask's width at the
    # page's sampler; the fold's amortisation over four recovery inputs; and the width that
    # minimises each application's zero-knowledge transaction at each sampler rate, against the
    # page's width.
    assert kishu_zk_best("recovery")[1] == w
    zk_steps = tx_steps(p, "recovery", HashPolicy.POSEIDON)
    fig("tx_recovery_kishu_zk_fold_s", secs(p["fold"]))
    fig("tx_recovery_kishu_zk_masks_s", secs(parts["masks"]))
    fig("tx_recovery_kishu_zk_fold_merge_s", secs(parts["merge"]))
    fig("tx_recovery_kishu_zk_steps", zk_steps)
    # What is left of the transaction's work when the fold is taken out: the step itself, its
    # digits' commitment, its constraints' PIOP, its range checks, and the multiplication
    # route's cost. It is the measure's own remainder, so the two parts sum to the whole.
    zk_opening = tx_parts(p, "recovery", HashPolicy.BLAKE3)["opening"]
    zk_step_part = w - p["fold"] - zk_opening
    fig("tx_recovery_kishu_zk_step_part_s", secs(zk_step_part))
    fig("tx_recovery_kishu_zk_opening_s", secs(zk_opening))
    fig("tx_recovery_kishu_zk_opening_pct", round(100 * zk_opening / w))
    fig("tx_recovery_kishu_zk_fold_pct", round(100 * p["fold"] / w))
    fig(
        "tx_recovery_kishu_zk_piop_ms", millis(PIOP_WORK["recovery"][p["arith"]][HashPolicy.BLAKE3])
    )
    plain, plain_w = kishu_best("recovery")
    plain_steps = tx_steps(plain, "recovery", HashPolicy.POSEIDON)
    plain_opening = tx_parts(plain, "recovery", HashPolicy.BLAKE3)["opening"]
    plain_step_part = plain_w - plain_opening
    fig("tx_recovery_kishu_opening_s", secs(plain_opening))
    fig("tx_recovery_kishu_step_part_s", secs(plain_step_part))
    kishu_bits = DIGIT_MAX[LatticeVariant.KISHU]
    digit_mults = (
        ajtai_per_coefficient(
            LatticeVariant.PASTA_Q64,
            False,
            DEFAULT_FLOOR,
            log_n=recovery_log_n,
            digit_max=kishu_bits,
        )
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    fig("kishu_digit_mults", sig(digit_mults, 3))
    fig("kishu_value_commit_mults", sig(VALUE_DIGITS * digit_mults, 3))
    digit_mults_masked = (
        ajtai_per_coefficient(
            LatticeVariant.PASTA_Q64,
            True,
            DEFAULT_FLOOR,
            log_n=recovery_log_n,
            digit_max=kishu_bits,
        )
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    fig("kishu_digit_mults_masked", sig(digit_mults_masked, 3))
    # The measured commitment at the 64-bit modulus, for the page's "Prover commitment work":
    # each measured shape in nanoseconds a digit and in word multiplications at the page's
    # rate, beside the count that the model used before the measurement, a multiplication
    # at the modulus for each pointwise product and each butterfly.
    of_count = []
    for degree in ACCUMULATION_DEGREES:
        for module_rank in (1, 2):
            ns = q64_commit_ns(degree, module_rank)
            mults = ns * WORD_MULTS_PER_MS / 1e6
            count = (module_rank + math.log2(degree) / 2) * WORD_MULTS[LatticeVariant.PASTA_Q64]
            of_count.append(mults / count)
            fig(f"q64_commit_ns_{degree}_{module_rank}", sig(ns, 3))
            fig(f"q64_commit_mults_{degree}_{module_rank}", sig(mults, 2))
            fig(f"q64_count_mults_{degree}_{module_rank}", sig(count, 2))
    fig("q64_commit_of_count_pct_min", round(100 * min(of_count)))
    fig("q64_commit_of_count_pct_max", round(100 * max(of_count)))
    sixteen = [
        q64_commit_ns(d, r, MATVEC_LIMB_BITS) / q64_commit_ns(d, r) - 1
        for d in ACCUMULATION_DEGREES
        for r in (1, 2)
    ]
    fig("q64_sixteen_over_narrow_pct_min", round(100 * min(sixteen)))
    fig("q64_sixteen_over_narrow_pct_max", round(100 * max(sixteen)))
    fig("akita_matvec_columns", AKITA_MATVEC_COLUMNS)
    fig("matvec_limb_bits", MATVEC_LIMB_BITS)
    # The mask's own commitment: a coordinate in place of a digit, in passes of the 16-bit
    # kernel, under the recovery configuration's masked matrix.
    recovery_mask_bits = mask_coordinate_bits(log_n=recovery_log_n, digit_max=kishu_bits)
    fig("kishu_mask_passes", ceil_div(recovery_mask_bits, MATVEC_LIMB_BITS))
    mask_coordinate_mults = (
        ajtai_per_coefficient(
            LatticeVariant.PASTA_Q64,
            True,
            DEFAULT_FLOOR,
            log_n=recovery_log_n,
            digit_max=kishu_bits,
            mask=True,
        )
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    fig("kishu_mask_coordinate_mults", sig(mask_coordinate_mults, 3))
    fig("kishu_mask_coordinate_over_digit", sig(mask_coordinate_mults / digit_mults_masked, 2))
    guard(
        "q64_commit_under_count",
        "Akita's measured commitment at the 64-bit modulus is between two fifths and three fifths of the count of a multiplication for each pointwise product and butterfly, at each measured shape",
        all(0.4 < r < 0.6 for r in of_count),
    )
    # The rule of thumb for a circuit's writer (the page "What Kishu is made of"), in doodads,
    # a unit of a thirteenth of a bit's whole cost: the constants at DOODADS_PER_BIT. A
    # digit's cost here is building it, its commitment, and its range check; with zero
    # knowledge its commitment is under the masked matrix. The mask is apart: the recovery configuration's fold
    # over its step's digits, which a transaction pays once. A hash's cost is its bits' and its
    # constraints', nonzeros included. The guard holds the rule to within a twentieth of the
    # model's costs: for each width of digit, with and without zero knowledge; for the mask;
    # for a term and a nonzero where they are counted; and for a BLAKE3 compression and a
    # Keccak permutation, whose constraints differ in shape.
    bit_doodads = DOODADS_PER_BIT + DOODADS_PER_DIGIT
    rule_unit = (
        WITNESS_DIGIT_WORD_MULTS + digit_mults + RANGE_PRODUCTS[1] * RANGE_PRODUCT_WORD_MULTS
    ) / bit_doodads
    mask_per_digit = p["fold"] / 2 ** p["step_rank"]

    def digit_cost(bits, masked):
        """The model's cost of a digit in doodads; `masked` is under the masked matrix."""
        commit = digit_mults_masked if masked else digit_mults
        return (
            WITNESS_DIGIT_WORD_MULTS + commit + RANGE_PRODUCTS[bits] * RANGE_PRODUCT_WORD_MULTS
        ) / rule_unit

    def bit_circuit_fit(bits, piop):
        """The model's cost of a circuit of bits over the rule's, without zero knowledge."""
        actual = (bits * digit_cost(1, False) * rule_unit + piop_word_mults(piop)) / rule_unit
        return actual / doodads(bits, piop)

    def digit_rule(bits, masked):
        check = {1: DOODADS_PER_BIT, 3: DOODADS_PER_TRIBIT}[bits]
        return check + DOODADS_PER_DIGIT + (DOODADS_PER_DIGIT_ZK if masked else 0)

    within = lambda actual, rule: abs(actual / rule - 1) < 0.05
    fig("digit_rule_unit_mults", sig(rule_unit, 2))
    fig("doodads_per_bit", DOODADS_PER_BIT)
    fig("doodads_per_digit", DOODADS_PER_DIGIT)
    fig("doodads_per_digit_zk", f"{DOODADS_PER_DIGIT_ZK:g}")
    fig("doodads_per_mask_digit", DOODADS_PER_MASK_DIGIT)
    fig("doodads_per_term", f"{DOODADS_PER_TERM:g}")
    fig("doodads_per_wide_term", f"{DOODADS_PER_WIDE_TERM:g}")
    fig("doodads_per_nonzero", f"{DOODADS_PER_NONZERO:g}")
    fig("recovery_mask_doodads", millions(mask_doodads(2 ** p["step_rank"]), 3))

    # The costs that follow a step's length and not the circuits in it (the circuits page's
    # table under "Filling a step"), in doodads at the rule's unit. They are the model's own
    # costs, at the default hash and under the sum-check form of the Booleanity check, for each
    # power-of-two step length and one and a half times it. The mask is a zero-knowledge
    # configuration's fold. A merge of a first step has no fold (accumulation_first). Any
    # other merge is the merge's own cost (accumulation_own), and adds its fold's sum-checks
    # over the digits in use in the step that it merges (sumcheck_rate).
    # The fingerprint route's are the digits that the route takes of a step with
    # multiplications, and what they cost (route_step).
    def step_configuration(length, zk):
        found = [
            q
            for f in KISHU_DEFAULT
            for q in shown(
                f, HashPolicy.BLAKE3, zk=zk, check="sumcheck", route=KishuMulRoute.FINGERPRINT
            )
            if round(2 ** q["step_rank"]) == length
        ]
        assert len(found) <= 1, (length, zk)
        return found[0] if found else None

    def step_cell(q, field, align="right"):
        value = "–" if q is None else fmt(round(q[field] / rule_unit))
        return f'<td style="text-align: {align}">{value}</td>'

    def once_cell(q):
        """What a transaction pays once at the configuration: the opening that makes its proof
        succinct, and with zero knowledge the mask."""
        value = "–" if q is None else fmt(round((q["fold"] + q["opening"]) / rule_unit))
        return f'<td style="text-align: right">{value}</td>'

    step_rows, merge_rates = [], set()
    for length in STEP_TABLE_LENGTHS:
        plain_q, zk_q = step_configuration(length, False), step_configuration(length, True)
        if plain_q is None and zk_q is None:
            continue
        merge_rates |= {q["sumcheck_rate"] for q in (plain_q, zk_q) if q is not None}
        route_digits = kishu_fingerprint_step_extra_digits(math.log2(length), HashPolicy.BLAKE3)
        step_rows.append(
            "<tr>"
            + f'<td style="text-align: center">{tex_step(step_label(length))}</td>'
            + once_cell(plain_q)
            + once_cell(zk_q)
            + step_cell(plain_q, "accumulation_first")
            + step_cell(zk_q, "accumulation_first")
            + step_cell(plain_q, "accumulation_own")
            + step_cell(zk_q, "accumulation_own")
            + f'<td style="text-align: right">{fmt(round(route_digits))}</td>'
            + step_cell(plain_q, "route_step")
            + step_cell(zk_q, "route_step")
            + "</tr>"
        )
    fig("step_costs_rows", "\n" + "\n".join(step_rows))
    mask_shares = [
        q["fold"] / (q["fold"] + q["opening"])
        for q in (step_configuration(length, True) for length in STEP_TABLE_LENGTHS)
        if q is not None
    ]
    fig("once_mask_pct_min", round(100 * min(mask_shares)))
    fig("once_mask_pct_max", round(100 * max(mask_shares)))
    guard(
        "once_mask_share_grows",
        "of what a zero-knowledge transaction pays once, the mask's share grows with the step's length, from under a fifth to over a half across the table",
        mask_shares == sorted(mask_shares) and mask_shares[0] < 0.2 and mask_shares[-1] > 0.5,
    )
    # The rule of thumb for what is paid once and for the merges, against the table.
    table_qs = {
        zk: [
            (length, q)
            for length in STEP_TABLE_LENGTHS
            for q in [step_configuration(length, zk)]
            if q is not None
        ]
        for zk in (False, True)
    }
    once_fits = {
        zk: [
            once_doodads(length, zk) / ((q["fold"] + q["opening"]) / rule_unit)
            for length, q in table_qs[zk]
        ]
        for zk in (False, True)
    }
    merge_fits = [
        rule / (q[field] / rule_unit)
        for zk in (False, True)
        for _, q in table_qs[zk]
        for field, rule in (
            ("accumulation_first", DOODADS_MERGE_FIRST),
            ("accumulation_own", DOODADS_MERGE),
        )
    ]
    rule_millions = lambda v: f"{v / 1e6:g}\u00a0million"
    half_step = math.log2(1.5)
    fig("once_doodads_base", rule_millions(DOODADS_ONCE))
    fig("once_doodads_doubling", rule_millions(DOODADS_ONCE_DOUBLING))
    fig("once_zk_doodads_base", rule_millions(DOODADS_ONCE_ZK))
    fig("once_zk_doodads_doubling", rule_millions(DOODADS_ONCE_ZK_DOUBLING))
    fig("once_zk_doodads_digit", DOODADS_ONCE_ZK_DIGIT)
    fig("once_half_step", sig(half_step, 2))
    fig("once_half_step_doodads", rule_millions(round(half_step * DOODADS_ONCE_DOUBLING, -6)))
    fig(
        "once_zk_half_step_doodads",
        rule_millions(round(half_step * DOODADS_ONCE_ZK_DOUBLING, -6)),
    )
    fig("merge_first_rule_doodads", rule_millions(DOODADS_MERGE_FIRST))
    fig("merge_rule_doodads", rule_millions(DOODADS_MERGE))
    guard(
        "once_rule",
        "by the rule of thumb a transaction pays once, without zero knowledge, an amount at a step of 2^21 digits and more for each doubling of the step, and with zero knowledge a rate for each digit of the step's length, 30 doodads of it the mask, with an amount at 2^21 digits and more for each doubling; a merge of a first step and any other merge before its digits in use are an amount each; against the step table the rule is within an eighth at every step length without zero knowledge and for every merge, and within 3% with zero knowledge",
        ONCE_RULE_RANK == 21
        and DOODADS_PER_MASK_DIGIT == 30
        and all(abs(fit - 1) < 1 / 8 for fit in once_fits[False] + merge_fits)
        and all(abs(fit - 1) < 0.03 for fit in once_fits[True])
        and len(once_fits[False]) >= 10
        and len(once_fits[True]) >= 10,
    )
    (merge_rate,) = merge_rates

    fig("merge_in_use_doodads", sig(merge_rate / rule_unit, 2))
    first_shares = [
        q["accumulation_first"] / q["accumulation_own"]
        for length in STEP_TABLE_LENGTHS
        for q in (step_configuration(length, False), step_configuration(length, True))
        if q is not None
    ]
    fig("merge_first_pct_min", round(100 * min(first_shares)))
    fig("merge_first_pct_max", round(100 * max(first_shares)))
    guard(
        "merge_first_under_half",
        "a merge of a first step, which has no fold, costs between a third and a half of a merge with one, at every step length of the table",
        all(1 / 3 < share < 0.5 for share in first_shares),
    )
    guard(
        "merge_rate_one",
        "a merge's sum-checks cost the same for each digit in use at every step length of the table, with zero knowledge and without",
        len(merge_rates) == 1 and len(step_rows) >= 10,
    )

    # A transaction's cost in four parts: its circuits by the rule of thumb, and the table's
    # merges, fingerprint route, and what is paid once, the opening and the mask, at its step
    # length. Held to the model's transaction
    # for one, two, and four recovery inputs proved separately, with zero knowledge.
    def rule_over_model(count):
        q, work = kishu_best("recovery", zk=True, count=count)
        parts, _, index = tx_choice(q, "recovery", HashPolicy.BLAKE3, count)
        hp = application_policy(q["hashes"], HashPolicy.BLAKE3)
        sizing = app_sizings(q, "recovery", HashPolicy.BLAKE3)[index]
        for price in DIGIT_PRICES:
            with digit_price(price):
                if sized_application("recovery", q["arith"], hp) == sizing:
                    circuit = doodads(
                        recovery_cost(q["arith"], hp), recovery_piop(kishu_route(q["arith"])), True
                    )
                    break
        table = (parts["merges"] + parts["route"] + parts["fold"] + parts["opening"]) / rule_unit
        return (count * circuit + table) / (work / rule_unit)

    rule_fits = [rule_over_model(count) for count in (1, 2, 4)]
    guard(
        "transaction_in_four_parts",
        "a zero-knowledge recovery transaction's cost as its circuits by the rule of thumb, plus the merges, the fingerprint route, and the opening and the mask at its step length, is within a twentieth of the model's transaction, for one, two, and four inputs proved separately",
        all(within(fit, 1) for fit in rule_fits),
    )
    # The rule is for the sum-check form. A configuration without zero knowledge may prove
    # Booleanity by the projection: its digits cost less and its merge more.
    projection_q, _ = kishu_best("recovery", check="projection")
    sumcheck_same = step_configuration(round(2 ** projection_q["step_rank"]), False)
    projection_bit = projection_q["unit_cost"] / rule_unit
    projection_tribit = (
        projection_bit + (RANGE_PRODUCTS[3] - 1) * RANGE_PRODUCT_WORD_MULTS / rule_unit
    )
    tribit_more = (RANGE_PRODUCTS[3] - 1) * RANGE_PRODUCT_WORD_MULTS
    fig("projection_bit_mults", sig(projection_q["unit_cost"], 2))
    fig("projection_tribit_mults", sig(projection_q["unit_cost"] + tribit_more, 2))
    fig("sumcheck_bit_mults", sig(sumcheck_same["unit_cost"], 2))
    fig("sumcheck_tribit_mults", sig(sumcheck_same["unit_cost"] + tribit_more, 2))
    fig("projection_merge_mults", millions(projection_q["accumulation_own"], 2))
    fig("projection_step", tex_step(step_label(round(2 ** projection_q["step_rank"]))))
    fig(
        "projection_merge_over_sumcheck",
        sig(projection_q["accumulation_own"] / sumcheck_same["accumulation_own"], 2),
    )
    guard(
        "projection_digits_cheaper_merge_dearer",
        "at the best recovery configuration that proves Booleanity by the projection, which has no zero knowledge, a bit and a tribit cost less than by the rule of thumb, and a merge more than twice the sum-check form's at the same step length",
        projection_q["check"] == "projection"
        and not projection_q["zk"]
        and projection_bit < digit_rule(1, False)
        and projection_tribit < digit_rule(3, False)
        and projection_q["accumulation_own"] > 2 * sumcheck_same["accumulation_own"],
    )
    # The trade that the projection makes: each digit costs less, and each merge more, by an
    # amount that hardly moves with the step. So a merge is repaid by enough digits of circuits.
    projection_saving = sumcheck_same["unit_cost"] - projection_q["unit_cost"]
    both_lengths = [
        (plain, proj)
        for length in STEP_TABLE_LENGTHS
        for plain in [step_configuration(length, False)]
        for proj in [
            next(
                (
                    q
                    for f in KISHU_DEFAULT
                    for q in shown(
                        f, HashPolicy.BLAKE3, check="projection", route=KishuMulRoute.FINGERPRINT
                    )
                    if round(2 ** q["step_rank"]) == length
                ),
                None,
            )
        ]
        if plain is not None and proj is not None
    ]
    merge_more = [
        proj["accumulation_own"] - plain["accumulation_own"] for plain, proj in both_lengths
    ]
    first_more = [
        proj["accumulation_first"] - plain["accumulation_first"] for plain, proj in both_lengths
    ]
    fig("projection_merge_more_mults", millions(max(merge_more), 2))
    fig(
        "projection_blake3_saving_pct",
        round(
            100
            * projection_saving
            * BLAKE3_BITS
            / (BLAKE3_BITS * sumcheck_same["unit_cost"] + piop_word_mults(BLAKE3_PIOP))
        ),
    )

    # Recovery transactions of growing size without zero knowledge, each form's best with
    # proof-carrying data allowed: the projection's cost over the sum-check form's, and the
    # transaction's digits.
    def projection_over(count):
        q, work = kishu_best("recovery", check="sumcheck", count=count)
        index = tx_choice(q, "recovery", HashPolicy.BLAKE3, count)[2]
        digits = count * app_sizings(q, "recovery", HashPolicy.BLAKE3)[index][0]
        return kishu_best("recovery", check="projection", count=count)[1] / work, digits

    projection_sizes = {count: projection_over(count) for count in (2, 8, 32)}
    for count, (over, digits) in projection_sizes.items():
        fig(f"projection_recovery{count}_digits", millions(digits, 2))
        fig(f"projection_recovery{count}_pct", sig(100 * abs(over - 1), 2))
        fig(f"projection_recovery{count}_way", "dearer" if over > 1 else "cheaper")
    guard(
        "projection_break_even",
        "the Booleanity projection's merge costs more than the sum-check form's by an amount that varies by under a twentieth over the step lengths that have both forms, and a digit costs less by it; without zero knowledge, each form at its best with proof-carrying data allowed, the projection's cost over the sum-check form's falls from a recovery transaction of two inputs to one of eight to one of 32, and the last is over a twentieth cheaper by it",
        len(both_lengths) >= 4
        and max(merge_more) < 1.05 * min(merge_more)
        and max(first_more) < 1.05 * min(first_more)
        and projection_saving > 0
        and projection_sizes[2][0] > projection_sizes[8][0] > projection_sizes[32][0]
        and projection_sizes[2][0] > 1
        and projection_sizes[32][0] < 0.95,
    )
    # Why digits are three bits wide (the page "What Kishu is made of"): what a bit of a value
    # costs the prover when it is held in a digit of each base that Akita's range check has,
    # in nanoseconds. A digit of any of these widths pays the measured commitment, which is
    # flat in the width, one product for its bit image, and Akita's measured range check at
    # its base. With zero knowledge the commitment is under the masked matrix and the digit
    # pays the recovery configuration's share of the masking fold, which is per digit; a wider digit
    # would also widen the mask, which is left out, in the wider digit's favour. A bit pays
    # no range check beyond its bit image.
    term_ns = RANGE_PRODUCT_WORD_MULTS / WORD_MULTS_PER_MS * 1e6
    ns_of = lambda mults: mults / WORD_MULTS_PER_MS * 1e6
    plain_ns, masked_ns = (
        ns_of(WITNESS_DIGIT_WORD_MULTS + digit_mults),
        ns_of(WITNESS_DIGIT_WORD_MULTS + digit_mults_masked + mask_per_digit),
    )

    def per_bit_ns(base, masked):
        """A value bit's cost in a digit of `base`, at each measured table size."""
        commit = masked_ns if masked else plain_ns
        if base == 2:  # a bit's range check is the one product, its Booleanity check
            return [commit + term_ns] * len(AKITA_STAGE1_LOG_SIZES)
        # Akita's measured range check is whole: the leaf that ties it to the witness is in it.
        return [(commit + r) / math.log2(base) for r in AKITA_STAGE1_NS[base]]

    fig("bit_image_ns", sig(term_ns, 3))
    fig("mask_share_ns", sig(ns_of(mask_per_digit), 3))

    def span(values):
        """A range of figures, or the one figure where its ends round alike."""
        low, high = sig(min(values), 3), sig(max(values), 3)
        return low if low == high else f"{low} to {high}"

    for base in (2, *AKITA_STAGE1_NS):
        if base > 2:
            fig(f"range_ns_{base}", span(AKITA_STAGE1_NS[base]))
        fig(f"per_bit_ns_{base}", span(per_bit_ns(base, False)))
        fig(f"per_bit_ns_{base}_zk", span(per_bit_ns(base, True)))
    fig("range_ns_8_min", sig(min(AKITA_STAGE1_NS[8]), 3))
    fig("range_ns_8_max", sig(max(AKITA_STAGE1_NS[8]), 3))
    for base in (16, 64):
        ratios = [w / n for w, n in zip(AKITA_STAGE1_NS[base], AKITA_STAGE1_NS[8])]
        fig(f"range_{base}_over_8_min", sig(min(ratios), 2))
        fig(f"range_{base}_over_8_max", sig(max(ratios), 2))
    tribit_range_ns = RANGE_PRODUCTS[3] * term_ns
    fig("tribit_range_model_ns", sig(tribit_range_ns, 2))
    guard(
        "tribit_range_within_measured",
        "the model's charge for a tribit's whole range check lies within Akita's measured whole range check at base 8, between its rates at the largest and the smallest table measured",
        AKITA_STAGE1_LOG_SIZES == (20, 22, 24)
        and min(AKITA_STAGE1_NS[8]) < tribit_range_ns < max(AKITA_STAGE1_NS[8])
        and list(AKITA_STAGE1_NS[8]) == sorted(AKITA_STAGE1_NS[8], reverse=True),
    )
    others = [b for b in (2, *AKITA_STAGE1_NS) if b != 8]
    sizes = range(len(AKITA_STAGE1_LOG_SIZES))
    guard(
        "tribits_least_per_bit_zk",
        "with zero knowledge, in a step that pays for the mask, a value bit costs least in a digit of base 8, at every measured table size, among bits and Akita's bases 4 to 64",
        all(per_bit_ns(8, True)[i] < per_bit_ns(b, True)[i] for b in others for i in sizes),
    )
    guard(
        "narrow_bases_least_per_bit",
        "without zero knowledge a value bit costs less in a digit of base 4 or of base 8 than in a bit or a digit of base 16 to 64, at every measured table size",
        all(
            per_bit_ns(n, False)[i] < per_bit_ns(b, False)[i]
            for n in (4, 8)
            for b in (2, 16, 32, 64)
            for i in sizes
        ),
    )
    guard(
        "base4_cheaper_at_smallest_only",
        "without zero knowledge a value bit costs less in a digit of base 4 than in one of base 8 at the smallest measured table alone, and with zero knowledge at none",
        [per_bit_ns(4, False)[i] < per_bit_ns(8, False)[i] for i in sizes]
        == [True] + [False] * (len(sizes) - 1)
        and not any(per_bit_ns(4, True)[i] < per_bit_ns(8, True)[i] for i in sizes),
    )
    for bits, name in ((1, "bit"), (3, "tribit")):
        fig(f"{name}_doodads", f"{digit_rule(bits, False):g}")
        fig(f"{name}_doodads_zk", f"{digit_rule(bits, True):g}")
    fig("three_bits_doodads", f"{3 * digit_rule(1, False):g}")
    fig("three_bits_doodads_zk", f"{3 * digit_rule(1, True):g}")
    guard(
        "mask_digit_over_own",
        "what a transaction with zero knowledge pays once for a digit of the step's length, by the rule, is more than any digit's own cost",
        DOODADS_ONCE_ZK_DIGIT > max(digit_rule(bits, True) for bits in (1, 3)),
    )
    # A doodad as time on one core, at the page's rate of word multiplications.
    fig("word_mults_per_s_billions", round(WORD_MULTS_PER_MS / 1e6))
    fig("doodad_ns", sig(rule_unit / WORD_MULTS_PER_MS * 1e6, 2))
    fig("million_doodads_ms", sig(rule_unit * 1e6 / WORD_MULTS_PER_MS, 2))
    # A selection's cost by its table's size, for the circuits page.
    SELECTION_TABLE_BITS = (3, 6, 9, 10, 11, 12)
    for width in SELECTION_TABLE_BITS:
        fig(f"selection_{width}_points", fmt(2**width))
        fig(f"selection_{width}_doodads", fmt(doodads(*selection(width))))
        fig(f"selection_{width}_doodads_per_point", sig(doodads(*selection(width)) / 2**width, 2))
        fig(f"selection_{width}_doodads_zk", fmt(doodads(*selection(width), True)))
        fig(
            f"selection_{width}_doodads_per_point_zk",
            sig(doodads(*selection(width), True) / 2**width, 2),
        )
    fig("selection_limb_constraints", 2 * SELECTION_LIMBS)
    fig("selection_doodads_per_point", sig(2 * SELECTION_LIMBS * DOODADS_PER_NONZERO, 2))
    guard(
        "digit_cost_rule",
        "a doodad is a little under two word multiplications; a bit costs 13 doodads and a tribit 19, all in, about three of them to commit the digit and about five to build it, with one more for a digit with zero knowledge; the mask costs 30 doodads for each digit of the step's length; a product term costs 15, or 11 and one for each coefficient where they are counted; each digit's cost, the mask's, a counted term's and coefficient's, a BLAKE3 compression's, and a Keccak permutation's are within a twentieth of the rule",
        all(
            within(digit_cost(bits, masked), digit_rule(bits, masked))
            for bits in (1, 3)
            for masked in (False, True)
        )
        and within(mask_per_digit / rule_unit, DOODADS_PER_MASK_DIGIT)
        and within(digit_mults / rule_unit, 3)
        and within(WITNESS_DIGIT_WORD_MULTS / rule_unit, 5)
        and within(CONSTRAINT_TERM_WORD_MULTS / rule_unit, DOODADS_PER_WIDE_TERM)
        and within(NONZERO_SMALL_WORD_MULTS / rule_unit, DOODADS_PER_NONZERO)
        and within(bit_circuit_fit(BLAKE3_BITS, BLAKE3_PIOP), 1)
        and within(bit_circuit_fit(KECCAK_BITS, KECCAK_PIOP), 1)
        and 1.8 < rule_unit < 2,
    )
    guard(
        "kishu_step_room",
        "Kishu's step lengths are eight to each doubling, and every Kishu configuration for a chain of steps leaves the application at least a sixteenth of its step; a shorter step is a configuration for one proof with no proof-carrying data alone, and has no room as a step of a chain",
        KISHU_STEP_MULTIPLES == tuple(1 + k / 8 for k in range(8))
        and KISHU_APPLICATION_SHARE[0] == 1 / 16
        and all(
            configuration["step_units"] is None
            if configuration.get("nopcd_only")
            else configuration["step_units"] >= 2 ** configuration["step_rank"] / 16
            for configuration in points
            if configuration["family"] in KISHU
        )
        and any(p.get("nopcd_only") for p in points if p["family"] in KISHU),
    )
    # The windows that a Kishu configuration chooses with its step length (app_sizings), against
    # every configuration taking the circuit's own least-cost windows: which applications' best
    # configurations take wider windows, and what the transaction gains.
    window_apps = list(
        dict.fromkeys(
            [(app, n) for app, n in PAGE_APPLICATIONS if app in ALTERNATIVES]
            + [("recovery", 2), ("recovery_wallet", 1)]
            + [(f"recovery_shared{n}", 1) for n in RECOVERY_SHARED_NOTES]
        )
    )

    def window_choice(app, count, zk):
        """The best configuration's sizing index and the gain over the best configuration at the
        default sizing."""
        configuration, work = kishu_best(app, zk=zk, count=count)
        index = tx_choice(configuration, app, HashPolicy.BLAKE3, count)[2]
        default_work = min(
            sum(found[0].values())
            for f in KISHU_DEFAULT
            for q in shown(f, HashPolicy.BLAKE3, zk=zk)
            if q["step_prover"] is not None
            for found in [parts_of(q, app, *app_sizings(q, app, HashPolicy.BLAKE3)[0], count)]
            if found is not None
        )
        return configuration, index, 1 - work / default_work

    choices = {
        (app, n, zk): window_choice(app, n, zk) for app, n in window_apps for zk in (True, False)
    }
    gains = {
        zk: [gain for (_, _, z), (_, _, gain) in choices.items() if z == zk] for zk in (True, False)
    }
    fig("window_choice_apps", len(window_apps))
    fig(
        "window_choice_wider_zk",
        sum(index > 0 for (_, _, zk), (_, index, _) in choices.items() if zk),
    )
    fig("window_choice_gain_zk_pct_max", sig(100 * max(gains[True]), 2))
    fig("window_choice_gain_plain_pct_max", sig(100 * max(gains[False]), 2))

    def chosen_windows(app, count):
        """The full-width scalar's windows at the sizing that the best zero-knowledge configuration
        takes."""
        configuration, index, _ = choices[(app, count, True)]
        hp = application_policy(configuration["hashes"], HashPolicy.BLAKE3)
        sizing = app_sizings(configuration, app, HashPolicy.BLAKE3)[index]
        for price in DIGIT_PRICES:
            with digit_price(price):
                if sized_application(app, configuration["arith"], hp) == sizing:
                    windows = fixed_base_windows_at(
                        kishu_route(configuration["arith"]), "fixed_base_full", price
                    )
                    return configuration, windows, fixed_base_widths(BITS_PER_VALUE, windows)

    for name, (app, count) in (
        ("recovery2", ("recovery", 2)),
        ("recovery4_shared", ("recovery_shared4", 1)),
    ):
        configuration, windows, widths = chosen_windows(app, count)
        fig(f"window_choice_{name}_windows", windows)
        fig(
            f"window_choice_{name}_widths",
            " and ".join(f"{n} of {w}\u00a0bits" for w, n in widths.items()),
        )
        fig(f"window_choice_{name}_gain_pct", sig(100 * choices[(app, count, True)][2], 2))
        fig(f"window_choice_{name}_rank", tex_step(step_rank_text(configuration)))
    guard(
        "window_choice_gains",
        "a Kishu configuration's choice of windows with its step length never costs more than the circuit's own least-cost windows; the best configurations of some applications take wider windows with zero knowledge, gaining under a twentieth, and without it the gain is under a tenth; with zero knowledge the single recovery transaction keeps the circuit's own windows",
        all(gain >= 0 for gain in gains[True] + gains[False])
        and 0 < max(gains[True]) < 0.05
        and max(gains[False]) < 0.1
        and any(index > 0 for (_, _, zk), (_, index, _) in choices.items() if zk)
        and choices[("recovery", 1, True)][1] == 0,
    )
    # The static cap of the recovery circuit's Merkle path, as Kishu's configurations take it: what
    # it saves at the recovery transaction's own masked rate, against a path hashed all the way.
    masked_digit = (
        ajtai_per_coefficient(
            LatticeVariant.PASTA_Q64,
            True,
            DEFAULT_FLOOR,
            log_n=recovery_log_n,
            digit_max=kishu_bits,
        )
        / DIGITS[LatticeVariant.PASTA_Q64]
    )
    cap_digit = masked_digit + RANGE_PRODUCT_WORD_MULTS + WITNESS_DIGIT_WORD_MULTS
    cap_compression = BLAKE3_BITS * cap_digit + piop_word_mults(BLAKE3_PIOP)
    cap_net = {
        k: k * cap_compression - kishu_cap_work(k, cap_digit)
        for k in range(RECOVERY_TREE_HEIGHT + 1)
    }
    cap_levels = RECOVERY_CAP_LEVELS_KISHU
    _, recovery_zk_work = kishu_best("recovery", zk=True)
    cap_path = RECOVERY_PATH_HASHES * cap_compression
    uncapped_work = recovery_zk_work + cap_net[cap_levels]
    fig("recovery_tree_height", RECOVERY_TREE_HEIGHT)
    fig("recovery_cap_levels", cap_levels)
    fig("recovery_cap_entries", fmt(2**cap_levels))
    fig("recovery_cap_terms", fmt(kishu_cap_selection(cap_levels)[1]))
    fig("recovery_cap_limbs", CAP_LIMBS)
    fig("recovery_cap_kb", kb(32 * 2**cap_levels))
    fig("recovery_cap_path_hashes", RECOVERY_PATH_HASHES - cap_levels)
    fig("recovery_cap_path_pct", sig(100 * cap_net[cap_levels] / cap_path))
    fig("recovery_cap_tx_pct", sig(100 * cap_net[cap_levels] / uncapped_work))
    fig(
        "recovery_cap_levels_pasta_poseidon",
        recovery_cap_levels(Arithmetization.PASTA, HashPolicy.POSEIDON),
    )
    fig(
        "recovery_cap_levels_pasta_blake3",
        recovery_cap_levels(Arithmetization.PASTA, HashPolicy.BLAKE3),
    )
    fig("recovery_cap_limb_margin", 2**FP64_BITS - FP64_MODULUS)
    guard(
        "recovery_cap_saves",
        "the cap depth that Kishu's configurations take saves within 1% of the most that any depth saves at the recovery transaction's own rates, and its selection costs less than the compressions it replaces",
        cap_net[cap_levels] >= 0.99 * max(cap_net.values())
        and kishu_cap_work(cap_levels, cap_digit) < cap_levels * cap_compression,
    )
    guard(
        "kishu_recovery_opening_most",
        "the opening is more than two thirds of Kishu's recovery transaction, with zero knowledge and without; the fold is between a tenth and a fifth of the zero-knowledge one; the masked opening costs more than the unmasked one; and the steps themselves cost more with zero knowledge than without",
        zk_opening > 2 / 3 * w
        and plain_opening > 2 / 3 * plain_w
        and 0.1 < p["fold"] / w < 0.2
        and zk_opening > plain_opening
        and zk_step_part > plain_step_part,
    )
    guard(
        "kishu_recovery_same_steps",
        "Kishu's best configuration for the recovery circuit uses the sum-check with zero knowledge and without; with zero knowledge it takes two steps, each shorter than the one step that it takes without",
        plain["check"] == p["check"] == "sumcheck"
        and (plain_steps, zk_steps) == (1, 2)
        and p["step_rank"] < plain["step_rank"],
    )
    fig("mask_alpha", MASK_ALPHA)
    fig("hls18_sample_ns_min", sig(HLS18_CYCLES_PER_SAMPLE[0] / HLS18_GHZ))
    fig("hls18_sample_ns_max", sig(HLS18_CYCLES_PER_SAMPLE[1] / HLS18_GHZ))
    fig("mask_rounded_divergence", tex_pow2(round(rounded_gaussian_log_divergence())))
    fig("mask_double_undecided", tex_pow2(round(double_undecided_log())))
    fig("mask_double_undecided_folds", tex_pow2(round(-(double_undecided_log() + MASK_LOG_N))))
    guard(
        "rounded_gaussian_negligible",
        "the rounded Gaussian's divergence from the discrete one is below 2^-128 over the fold's coordinates, and double precision leaves a fold's undecided coordinates at a fraction above 2^-16",
        rounded_gaussian_log_divergence() < -128 and double_undecided_log() + MASK_LOG_N > -16,
    )
    fig("mask_karney_sample_ns", round(KARNEY_SAMPLE_WORD_MULTS / RATE_PER_S * 1e9))
    fig("karney_ns_min", sig(1000 / KARNEY_MSAMPLES_PER_S[1]))
    fig("karney_ns_max", sig(1000 / KARNEY_MSAMPLES_PER_S[0]))
    q, wk = kishu_zk_best("recovery", MASK_ALPHA, KARNEY_SAMPLE_WORD_MULTS)
    fig("tx_recovery_kishu_zk_karney_s", secs(wk))
    fig("tx_recovery_kishu_zk_karney_rank", tex_step(step_rank_text(q)))
    fig("mask_fast_sample_ns", round(MASK_FAST_SAMPLE_WORD_MULTS / RATE_PER_S * 1e9))
    q, wf = kishu_zk_best("recovery", MASK_ALPHA, MASK_FAST_SAMPLE_WORD_MULTS)
    fig("tx_recovery_kishu_zk_fast_s", secs(wf))
    fig("tx_recovery_kishu_zk_fast_rank", tex_step(step_rank_text(q)))
    sweep = {}
    for a in MASK_ALPHAS:
        q, wa = kishu_zk_best("recovery", a)
        sweep[a] = wa
        q_log_n = math.log2(
            accumulator_coefficients(LatticeVariant.KISHU, q["step_rank"], q["circuits"])
        )
        fig(f"mask_attempts_alpha{a}", sig(mask_attempts(a)))
        log_beta = masked_log_beta_inf(a, log_n=q_log_n, digit_max=kishu_bits)
        fig(f"mask_log_beta_alpha{a}", sig(log_beta, 3))
        _, m_module_rank, m_degree, _ = accumulation_matrix(
            LatticeVariant.PASTA_Q64, DEFAULT_FLOOR, log_beta, q_log_n
        )
        fig(f"mask_matrix_alpha{a}", f"{m_module_rank} × {fmt(m_degree)}")
        fig(f"mask_bits_alpha{a}", mask_coordinate_bits(a, log_n=q_log_n, digit_max=kishu_bits))
        fig(f"mask_length_alpha{a}", mask_length(a, log_n=q_log_n, digit_max=kishu_bits))
        fig(
            f"kishu_digit_mults_alpha{a}",
            sig(
                ajtai_per_coefficient(
                    LatticeVariant.PASTA_Q64, True, DEFAULT_FLOOR, a, q_log_n, kishu_bits
                )
                / DIGITS[LatticeVariant.PASTA_Q64],
                3,
            ),
        )
        fig(f"tx_recovery_kishu_zk_alpha{a}_s", secs(wa))
        fig(f"tx_recovery_kishu_zk_alpha{a}_rank", tex_step(step_rank_text(q)))
    assert sweep[MASK_ALPHA] == w
    fig("kishu_zk_alpha_48_to_96_pct", sig(100 * (1 - sweep[96] / sweep[48])))
    guard(
        "kishu_zk_falls_with_alpha",
        "Kishu's zero-knowledge recovery falls at each doubling of α from 6 to 96",
        all(sweep[a] > sweep[2 * a] for a in (6, 12, 24, 48)),
    )
    # The widest and the narrowest masks the table's configurations take, and the slices' thresholds
    # on the sweep's grid at the recovery configuration (the width paragraph).
    recovery_log_n = math.log2(
        accumulator_coefficients(LatticeVariant.KISHU, p["step_rank"], p["circuits"])
    )
    fig(
        "mask_bits_alpha1024",
        mask_coordinate_bits(max(MASK_ALPHA_GRID), log_n=recovery_log_n, digit_max=kishu_bits),
    )
    nine = [
        a
        for a in MASK_ALPHA_GRID
        if mask_length(a, log_n=recovery_log_n, digit_max=kishu_bits) == 9
    ]
    fig("mask_nine_slices_alpha", sig(max(nine)))
    fig("mask_attempts_nine_slices", sig(mask_attempts(max(nine)), 3))
    fig(
        "mask_tenth_slice_alpha",
        sig(
            min(
                a
                for a in MASK_ALPHA_GRID
                if mask_length(a, log_n=recovery_log_n, digit_max=kishu_bits) >= 10
            )
        ),
    )
    q, w4 = kishu_best("recovery", zk=True, count=4)
    fig("tx_recovery4_kishu_zk_note_s", secs(w4 / 4))
    fig("tx_recovery4_kishu_zk_rank", tex_step(step_rank_text(q)))
    # Several notes under one incoming viewing key, the key's part proved once
    # (the applications recovery_shared2 and recovery_shared4).
    assert RECOVERY_REDUCTIONS_DIGITS == 4_000 and REDUCTIONS_PIOP == (4000, 12000, 0)
    shared = {n: kishu_best(f"recovery_shared{n}", zk=True) for n in RECOVERY_SHARED_NOTES}
    # The IronwoodJoinSplit: its best configuration, and the best that proves it in one step
    # with no proof-carrying data, which pays no merge and makes the opening proof itself.
    js = "ironwood_joinsplit"
    js_p, js_w = kishu_best(js, HashPolicy.BLAKE2S, zk=True)
    fig("ijs_kishu_pcd_route", kishu_route(js_p["arith"]).value)
    fig("tx_ironwood_joinsplit_kishu_zk_s", secs(js_w))
    fig("tx_ironwood_joinsplit_kishu_zk_rank", tex_step(step_rank_text(js_p)))
    fig("tx_ironwood_joinsplit_kishu_zk_steps", tx_steps(js_p, js, HashPolicy.BLAKE2S))
    fig("tx_ironwood_joinsplit_kishu_zk_kb", kb(js_p["bytes"]))
    one_p = min(
        (
            p
            for p in shown(Family.KISHU_FP64_CONVENTIONAL, HashPolicy.BLAKE2S, zk=True)
            if p["step_prover"] is not None and tx_steps(p, js, HashPolicy.BLAKE2S, 1, True) == 1
        ),
        key=lambda p: tx_work(p, js, HashPolicy.BLAKE2S, 1, True),
    )
    one_w = tx_work(one_p, js, HashPolicy.BLAKE2S, 1, True)
    # The page counts the circuit's digits as its one proof has them.
    js_route = kishu_route(one_p["arith"])
    fig("ijs_kishu_route", js_route.value)
    fig("app_ironwood_joinsplit_kishu", millions(APP[js][one_p["arith"]][HashPolicy.BLAKE2S], 3))
    fig("ironwood_output_digits", fmt(round(ironwood_output_part(js_route)[0])))
    fig("tx_ironwood_joinsplit_one_step_s", secs(one_w))
    fig("tx_ironwood_joinsplit_one_step_rank", tex_step(step_rank_text(one_p)))
    fig("tx_ironwood_joinsplit_one_step_kb", kb(one_p["bytes"]))
    fig("tx_ironwood_joinsplit_one_step_less_pct", sig(100 * (1 - one_w / js_w), 2))
    fig(
        "tx_ironwood_joinsplit_one_step_opening_s",
        secs(tx_parts(one_p, js, HashPolicy.BLAKE2S, 1, True)["opening"]),
    )
    # The same at the 170-bit floor with BLAKE2b-384, in one step.
    level3 = dict(floor=LEVEL3_FLOOR, hashes=LEVEL3_BLAKE2B)
    one170_p = min(
        (
            p
            for p in shown(Family.KISHU_FP64_CONVENTIONAL, HashPolicy.BLAKE2S, zk=True, **level3)
            if p["step_prover"] is not None and tx_steps(p, js, HashPolicy.BLAKE2S, 1, True) == 1
        ),
        key=lambda p: tx_work(p, js, HashPolicy.BLAKE2S, 1, True),
    )
    one170_w = tx_work(one170_p, js, HashPolicy.BLAKE2S, 1, True)
    fig("tx_ironwood_joinsplit_level3_one_step_s", secs(one170_w))
    fig("tx_ironwood_joinsplit_level3_one_step_rank", tex_step(step_rank_text(one170_p)))
    fig("tx_ironwood_joinsplit_level3_one_step_kb", kb(one170_p["bytes"]))
    fig("tx_ironwood_joinsplit_level3_one_step_x", sig(one170_w / one_w))
    fig(
        "tx_ironwood_joinsplit_level3_one_step_opening_s",
        secs(tx_parts(one170_p, js, HashPolicy.BLAKE2S, 1, True)["opening"]),
    )
    # Where split accumulation is used (the Proof Systems page): the bandwidth above which
    # handing a masked accumulator to a helper that takes no time would beat opening it oneself,
    # for the IronwoodJoinSplit in one step.
    for tag, q in (("", one_p), ("level3_", one170_p)):
        digits = accumulator_coefficients(LatticeVariant.KISHU, q["step_rank"], q["circuits"])
        coordinate_bits = mask_coordinate_bits(
            MASK_ALPHA,
            challenge_l1(q["floor"]),
            math.log2(digits),
            DIGIT_MAX[LatticeVariant.KISHU],
        )
        response_bytes = digits * coordinate_bits / 8
        fig(f"split_{tag}response_mb", mb(response_bytes))
        fig(f"split_{tag}opening_s", secs(q["opening"]))
        fig(
            f"split_{tag}threshold_mbit",
            sig((response_bytes - q["bytes"]) * 8 / (q["opening"] / RATE_PER_S) / 1e6, 2),
        )
    guard(
        "opening_most_of_ironwood_joinsplit",
        "the opening is more than half of Kishu's zero-knowledge IronwoodJoinSplit in one step, at the 147-bit floor and at the 170-bit floor",
        one_p["opening"] > one_w / 2 and one170_p["opening"] > one170_w / 2,
    )
    # Which configurations have a measured opening.
    fig("opening_shapes", len({(r["preset"], r["log2_coefficients"]) for r in AKITA_OPENING_ROWS}))
    akita_own = [
        p
        for p in points
        if p["family"] in (Family.AKITA_FP64, Family.AKITA_FP128) and "opening" in p
    ]
    akita_zk = [p for p in akita_own if p["zk"]]
    fig("opening_akita_zk", len(akita_zk))
    fig("opening_unpriced_zk", sum(p["opening"] is None for p in akita_zk))
    fig("opening_unpriced_plain", sum(p["opening"] is None for p in akita_own if not p["zk"]))
    guard(
        "opening_measured_for_kishu",
        "every Kishu configuration has an opening between measured shapes; some zero-knowledge configurations of Akita's 64-bit and 128-bit fields, and fewer of those without zero knowledge, have none; and the configurations of Akita over Pasta carry no opening",
        all(p["opening"] is not None for p in points if p["family"] in KISHU)
        and 0
        < sum(p["opening"] is None for p in akita_own if not p["zk"])
        < sum(p["opening"] is None for p in akita_zk)
        < len(akita_zk)
        and not any(
            "opening" in p
            for p in points
            if p["family"] in (Family.AKITA_PASTA, Family.AKITA_PASTA_Q64, Family.AKITA_PASTA_SIS)
        ),
    )
    # The fills of the measured polynomials agree, so the model reads the uniform one.
    fills = {}
    for r in AKITA_OPENING_ROWS:
        fills.setdefault((r["preset"], r["log2_coefficients"]), []).append(float(r["prove_ms"]))
    guard(
        "opening_fill_does_not_matter",
        "the opening's time for a polynomial filled uniformly and as a rounded Gaussian agrees to within a twentieth at every measured shape that has more than one fill",
        all(max(v) < 1.05 * min(v) for v in fills.values() if len(v) > 1)
        and sum(len(v) > 1 for v in fills.values()) >= 10,
    )

    def one_step(app, **level):
        """Kishu's zero-knowledge configuration of least work among those that prove `app` in
        one step with no proof-carrying data, and that work."""
        p = min(
            (
                p
                for p in shown(Family.KISHU_FP64_CONVENTIONAL, HashPolicy.BLAKE2S, zk=True, **level)
                if p["step_prover"] is not None
                and tx_steps(p, app, HashPolicy.BLAKE2S, 1, True) == 1
            ),
            key=lambda p: tx_work(p, app, HashPolicy.BLAKE2S, 1, True),
        )
        return p, tx_work(p, app, HashPolicy.BLAKE2S, 1, True)

    # A Bonsai verifier alone, as specified and in its variants, in one step at each floor.
    bonsai_w = {}
    for app in BONSAI_APPS:
        for tag, level in (("level3_", level3), ("", {})):
            b_p, bonsai_w[app, tag] = one_step(app, **level)
            fig(f"tx_{app}_{tag}one_step_s", secs(bonsai_w[app, tag]))
            fig(f"tx_{app}_{tag}one_step_rank", tex_step(step_rank_text(b_p)))
            fig(f"tx_{app}_{tag}one_step_kb", kb(b_p["bytes"]))
        fig(f"app_{app}_kishu", millions(APP[app][KISHU_ARITHS[0]][HashPolicy.BLAKE2S], 3))
    # The IronwoodJoinSplit's variants likewise, each with its digits as that proof has them.
    for app in IJS_VARIANTS:
        for tag, level in (("level3_", level3), ("", {})):
            v_p, v_w = one_step(app, **level)
            fig(f"tx_{app}_{tag}one_step_s", secs(v_w))
            fig(f"tx_{app}_{tag}one_step_rank", tex_step(step_rank_text(v_p)))
            fig(f"tx_{app}_{tag}one_step_kb", kb(v_p["bytes"]))
        fig(f"app_{app}_kishu", millions(APP[app][v_p["arith"]][HashPolicy.BLAKE2S], 3))
    # What Bonsai Lite auth adds to the IronwoodJoinSplit, by the route of its one proof.
    auth_added = {
        notes: ijs_variant_cost(one_p["arith"], HashPolicy.BLAKE2S, notes, True)
        - ijs_variant_cost(one_p["arith"], HashPolicy.BLAKE2S, notes, False)
        for notes in (IRONWOOD_JOINSPLIT_INPUTS, *IJS_VARIANT_NOTES)
    }
    fig("ijs_auth_added_kishu", millions(auth_added[IRONWOOD_JOINSPLIT_INPUTS], 3))
    guard(
        "ijs_bonsai_lite_auth_adds_the_same_at_every_size",
        "Bonsai Lite auth adds the same digits to the IronwoodJoinSplit in Kishu at each size that the model has",
        len(auth_added) > 1
        and all(
            math.isclose(added, auth_added[IRONWOOD_JOINSPLIT_INPUTS])
            for added in auth_added.values()
        ),
    )
    # The compressions that the two authorizations share, and the selection that sharing takes.
    shared_ops = {Op.BLAKE2B: len(IJS_AUTH_MESSAGE_SELECTS), Op.REDUCTION: 1}
    fig("ijs_auth_shared_compressions", NUMBER_WORDS[shared_ops[Op.BLAKE2B]])
    fig(
        "ijs_auth_shared_kishu",
        fmt(round(ops_units(shared_ops, one_p["arith"], HashPolicy.BLAKE2S))),
    )
    fig(
        "ijs_auth_shared_ands",
        fmt(round(ops_units(shared_ops, Arithmetization.BOOLEAN, HashPolicy.BLAKE2S))),
    )
    fig("ijs_auth_selection_kishu_digits", ijs_auth_selection_units(one_p["arith"]))
    fig("ijs_auth_selection_kishu_terms", fmt(ijs_auth_selection_terms()))
    fig("ijs_auth_selection_ands", fmt(ijs_auth_selection_units(Arithmetization.BOOLEAN)))
    fig("ijs_auth_range_kishu_digits", ijs_auth_range_units(one_p["arith"]))
    fig("ijs_auth_range_ands", ijs_auth_range_units(Arithmetization.BOOLEAN))
    fig("ijs_auth_first_stage_bytes", IJS_AUTH_FIRST_STAGE_BYTES)
    fig(
        "ijs_auth_blake2b_compressions",
        IRONWOOD_JOINSPLIT_PARTS["keys"][1][Op.BLAKE2B] + sum(BONSAI_LITE_BLAKE2B_SHARED.values()),
    )
    guard(
        "ijs_largest_variant_is_largest_either_auth_in_17",
        "the model's largest IronwoodJoinSplit has as many notes as the largest statement with either authorization that fits the prototype's layout of 2^17 words, with the prototype's own hash and depth",
        zakura_largest("ijs-with-bonsai-lite", "blake2s", 32, 17)[0] == max(IJS_VARIANT_NOTES),
    )
    # The same applications in the other families that compete, BitZ and Flock, each at its
    # best configuration with zero knowledge. Neither has a configuration at the 170-bit floor.
    others = {}
    ALONE = {Family.BITZ_ARC: Family.BITZ_REC}  # a proof alone is the family's with no ARC
    for name, family in (("bitz", Family.BITZ_ARC), ("flock", Family.FLOCK_ARC)):
        assert not shown(family, zk=True, **level3)
        others[name] = {}
        for app in (js, *IJS_VARIANTS, *BONSAI_APPS, "leansphincs_blake3"):
            # In one proof with no proof-carrying data where a configuration proves it so, and
            # with it otherwise. The leanSPHINCS verifier is a hardware wallet's leaf, which is
            # handed over, so it is priced with proof-carrying data.
            o_p, o_w = (
                (None, math.inf)
                if app == "leansphincs_blake3"
                else best_for(ALONE.get(family, family), app, zk=True, nopcd=True)
            )
            alone = o_p is not None
            if not alone:
                o_p, o_w = best_for(family, app, zk=True)
            others[name][app] = (o_p, o_w, alone)
            units = APP[app][o_p["arith"]][HashPolicy.BLAKE2S]
            fig(f"app_{app}_{name}", millions(units, 3))
            fig(f"tx_{app}_{name}_zk_s", secs(o_w))
            fig(f"tx_{app}_{name}_zk_steps", tx_steps(o_p, app, HashPolicy.BLAKE2S, 1, alone))
            fig(f"tx_{app}_{name}_zk_kb", kb(o_p["nopcd_bytes"] if alone else o_p["bytes"]))
    fig("tx_recovery_flock_zk_s", secs(best_for(Family.FLOCK_ARC, "recovery", zk=True)[1]))
    bitz_js, flock_js = others["bitz"][js], others["flock"][js]
    # Hinoki's measurements, and this model's BitZ beside them.
    hk, hvar = HINOKI, HINOKI_VARIANTS
    hk_masked = hinoki_variant_record(HINOKI_MASKED)
    hy, hy_joined = (
        hinoki_record_of(HINOKI_HYBRID_VARIANTS[n]) for n in (HINOKI_HYBRID, HINOKI_HYBRID_JOINED)
    )
    hyv = HINOKI_HYBRID_VARIANTS
    hk_verify = statistics.median(hk["verify_ms"])
    hk_traced = hk["traced_prove_ms"]
    fig("hinoki_prove_s", sig(HINOKI_PROVE_S, 3))
    fig("hinoki_verify_ms", sig(hk_verify, 3))
    fig("hinoki_synthesis_ms", sig(statistics.median(hk["synthesis_ms"]), 3))
    fig("hinoki_proof_kb", kb(hk["proof_bytes"]))
    fig("hinoki_prove_peak_mb", fmt(round(hk["prove_peak_bytes"] / 1e6)))
    fig("hinoki_held_mb", fmt(round((hk["peak_bytes"] - hk["prove_peak_bytes"]) / 1e6)))
    fig("hinoki_witness_bits_m", millions(hk["witness_bits"], 3))
    fig("hinoki_padded_bits", tex_pow2(hk["padded_log"]))
    fig("hinoki_binary_bits_m", millions(hk["binary_bits"], 3))
    fig("hinoki_equations", fmt(hk["equations"]))
    fig("hinoki_products", fmt(hk["products"]))
    fig("hinoki_tree_levels", hk["tree_levels"])
    fig("hinoki_rate_first", f"1/{2 ** hk['rate_logs'][0]}")
    fig("hinoki_rate_second", f"1/{2 ** hk['rate_logs'][1]}")
    fig("hinoki_rows", tex_pow2(hk["rows_log"]))
    fig("hinoki_query_grinding_bits", hk["query_grinding_bits"])
    fig("hinoki_masked_prove_s", sig(hk_masked["prove_ms"][0] / 1000, 3))
    fig("hinoki_masked_verify_ms", sig(hk_masked["verify_ms"][0], 3))
    fig("hinoki_masked_proof_kb", kb(hk_masked["proof_bytes"]))
    fig("hinoki_masked_prove_peak_mb", fmt(round(hk_masked["prove_peak_bytes"] / 1e6)))
    masking_time = hk_masked["prove_ms"][0] / hk["prove_ms"][0] - 1
    masking_bytes = hk_masked["proof_bytes"] - hk["proof_bytes"]
    fig("hinoki_masking_time_pct", sig(100 * masking_time, 2))
    fig("hinoki_masking_bytes", fmt(int(round(masking_bytes, -2))))
    fig("hinoki_product_trees_pct", round(100 * hk["stage_ms"]["product_trees"] / hk_traced))
    fig(
        "hinoki_sumchecks_pct",
        round(100 * (hk["stage_ms"]["products"] + hk["stage_ms"]["bits"]) / hk_traced),
    )
    fig("hinoki_binary_pct", round(100 * hk["stage_ms"]["binary"] / hk_traced))
    fig("hinoki_commitment_pct", round(100 * hk["stage_ms"]["commitment"] / hk_traced))
    fig("hinoki_witness_stage_pct", round(100 * hk["stage_ms"]["witness"] / hk_traced))
    head_js_s = zakura_plotted_record("ironwood_joinsplit")["prove_ms"] / 1000
    fig("hinoki_over_bitz_x", sig(head_js_s * RATE_PER_S / bitz_js[1], 2))
    guard(
        "bitz_probably_optimistic",
        "Hinoki's measured time for the IronwoodJoinSplit with zero-knowledge masking is over three times this model's time for BitZ in one proof with zero knowledge",
        head_js_s * RATE_PER_S > 3 * bitz_js[1],
    )
    # Masked hybrid profiles and baseline controls.
    fig("hinoki_plotted_hybrid", len(HINOKI_PLOTTED_HYBRID))
    fig("hinoki_plotted_rates", len(HINOKI_PLOTTED_RATES))
    assert len(HINOKI_PLOTTED_HYBRID) + len(HINOKI_PLOTTED_RATES) > 1  # the page says "rates"
    fig("hinoki_plotted_hybrid_rates", len(HINOKI_PLOTTED_HYBRID) + len(HINOKI_PLOTTED_RATES))
    fig("hinoki_hybrid_prove_s", sig(hy["prove_ms"][0] / 1000, 3))
    fig("hinoki_hybrid_proof_kb", kb(hy["proof_bytes"]))
    fig("hinoki_hybrid_verify_ms", sig(hy["verify_ms"][0], 3))
    fig("hinoki_hybrid_prove_peak_mb", fmt(round(hy["prove_peak_bytes"] / 1e6)))
    fig("hinoki_hybrid_joined_ms", round(hy_joined["prove_ms"][0]))
    fig("hinoki_hybrid_separate_ms", round(hy_joined["prove_ms"][0] - hy["prove_ms"][0]))
    fig("hinoki_hybrid_less_pct", round(100 * (1 - hy["prove_ms"][0] / hk_masked["prove_ms"][0])))
    hybrid_row = hyv[HINOKI_HYBRID]
    hybrid_trees = hybrid_row["opening_product_reduction_ms"]
    hybrid_beep = hybrid_row["opening_BEEP_opening_ms"]
    fig("hinoki_hybrid_commit_ms", sig(hybrid_row["commit_ms"], 3))
    fig("hinoki_hybrid_pallas_ms", sig(hybrid_row["Pallas_reductions_ms"], 3))
    fig("hinoki_hybrid_bits_ms", sig(hybrid_row["bit_sumcheck_ms"], 3))
    fig("hinoki_hybrid_opening_ms", round(hybrid_row["opening_ms"]))
    fig("hinoki_hybrid_trees_ms", sig(hybrid_trees, 3))
    fig("hinoki_hybrid_beep_ms", sig(hybrid_beep, 3))
    fig("hinoki_hybrid_fingerprints_ms", sig(hybrid_row["opening_fingerprints_ms"], 2))
    hybrid_binary = hybrid_row["opening_binary_claim_ms"]
    fig("hinoki_hybrid_binary_ms", sig(hybrid_binary, 3))
    fig("hinoki_hybrid_ring_switch_ms", sig(hybrid_row["opening_ring_switch_ms"], 3))
    fig(
        "hinoki_hybrid_binary_pct",
        round(100 * hybrid_binary / hybrid_row["traced_prove_ms"]),
    )
    hybrid_rows = []
    for name, what in (
        (HINOKI_HYBRID, "hybrid, " + HINOKI_HYBRID_PROFILES[HINOKI_HYBRID]),
        (HINOKI_HYBRID_JOINED, "hybrid, " + HINOKI_HYBRID_PROFILES[HINOKI_HYBRID_JOINED]),
        (HINOKI_MASKED, "the record's prover, compact masking (control)"),
        (HINOKI_UNMASKED, "the record's prover, no masking (control)"),
    ):
        v = hyv[name]
        cells = [
            f"{round(v['prove_ms'])} ms",
            f"{round(v['verify_ms'])} ms",
            f"{sig(v['proof_bytes'] / 1000, 3)} kbytes",
            f"{round(v['prove_peak_bytes'] / 1e6)} Mbytes",
        ]
        hybrid_rows.append(
            f"<tr><td>{what}</td>"
            + "".join(f'<td style="text-align: right">{c}</td>' for c in cells)
            + "</tr>"
        )
    fig("hinoki_hybrid_rows", "\n" + "\n".join(hybrid_rows))
    control_faster = [1 - hyv[n]["prove_ms"] / hvar[n]["prove_ms"] for n in HINOKI_HYBRID_CONTROLS]
    fig("hinoki_hybrid_control_faster_min_pct", round(100 * min(control_faster)))
    fig("hinoki_hybrid_control_faster_max_pct", round(100 * max(control_faster)))
    # The sweep of the first code's rate.
    rate_of = hinoki_rate_variant
    right = lambda c: f'<td style="text-align: right">{c}</td>'
    fig(
        "hinoki_rates_rows",
        "\n"
        + "\n".join(
            f"<tr><td>{what}</td>"
            + right(f"1/{2**log}")
            + right(f"{round(v['prove_ms'])} ms")
            + right(f"{round(v['verify_ms'])} ms")
            + right(f"{sig(v['proof_bytes'] / 1000, 3)} kbytes")
            + right(f"{round(v['commit_ms'])} ms")
            + right(f"{round(v['opening_BEEP_grinding_ms'])} ms")
            + "</tr>"
            for prover, what in HINOKI_RATE_PROVERS.items()
            for log in HINOKI_RATE_LOGS
            for v in [rate_of(prover, log)]
        ),
    )
    hybrid_rates = [rate_of(HINOKI_HYBRID, log) for log in HINOKI_RATE_LOGS]
    fig("hinoki_rates_first", f"1/{2 ** HINOKI_RATE_LOGS[0]}")
    fig("hinoki_rates_last", f"1/{2 ** HINOKI_RATE_LOGS[-1]}")
    fig("hinoki_rates_prove_first_ms", round(hybrid_rates[0]["prove_ms"]))
    fig("hinoki_rates_prove_last_ms", round(hybrid_rates[-1]["prove_ms"]))
    fig("hinoki_rates_commit_first_ms", round(hybrid_rates[0]["commit_ms"]))
    fig("hinoki_rates_commit_last_ms", round(hybrid_rates[-1]["commit_ms"]))
    hybrid_rest = [v["prove_ms"] - v["commit_ms"] for v in hybrid_rates]
    fig("hinoki_rates_rest_min_ms", round(min(hybrid_rest)))
    fig("hinoki_rates_rest_max_ms", round(max(hybrid_rest)))
    fig("hinoki_rates_kb_first", f"{sig(hybrid_rates[0]['proof_bytes'] / 1000, 3)} kbytes")
    fig("hinoki_rates_kb_last", f"{sig(hybrid_rates[-1]['proof_bytes'] / 1000, 3)} kbytes")
    fig(
        "hinoki_rates_size_pct",
        round(100 * (hybrid_rates[0]["proof_bytes"] / hybrid_rates[-1]["proof_bytes"] - 1)),
    )
    slack_sizes = [
        HINOKI_RATE_VARIANTS[f"hybrid-slack{suffix}"]["proof_bytes"]
        / HINOKI_RATE_VARIANTS[f"hybrid{suffix}"]["proof_bytes"]
        for suffix in ("", "-rate16", "-rate32")
    ]
    fig("hinoki_slack_size_pct", sig(100 * max(abs(r - 1) for r in slack_sizes), 2))
    plain_rates = [rate_of(HINOKI_UNMASKED, log) for log in HINOKI_RATE_LOGS]
    # The profiles, and which of them are configurations.
    masking_of = lambda v: (
        "none"
        if hinoki_masking_kind(v) == "none"
        else "compact"
        if "compact" in v["ladder"]
        else "full"
    )
    right = lambda c: f'<td style="text-align: right">{c}</td>'
    profile_rows = []
    for masked in (False, True):
        names = hinoki_profiles(masked)
        for name in names:
            v, least = hvar[name], hinoki_profile_product(names[0])
            rates = [2 ** int(x) for x in v["ladder"].rsplit(":", 1)[1].split("-")]
            cells = [
                f"1/{rates[0]}, 1/{rates[1]}",
                f"by {2 ** round(v['fold'])}",
                f"{round(v['grinding'])} bits",
                tex_pow2(round(v["rows_log"])),
                f"{round(v['prove_ms'])} ms",
                f"{round(v['verify_ms'])} ms",
                f"{sig(v['proof_bytes'] / 1000, 3)} kbytes",
                f"{round(v['prove_peak_bytes'] / 1e6)} Mbytes",
                "least"
                if name == names[0]
                else f"+{sig(100 * (hinoki_profile_product(name) / least - 1), 2)}%",
                "yes" if name in HINOKI_PLOTTED_PROFILES[masked] else "no",
            ]
            profile_rows.append(
                f"<tr><td>{masking_of(v)}</td>" + "".join(map(right, cells)) + "</tr>"
            )
    fig("hinoki_profile_rows", "\n" + "\n".join(profile_rows))
    fig("hinoki_profile_threshold_pct", round(100 * (HINOKI_PROFILE_THRESHOLD - 1)))
    fig("hinoki_profiles", sum(hinoki_masking_kind(v) != "partial" for v in hvar.values()))
    # The masking by layer.
    layer_ms = [hvar[name]["prove_ms"] for name, _ in HINOKI_LAYERS]
    layer_added = {
        name: after - before
        for (name, _), before, after in zip(HINOKI_LAYERS[1:], layer_ms, layer_ms[1:])
    }
    layers_total = layer_ms[-1] - layer_ms[0]
    layers_pallas = layer_added["layer-pallas-bits"] + layer_added["masked"]
    layer_rows = []
    for (name, what), ms in zip(HINOKI_LAYERS, layer_ms):
        v = hvar[name]
        cells = [
            f"{round(ms)} ms",
            f"{layer_added[name]:+.0f} ms" if name in layer_added else "",
            f"{sig(v['proof_bytes'] / 1000, 3)} kbytes",
            f"{round(v['verify_ms'])} ms",
            f"{round(v['prove_peak_bytes'] / 1e6)} Mbytes",
        ]
        layer_rows.append(f"<tr><td>{what}</td>" + "".join(map(right, cells)) + "</tr>")
    fig("hinoki_layer_rows", "\n" + "\n".join(layer_rows))
    fig("hinoki_layers", len(HINOKI_LAYERS) - 1)
    fig("hinoki_layers_total_ms", round(layers_total))
    fig("hinoki_layer_opening_ms", round(layer_added["layer-opening"]))
    fig("hinoki_layer_opening_pct", round(100 * layer_added["layer-opening"] / layers_total))
    fig("hinoki_layers_pallas_ms", sig(layers_pallas, 2))
    fig("hinoki_layers_pallas_pct", round(100 * layers_pallas / layers_total))
    compact_added = hk_masked["prove_ms"][0] - hk["prove_ms"][0]
    fig("hinoki_compact_added_ms", round(compact_added))
    fig("hinoki_plotted_masked", len(HINOKI_PLOTTED_PROFILES[True]))
    fig("hinoki_plotted_unmasked", len(HINOKI_PLOTTED_PROFILES[False]))
    full = hvar["masked"]
    fig("hinoki_masked_full_ms", round(full["prove_ms"]))
    fig("hinoki_masked_full_kb", sig(full["proof_bytes"] / 1000, 3))
    by_rows = {
        round(v["rows_log"]): v
        for v in map(hvar.get, hinoki_profiles(True))
        if all(v[k] == hvar[HINOKI_MASKED][k] for k in ("ladder", "fold", "grinding"))
    }
    own_rows = hk_masked["rows_log"]
    fig("hinoki_rows_wide", tex_pow2(own_rows - 1))
    fig("hinoki_rows_tall", tex_pow2(own_rows + 1))
    fig(
        "hinoki_rows_wide_bytes_pct",
        round(100 * (by_rows[own_rows - 1]["proof_bytes"] / by_rows[own_rows]["proof_bytes"] - 1)),
    )
    fig(
        "hinoki_rows_tall_time_pct",
        round(100 * (by_rows[own_rows + 1]["prove_ms"] / by_rows[own_rows]["prove_ms"] - 1)),
    )
    # What the circuits are made of, by the census.
    census = HINOKI_CENSUS["joinsplit"]
    total = census["(total)"]
    binary_parts = {
        k.removeprefix("binary relation: "): v
        for k, v in census.items()
        if k.startswith("binary relation: ")
    }
    kinds = {
        "sinsemilla": ("Sinsemilla additions", "Sinsemilla symbol"),
        "fixed": ("select fixed-base window", "incomplete fixed-base addition"),
        "variable": ("variable-base scalar mul", "overflow check"),
    }
    kind_share = {
        name: {k: sum(census[r][k] for r in regions) / total[k] for k in ("bits", "products")}
        for name, regions in kinds.items()
    }
    fig("hinoki_census_bits_m", millions(total["bits"], 3))
    for name, shares in kind_share.items():
        fig(f"hinoki_census_{name}_bits_pct", round(100 * shares["bits"]))
        fig(f"hinoki_census_{name}_products_pct", round(100 * shares["products"]))
    fig("hinoki_census_windows", fmt(census["select fixed-base window"]["regions"]))
    fig("hinoki_census_incomplete", fmt(census["incomplete fixed-base addition"]["regions"]))
    fig("hinoki_census_complete", fmt(census["complete point addition"]["regions"]))
    gadget = hinoki_gadget_costs()
    fig("hinoki_gadget_fixed_bits", fmt(int(round(gadget["fixed_base_full"][0], -2))))
    fig("hinoki_gadget_fixed_products", fmt(int(round(gadget["fixed_base_full"][1], -1))))
    fig("hinoki_gadget_variable_bits", fmt(int(round(gadget["variable_base"][0], -2))))
    fig("hinoki_gadget_variable_products", fmt(int(round(gadget["variable_base"][1], -1))))
    fig("hinoki_gadget_chunk_bits", fmt(int(round(gadget["sinsemilla_chunk"][0], -1))))
    fig("hinoki_gadget_chunk_products", round(gadget["sinsemilla_chunk"][1]))
    fig("hinoki_gadget_poseidon_bits", fmt(int(round(gadget["poseidon"][0], -2))))
    fig("hinoki_gadget_poseidon_products", fmt(round(gadget["poseidon"][1])))
    # The binary relation by part: its bits, inputs and gates together.
    (path_part,) = [v for k, v in binary_parts.items() if k.startswith("BLAKE3 path")]
    blake2b_parts = {
        int(k.split()[2]): v for k, v in binary_parts.items() if k.startswith("BLAKE2b of")
    }
    blake2b_compressions = sum(
        v["regions"] * ceil_div(n, BLAKE2B_BLOCK_BYTES) for n, v in blake2b_parts.items()
    )
    blake2b_bits = sum(v["bits"] for v in blake2b_parts.values())
    blake2b_each = [
        v["bits"] / v["regions"] / ceil_div(n, BLAKE2B_BLOCK_BYTES)
        for n, v in blake2b_parts.items()
    ]
    path_compressions = hk["tree_levels"] + 1
    fig("hinoki_binary_path_bits", fmt(path_part["bits"] // path_part["regions"]))
    fig(
        "hinoki_binary_blake3_bits",
        fmt(int(round(path_part["bits"] / path_part["regions"] / path_compressions, -2))),
    )
    fig("hinoki_binary_blake2b_compressions", blake2b_compressions)
    fig("hinoki_binary_blake2b_bits", fmt(int(round(blake2b_bits / blake2b_compressions, -2))))
    fig("hinoki_binary_blake2b_bits_min", fmt(int(round(min(blake2b_each), -2))))
    fig("hinoki_binary_blake2b_bits_max", fmt(int(round(max(blake2b_each), -2))))
    # The rates.
    hr = HINOKI_RATES
    fig("hinoki_rate_bit_ns", sig(hr["bit_ns"], 2))
    fig("hinoki_rate_product_us", sig(hr["product_ns"] / 1000, 2))
    fig("hinoki_rate_codeword_ns", sig(hr["codeword_ns"], 2))
    fig("hinoki_rate_profile_ms", sig(hr["profile_ms"], 2))
    fig("hinoki_rate_binary_gate_ns", sig(hr["binary_gate_ns"], 2))
    fig("hinoki_rate_binary_bit_ns", sig(hr["binary_bit_ns"], 2))
    fig("hinoki_trace_overhead_pct", sig(100 * abs(hk_traced / 1000 / HINOKI_PROVE_S - 1), 2))
    fig("hinoki_fill_pct", round(100 * hk["witness_bits"] / 2 ** hk["padded_log"]))
    # The rates return the measured circuit's own time: a check of the code, not of the rates.
    assert abs(sum(hinoki_parts(hk).values()) - hk_traced) < 0.05
    assert (
        abs(
            hinoki_estimate_ms(
                hk["witness_bits"], hk["products"], hk["binary_gates"], hk["binary_bits"]
            )
            - hk_traced
        )
        < 0.05
    )
    # The estimates for other circuits, and the checks of the inventory behind them.
    _, js_notes = hinoki_inventory("ironwood_joinsplit")
    js_built = hinoki_counts("ironwood_joinsplit", rest=(0, 0))
    design_names = {"built": "as built", "hashes": "hashes alone"}
    estimate_rows = []
    estimated_apps = list(dict.fromkeys(app for app, _ in HINOKI_ESTIMATES))
    assert set(estimated_apps) <= set(HINOKI_APP_TITLES), set(estimated_apps) - set(
        HINOKI_APP_TITLES
    )
    table_apps = sorted({"ironwood_joinsplit", *estimated_apps}, key=list(HINOKI_APP_TITLES).index)
    for app in table_apps:
        title = HINOKI_APP_TITLES[app]
        for design in HINOKI_DESIGNS:
            if (app, design) == ("ironwood_joinsplit", "built"):
                cells = (
                    "as built, measured",
                    millions(hk["witness_bits"], 3),
                    fmt(hk["products"]),
                    f"{sig(HINOKI_PROVE_S, 3)} s",
                    kb(hk["proof_bytes"]),
                    f"{round(hk_verify)} ms",
                )
            elif (app, design) in HINOKI_ESTIMATES:
                e = HINOKI_ESTIMATES[app, design]
                cells = (
                    design_names[design],
                    millions(e["witness_bits"], 3),
                    fmt(int(round(e["products"], -2))),
                    f"{sig(e['prove_ms'] / 1000, 3)} s",
                    kb(e["proof_bytes"]),
                    f"{round(e['verify_ms'])} ms",
                )
            else:
                continue
            estimate_rows.append(
                f"<tr><td>{title}</td><td>{cells[0]}</td>"
                + "".join(map(right, cells[1:]))
                + "</tr>"
            )
    fig("hinoki_estimate_rows", "\n" + "\n".join(estimate_rows))
    # Each estimate's time by what it follows, in milliseconds, untraced.
    untraced = HINOKI_PROVE_S * 1000 / hk_traced
    part_names = ("bits", "products", "binary", "packing", "codeword", "profile")

    def estimate_parts(e):
        record = dict(
            witness_bits=e["witness_bits"],
            products=e["products"],
            binary_gates=e["binary_bits"],
            binary_bits=e["binary_bits"],
            padded_log=e["padded_log"] + hk["rate_logs"][0],
            rate_logs=(0,),
        )
        return hinoki_parts(record, HINOKI_RATES)

    part_rows, hash_parts = [], []
    for app in table_apps:
        for design in HINOKI_DESIGNS:
            if (app, design) == ("ironwood_joinsplit", "built"):
                parts, name = hinoki_parts(hk), "as built, measured"
            elif (app, design) in HINOKI_ESTIMATES:
                parts = estimate_parts(HINOKI_ESTIMATES[app, design])
                name = design_names[design]
            else:
                continue
            if design == "hashes":
                hash_parts.append(parts)
            cells = [f"{fmt(round(parts[k] * untraced))} ms" for k in part_names]
            cells.append(f"{fmt(round(sum(parts.values()) * untraced))} ms")
            part_rows.append(
                f"<tr><td>{HINOKI_APP_TITLES[app]}</td><td>{name}</td>"
                + "".join(map(right, cells))
                + "</tr>"
            )
    fig("hinoki_parts_rows", "\n" + "\n".join(part_rows))
    hash_bit_shares = [parts["bits"] / sum(parts.values()) for parts in hash_parts]
    fig("hinoki_hash_bits_share_pct", round(100 * statistics.mean(hash_bit_shares)))
    fig("hinoki_inventory_bits_pct", round(100 * js_built[0] / total["bits"]))
    fig("hinoki_inventory_products_pct", round(100 * js_built[1] / total["products"]))
    fig("hinoki_rest_bits", fmt(int(round(HINOKI_REST[0], -3))))
    fig("hinoki_rest_products", fmt(int(round(HINOKI_REST[1], -1))))
    windows = ceil_div(BITS_PER_VALUE, HINOKI_WINDOW_BITS)
    recovery_estimate = HINOKI_ESTIMATES["recovery", "built"]
    fig("hinoki_recovery_estimate_ms", round(recovery_estimate["prove_ms"]))
    vstages = HINOKI_VERIFY_STAGE_MS
    fig(
        "hinoki_verify_product_us",
        sig(
            1000
            * sum(ms for k, ms in vstages.items() if k in HINOKI_VERIFY_PRODUCT_STAGES)
            / hk["products"],
            2,
        ),
    )
    fig("hinoki_verify_gate_ns", sig(1e6 * vstages["binary"] / hk["binary_gates"], 2))
    fig("hinoki_and_bits_blake3", sig(HINOKI_AND_BITS["blake3"], 3))
    fig("hinoki_and_bits_blake2b", sig(HINOKI_AND_BITS["blake2b"], 3))
    fig("hinoki_priced_log_min", tex_pow2(min(HINOKI_PRICED_PADDED_LOGS)))
    fig("hinoki_priced_log_max", tex_pow2(max(HINOKI_PRICED_PADDED_LOGS)))
    fig(
        "hinoki_hash_apps_unpriced",
        len(hinoki_hash_applications()) - sum(design == "hashes" for _, design in HINOKI_ESTIMATES),
    )
    # ---- At earlier revisions: the replay's checks, the opening's profiles, and the grid's shape.
    he, her, replay = HINOKI_EARLIER, HINOKI_EARLIER_RATES, HINOKI_REPLAY["circuits"]
    fig("hinoki_earlier_prove_s", sig(HINOKI_EARLIER_PROVE_S, 3))
    fig("hinoki_earlier_verify_ms", sig(statistics.median(he["verify_ms"]), 3))
    fig("hinoki_earlier_proof_kb", kb(he["proof_bytes"]))
    fig("hinoki_earlier_witness_bits_m", millions(he["witness_bits"], 3))
    fig("hinoki_earlier_products", fmt(he["products"]))
    fig("hinoki_earlier_less_time_pct", round(100 * (1 - HINOKI_PROVE_S / HINOKI_EARLIER_PROVE_S)))
    verify_by_circuit = {
        c: [
            r["verify_ms"]
            for r in HINOKI_PROFILE_ROWS
            if r["circuit"] == c and r["rows_log"] == HINOKI_PROFILE["rows_log"]
        ]
        for c in replay
    }
    verify_off = {
        c: hinoki_verify_ms(
            r["products"],
            r["binary_gates"],
            r["padded_log"],
            stages=HINOKI_EARLIER_VERIFY_STAGE_MS,
            record=he,
        )
        / statistics.median(verify_by_circuit[c])
        - 1
        for c, r in replay.items()
    }
    fig("hinoki_verify_action_ms", sig(statistics.median(verify_by_circuit["action"]), 2))
    fig("hinoki_verify_recovery_ms", round(statistics.median(verify_by_circuit["recovery"])))
    fig("hinoki_verify_action_off_pct", round(100 * verify_off["action"]))
    fig("hinoki_verify_recovery_off_pct", round(100 * verify_off["recovery"]))
    fig("hinoki_earlier_rate_binary_gate_ns", sig(her["binary_gate_ns"], 2))
    # The replay's check of the earlier revision's rates.
    fig("hinoki_replay_action_bits_m", millions(replay["action"]["witness_bits"], 3))
    fig("hinoki_replay_action_products", fmt(replay["action"]["products"]))

    def sweep_row(circuit, rate_log, rows=HINOKI_RATE_ROWS, **profile):
        (row,) = [
            r
            for r in rows
            if r["circuit"] == circuit
            and r["first_rate_log"] == rate_log
            and all(r[k] == v for k, v in profile.items())
        ]
        return row

    def sweep_off(row):
        record = hinoki_row_record(row)
        return sum(hinoki_parts(record, her).values()) / row["prove_ms"] - 1

    # The rows at first rates of 1/16 to 1/64 check the rates; at 1/128 the grinding has grown.
    checked = [r for r in HINOKI_RATE_ROWS if r["first_rate_log"] <= 6]
    offs = [sweep_off(r) for r in checked]
    fig("hinoki_sweep_checked", len(checked))
    fig("hinoki_sweep_off_pct_min", sig(100 * min(abs(x) for x in offs), 2))
    fig("hinoki_sweep_off_pct_max", sig(100 * max(abs(x) for x in offs), 2))
    low_rate = sweep_row("action", 7)
    fig("hinoki_sweep_low_rate_off_pct", sig(100 * abs(sweep_off(low_rate)), 2))
    recovery_row = sweep_row("recovery", he["rate_logs"][0])
    binary_est = her["binary_gate_ns"] * replay["recovery"]["binary_gates"] / 1e6
    binary_measured = recovery_row["binary_sumcheck_ms"]
    fig("hinoki_replay_binary_over_pct", round(100 * (binary_est / binary_measured - 1)))
    fig(
        "hinoki_replay_binary_gate_ns",
        sig(binary_measured / replay["recovery"]["binary_gates"] * 1e6, 2),
    )
    fills = [c["witness_bits"] / 2 ** c["padded_log"] for c in (he, *replay.values())]
    fig("hinoki_fill_pct_min", round(100 * min(fills)))
    fig("hinoki_fill_pct_max", round(100 * max(fills)))
    # What follows the codeword and what the witness, by the sweep.
    commit_ns = [
        r["commit_ms"] / hinoki_codeword_bits(hinoki_row_record(r)) * 1e6
        for r in HINOKI_PROFILE_ROWS
    ]
    beep_work_ns = [
        (r["beep_ms"] - r["beep_grinding_ms"]) / replay[r["circuit"]]["witness_bits"] * 1e6
        for r in HINOKI_PROFILE_ROWS
    ]
    codeword_logs = [
        round(math.log2(hinoki_codeword_bits(hinoki_row_record(r)))) for r in HINOKI_PROFILE_ROWS
    ]
    fig("hinoki_commit_ns_min", sig(min(commit_ns), 2))
    fig("hinoki_commit_ns_max", sig(max(commit_ns), 2))
    fig("hinoki_codeword_log_min", tex_pow2(min(codeword_logs)))
    fig("hinoki_codeword_log_max", tex_pow2(max(codeword_logs)))
    fig("hinoki_beep_work_ns_min", sig(min(beep_work_ns), 2))
    fig("hinoki_beep_work_ns_max", sig(max(beep_work_ns), 2))
    action_rates = sorted(
        (r for r in HINOKI_RATE_ROWS if r["circuit"] == "action"), key=lambda r: r["first_rate_log"]
    )
    fig("hinoki_grinding_high_rate_ms", sig(action_rates[0]["beep_grinding_ms"], 2))
    fig("hinoki_grinding_low_rate_ms", sig(action_rates[-1]["beep_grinding_ms"], 2))
    fig("hinoki_grinding_high_rate", f"1/{2 ** round(action_rates[0]['first_rate_log'])}")
    fig("hinoki_grinding_low_rate", f"1/{2 ** round(action_rates[-1]['first_rate_log'])}")
    no_grinding = sweep_row(
        "action", 5, rows=HINOKI_PROFILE_ROWS, fold_arity_log=4, grinding_bits=0
    )
    with_grinding = sweep_row("action", 5)
    grinding_ms = with_grinding["beep_grinding_ms"] - no_grinding["beep_grinding_ms"]
    grinding_bytes = no_grinding["proof_bytes"] - with_grinding["proof_bytes"]
    fig("hinoki_query_grinding_ms", sig(grinding_ms, 2))
    fig("hinoki_query_grinding_saved", kb(grinding_bytes))
    fig(
        "hinoki_query_grinding_pct",
        sig(100 * grinding_ms / with_grinding["prove_ms"], 2),
    )
    # The first rate's trade for the earlier recovery circuit, and a proof's size by length.
    recovery_rates = sorted(
        (r for r in HINOKI_RATE_ROWS if r["circuit"] == "recovery"),
        key=lambda r: r["first_rate_log"],
    )
    for r in recovery_rates:
        e = round(r["first_rate_log"])
        fig(f"hinoki_recovery_r{e}_ms", round(r["prove_ms"]))
        fig(f"hinoki_recovery_r{e}_kb", sig(r["proof_bytes"] / 1000, 3))
    doubling = [
        sum(
            sweep_row("recovery", e)[k] - sweep_row("action", e)[k]
            for k in ("opening_bytes", "reduction_bytes")
        )
        for e in (4, 5, 6)
    ]
    fig("hinoki_doubling_bytes_min", fmt(int(round(min(doubling), -2))))
    fig("hinoki_doubling_bytes_max", fmt(int(round(max(doubling), -2))))
    fig("hinoki_action_r5_kb", sig(sweep_row("action", 5)["proof_bytes"] / 1000, 3))
    # The grid's shape: the product trees in Hinoki, by the replay, and in the BitZ proof of
    # concept.
    shapes = {
        round(r["rows_log"]): r
        for r in HINOKI_PROFILE_ROWS
        if r["circuit"] == "recovery"
        and all(r[k] == v for k, v in dict(HINOKI_PROFILE, rows_log=r["rows_log"]).items())
        and r["first_rate_log"] == he["rate_logs"][0]
    }
    own, wide = he["rows_log"], min(BITZ_SHAPE_ROWS)
    flat = 15  # the earlier recovery circuit's time is level in any shape of up to these rows
    padded = replay["recovery"]["padded_log"]
    trees = {e: shapes[e]["product_reduction_ms"] for e in shapes}
    poc = {e: BITZ_SHAPE_ROWS[e]["prove_gp_ms"] for e in BITZ_SHAPE_ROWS}
    recovery_product = {e: r["prove_ms"] * r["proof_bytes"] for e, r in shapes.items()}
    fig("hinoki_shape_bits", tex_pow2(padded))
    fig("hinoki_shape_own_rows", tex_pow2(own))
    fig("hinoki_shape_wide_rows", tex_pow2(wide))
    fig("hinoki_shape_flat_rows", tex_pow2(flat))
    fig("hinoki_shape_digits", HINOKI_OPENING_DIGITS)
    fig("hinoki_shape_trees_ms", round(trees[own]))
    fig("hinoki_shape_digit_ms", round(trees[own] / HINOKI_OPENING_DIGITS))
    fig("hinoki_shape_digit_wide_ms", round(trees[wide] / HINOKI_OPENING_DIGITS))
    fig("bitz_shape_wide_ms", sig(poc[wide], 3))
    fig("bitz_shape_own_ms", sig(poc[own], 3))
    fig("hinoki_shape_over_bitz_x", sig(trees[own] / poc[wide], 2))
    fig("bitz_shape_tall_x", sig(poc[own] / poc[wide], 2))
    fig("hinoki_shape_fold_bytes", HINOKI_FOLD_BYTES)
    fig("bitz_shape_prime_bits", round(126 - wide))
    fig(
        "hinoki_shape_knee_recovery_rows", tex_pow2(min(recovery_product, key=recovery_product.get))
    )
    ms, kbs = lambda x: f"{round(x)} ms", lambda x: f"{sig(x / 1000, 3)} kbytes"
    shape_rows = []
    for e in sorted(set(shapes) | set(poc)):
        r = shapes.get(e)
        cells = [
            ms(r["prove_ms"]) if r else "",
            ms(r["product_reduction_ms"]) if r else "",
            kbs(r["proof_bytes"]) if r else "",
            f"{sig(poc[e], 3)} ms" if e in poc else "",
        ]
        shape_rows.append(f"<tr><td>{tex_pow2(e)}</td>" + "".join(map(right, cells)) + "</tr>")
    fig("hinoki_shape_table_rows", "\n" + "\n".join(shape_rows))
    # Tanuki's estimates.
    tanuki_js = TANUKI_ESTIMATES["ironwood_joinsplit", TANUKI_ROUTE]
    tanuki_limbs = TANUKI_ESTIMATES["ironwood_joinsplit", KishuMulRoute.LIMBS]
    tanuki_names = {KishuMulRoute.FINGERPRINT: "fingerprint", KishuMulRoute.LIMBS: "limbs"}
    tanuki_cell = lambda c: f'<td style="text-align: right">{c}</td>'
    tanuki_rows = []
    for (app, route), e in TANUKI_ESTIMATES.items():
        cells = [
            millions(e["witness_bits"], 3),
            *(
                f"{round(e['parts'][k])} ms"
                for k in (
                    "witness",
                    "trees",
                    "bit_sumcheck",
                    "opening",
                    "commitment",
                    "grinding",
                    "constraints",
                )
            ),
            f"{round(e['prove_ms'])} ms",
            kb(e["proof_bytes"]),
        ]
        tanuki_rows.append(
            f"<tr><td>{TANUKI_APP_TITLES[app]}</td><td>{tanuki_names[route] if APPLICATION_MULTS[app] else 'none in it'}</td>"
            + "".join(map(tanuki_cell, cells))
            + "</tr>"
        )
    fig("tanuki_rows", "\n" + "\n".join(tanuki_rows))
    fig("tanuki_digits", TANUKI_OPENING_DIGITS)
    fig("tanuki_bit_sumcheck_ns", sig(SUMCHECK_BIT_NS, 2))
    fig("tanuki_limbs_bits_x", sig(tanuki_limbs["witness_bits"] / tanuki_js["witness_bits"], 2))
    tanuki_parts = tanuki_js["parts"]
    fig("tanuki_trees_pct", round(100 * tanuki_parts["trees"] / tanuki_js["prove_ms"]))
    fig("tanuki_witness_ns", sig(WITNESS_BIT_NS, 2))
    fig("tanuki_witness_ms", round(tanuki_parts["witness"]))
    fig("kishu_witness_digit_mults", sig(WITNESS_DIGIT_WORD_MULTS, 2))
    tanuki_sumchecks = tanuki_parts["bit_sumcheck"] + tanuki_parts["constraints"]
    fig("tanuki_sumchecks_pct", round(100 * tanuki_sumchecks / tanuki_js["prove_ms"]))
    guard(
        "tanuki_sumchecks",
        "the bit sum-check and the constraints together are between a fifth and three tenths of Tanuki's estimate of the IronwoodJoinSplit",
        0.2 < tanuki_sumchecks / tanuki_js["prove_ms"] < 0.3,
    )
    fig("tanuki_ijs_ms", round(tanuki_js["prove_ms"]))
    fig("tanuki_constraints_ms", round(tanuki_parts["constraints"]))
    fig("tanuki_ijs_kb", kb(tanuki_js["proof_bytes"]))
    tanuki_kishu = lambda app: (
        min(
            tx_work(p, app, "blake3", 1, True)
            for p in points
            if p["family"] == Family.KISHU_FP64_CONVENTIONAL
            and not p.get("zk")
            and p.get("floor") == DEFAULT_FLOOR
        )
        / WORD_MULTS_PER_MS
    )
    tanuki_kishu_ms, tanuki_kishu_recovery_ms = map(
        tanuki_kishu, ("ironwood_joinsplit", "recovery")
    )
    tanuki_recovery = TANUKI_ESTIMATES["recovery", TANUKI_ROUTE]
    fig("tanuki_kishu_ijs_ms", round(tanuki_kishu_ms))
    fig("tanuki_kishu_recovery_ms", round(tanuki_kishu_recovery_ms))
    fig("tanuki_recovery_ms", round(tanuki_recovery["prove_ms"]))
    fig("tanuki_over_kishu_pct", round(100 * (tanuki_js["prove_ms"] / tanuki_kishu_ms - 1)))
    fig("tanuki_route_bits", fmt(int(round(tanuki_js["route_bits"], -2))))
    fig(
        "tanuki_route_bits_pct",
        round(100 * tanuki_js["route_bits"] / tanuki_js["witness_bits"]),
    )
    # Tanuki with zero knowledge.
    tanuki_zk = TANUKI_ZK_ESTIMATES["ironwood_joinsplit"]
    tanuki_zk_recovery = TANUKI_ZK_ESTIMATES["recovery"]
    fig("tanuki_zk_ijs_ms", round(tanuki_zk["prove_ms"]))
    fig("tanuki_zk_ijs_kb", kb(tanuki_zk["proof_bytes"]))
    fig("tanuki_zk_ijs_verify_ms", round(sum(tanuki_zk["verify_parts"].values())))
    fig("tanuki_zk_recovery_ms", round(tanuki_zk_recovery["prove_ms"]))
    fig("tanuki_zk_over_pct", round(100 * (tanuki_zk["prove_ms"] / tanuki_js["prove_ms"] - 1)))
    # The Tanuki experiment, measured.
    tx = TANUKI_EXPERIMENT
    tx_best, tx_binary, tx_hybrid = (
        tx[TANUKI_EXPERIMENT_BEST],
        tx["tanuki-binary"],
        tx[HINOKI_HYBRID],
    )
    for key, value in TANUKI_EXPERIMENT_REVISIONS.items():
        fig(f"tanuki_experiment_{key}_rev", value[:7])
    right = lambda c: f'<td style="text-align: right">{c}</td>'
    fig(
        "tanuki_experiment_rows",
        "\n"
        + "\n".join(
            f"<tr><td>{what}</td>"
            + right(f"{round(tx[name]['prove_ms'])} ms")
            + right(f"{round(tx[name]['verify_ms'])} ms")
            + right(f"{sig(tx[name]['proof_bytes'] / 1000, 3)} kbytes")
            + right(f"{round(tx[name]['prove_peak_bytes'] / 1e6)} Mbytes")
            + "</tr>"
            for name, what in (
                (HINOKI_HYBRID, "Hinoki's hybrid, from the same build"),
                *TANUKI_EXPERIMENT_VARIANTS.items(),
            )
        ),
    )
    fig(
        "tanuki_experiment_control_over_pct",
        round(100 * (tx_hybrid["prove_ms"] / hy["prove_ms"][0] - 1)),
    )
    fig(
        "tanuki_experiment_best_over_pct",
        round(100 * (tx_best["prove_ms"] / tx_hybrid["prove_ms"] - 1)),
    )
    fig(
        "tanuki_experiment_binary_over_pct",
        round(100 * (tx_binary["prove_ms"] / tx_hybrid["prove_ms"] - 1)),
    )
    guard(
        "tanuki_experiment_slower",
        "every variant of the experiment takes longer to prove than the hybrid from the same build",
        all(tx[name]["prove_ms"] > tx_hybrid["prove_ms"] for name in TANUKI_EXPERIMENT_VARIANTS),
    )
    guard(
        "tanuki_experiment_binary_fastest",
        "the experiment's fastest variant is the one that keeps the hashes in Hinoki's binary relation",
        min(TANUKI_EXPERIMENT_VARIANTS, key=lambda name: tx[name]["prove_ms"]) == "tanuki-binary",
    )
    guard(
        "tanuki_experiment_best",
        "of the experiment's three variants with the hashes in the small field, the one with the gates' advice substituted proves in the least time",
        min(
            (name for name in TANUKI_EXPERIMENT_VARIANTS if name != "tanuki-binary"),
            key=lambda name: tx[name]["prove_ms"],
        )
        == TANUKI_EXPERIMENT_BEST,
    )
    # By stage, from the traced proofs, beside the estimate with Hinoki's masking.
    tanuki_zk_parts = tanuki_zk["parts"]
    estimate_opening = sum(tanuki_zk_parts[k] for k in ("trees", "opening", "grinding"))
    stage_rows = (
        (
            "Building the witness",
            *(v["witness_ms"] for v in (tx_hybrid, tx_binary, tx_best)),
            tanuki_zk_parts["witness"],
        ),
        (
            "The commitment",
            *(v["commit_ms"] for v in (tx_hybrid, tx_binary, tx_best)),
            tanuki_zk_parts["commitment"],
        ),
        (
            "The reductions over Pallas, or the constraints",
            tx_hybrid["Pallas_reductions_ms"],
            tx_binary["constraints_ms"],
            tx_best["constraints_ms"],
            tanuki_zk_parts["constraints"],
        ),
        (
            "The bit sum-check",
            *(v["bit_sumcheck_ms"] for v in (tx_hybrid, tx_binary, tx_best)),
            tanuki_zk_parts["bit_sumcheck"],
        ),
        (
            "The opening",
            *(v["opening_ms"] for v in (tx_hybrid, tx_binary, tx_best)),
            estimate_opening,
        ),
    )
    ms_cell = lambda x: right("not charged" if x is None else f"{round(x)} ms")
    fig(
        "tanuki_experiment_stage_rows",
        "\n"
        + "\n".join(
            f"<tr><td>{name}</td>" + "".join(map(ms_cell, cells)) + "</tr>"
            for name, *cells in stage_rows
        )
        + "\n<tr><td>A proof</td>"
        + "".join(
            ms_cell(x)
            for x in (
                *(v["traced_prove_ms"] for v in (tx_hybrid, tx_binary, tx_best)),
                tanuki_zk["prove_ms"],
            )
        )
        + "</tr>",
    )
    guard(
        "tanuki_experiment_stages_sum",
        "the stages of the experiment's best variant sum to its traced proof within a hundredth",
        abs(sum(row[3] for row in stage_rows) / tx_best["traced_prove_ms"] - 1) < 0.01,
    )
    guard(
        "tanuki_experiment_opening_side",
        "the commitment and the opening of the experiment's best variant are each within a tenth of the estimate's with Hinoki's masking",
        abs(tx_best["commit_ms"] / tanuki_zk_parts["commitment"] - 1) < 0.1
        and abs(tx_best["opening_ms"] / estimate_opening - 1) < 0.1,
    )
    guard(
        "tanuki_experiment_opening_faster",
        "the opening of the experiment's best variant takes under four fifths of the hybrid's",
        tx_best["opening_ms"] < 0.8 * tx_hybrid["opening_ms"],
    )
    fig("tanuki_experiment_bits_ms", round(tx_best["bit_sumcheck_ms"]))
    fig("tanuki_experiment_bits_binary_ms", round(tx_binary["bit_sumcheck_ms"]))
    guard(
        "tanuki_experiment_bits",
        "the experiment's bit sum-check takes over three times as long where the hashes are words over the small field as where they are kept in the binary relation",
        tx_best["bit_sumcheck_ms"] > 3 * tx_binary["bit_sumcheck_ms"],
    )
    fig("tanuki_experiment_constraints_ms", round(tx_best["constraints_ms"]))
    fig("tanuki_experiment_native_ms", round(tx_best["constraints_native_ms"]))
    fig("tanuki_experiment_native_products", fmt(round(tx_best["tanuki_native_products"])))
    experiment_product_ns = (
        1e6 * tx_best["constraints_native_ms"] / tx_best["tanuki_native_products"]
    )
    fig("tanuki_experiment_product_ns", sig(experiment_product_ns, 3))
    fig("tanuki_experiment_quotient_ms", round(tx_best["constraints_integer_quotient_ms"]))
    fig("tanuki_experiment_projections_ms", round(tx_best["constraints_projections_ms"]))
    fig("tanuki_experiment_quotient_bits", fmt(round(tx_best["tanuki_quotient_bits"])))
    guard(
        "tanuki_experiment_native",
        "the hashes' products are over two thirds of the constraints' stage of the experiment's best variant",
        tx_best["constraints_native_ms"] > 2 / 3 * tx_best["constraints_ms"],
    )
    experiment_sumchecks = tx_best["bit_sumcheck_ms"] + tx_best["constraints_ms"]
    estimate_sumchecks = tanuki_zk_parts["bit_sumcheck"] + tanuki_zk_parts["constraints"]
    fig("tanuki_experiment_sumchecks_ms", round(experiment_sumchecks))
    fig("tanuki_estimate_sumchecks_ms", round(estimate_sumchecks))
    guard(
        "tanuki_experiment_sumchecks",
        "the two sum-checks of the experiment's best variant together take between six and eight times what the estimate charges for its own",
        6 < experiment_sumchecks / estimate_sumchecks < 8,
    )
    fig("experiment_product_over_term_x", round(experiment_product_ns / SUMCHECK_BIT_NS))
    guard(
        "experiment_product_over_term",
        "a product of two hash bits in the Tanuki experiment is measured at between twelve and twenty times what a constraint's product term is charged",
        12 < experiment_product_ns / SUMCHECK_BIT_NS < 20,
    )
    fig("hinoki_masking_commitment_pct", round(100 * (HINOKI_MASKING["commitment"] - 1)))
    fig("hinoki_masking_sumcheck_pct", round(100 * (HINOKI_MASKING["sumcheck"] - 1)))
    fig("hinoki_masking_beep_pct", round(100 * (HINOKI_MASKING["beep"] - 1)))
    fig("hinoki_masking_rest_pct", sig(100 * abs(HINOKI_MASKING["rest"] - 1), 2))
    tanuki_zk_kishu = lambda app: (
        min(
            tx_work(p, app, "blake3", 1, True)
            for p in points
            if p["family"] == Family.KISHU_FP64_CONVENTIONAL
            and p.get("zk")
            and p.get("floor") == DEFAULT_FLOOR
        )
        / WORD_MULTS_PER_MS
    )
    tanuki_zk_kishu_ms = tanuki_zk_kishu("ironwood_joinsplit")
    fig("tanuki_zk_kishu_ijs_ms", round(tanuki_zk_kishu_ms))
    fig("tanuki_zk_hinoki_ms", round(hy["prove_ms"][0]))
    guard(
        "tanuki_zk_masking",
        "by Hinoki's two profiles, masking adds over a quarter to the commitment, between a tenth and a quarter to the bit sum-check, and over a half to BEEP's work less its grinding, and changes the rest of a proof by under a twentieth",
        HINOKI_MASKING["commitment"] > 1.25
        and 1.1 < HINOKI_MASKING["sumcheck"] < 1.25
        and HINOKI_MASKING["beep"] > 1.5
        and abs(HINOKI_MASKING["rest"] - 1) < 0.05,
    )
    guard(
        "tanuki_zk",
        "with Hinoki's masking Tanuki's estimated proof of the IronwoodJoinSplit takes between a twentieth and a tenth longer than with none",
        1.05 < tanuki_zk["prove_ms"] / tanuki_js["prove_ms"] < 1.1,
    )
    guard(
        "tanuki_zk_against_hinoki",
        "with Hinoki's masking Tanuki's estimated proof of the IronwoodJoinSplit takes between four fifths and nine tenths of the measured proof of Hinoki's hybrid",
        0.8 < tanuki_zk["prove_ms"] / hy["prove_ms"][0] < 0.9,
    )
    guard(
        "tanuki_zk_against_kishu",
        "with Hinoki's masking Tanuki's estimated proof of the IronwoodJoinSplit takes between seven tenths and four fifths of the model's one proof by Kishu with zero knowledge at the default floor",
        0.7 < tanuki_zk["prove_ms"] / tanuki_zk_kishu_ms < 0.8,
    )
    guard(
        "tanuki_zk_points",
        "Tanuki has a configuration with zero knowledge for each without, carrying the same applications",
        sorted(
            tuple(sorted(p["measured"])) for p in points if p["family"] == Family.TANUKI and p["zk"]
        )
        == sorted(
            tuple(sorted(p["measured"]))
            for p in points
            if p["family"] == Family.TANUKI and not p["zk"]
        ),
    )
    # The verifier's share for the column sums of one proof.
    tanuki_sums_ms = tanuki_js["verify_parts"]["sums"]
    kishu_sums_ms = (
        2
        * (fingerprint_row_weights(22, COLUMN_TERMS_LOG_KISHU) + kishu_fingerprint_proof_sums(22))
        / WORD_MULTS_PER_MS
    )
    fig("tanuki_verify_sums_ms", sig(tanuki_sums_ms, 2))
    fig("kishu_verify_sums_ms", sig(kishu_sums_ms, 2))
    guard(
        "column_sum_verifier_share",
        "for one proof of the IronwoodJoinSplit the verifier's work on the fingerprint route's sums is under a tenth of Tanuki's estimated verifier, and for Kishu at a step of 2^22 digits it is under a quarter of a millisecond",
        tanuki_sums_ms < sum(tanuki_js["verify_parts"].values()) / 10 and kishu_sums_ms < 0.25,
    )
    # The verifier: Hinoki's stages, and Tanuki's estimate from them.
    vtotal = sum(vstages.values())
    fig("hinoki_verify_stages_ms", sig(vtotal, 3))
    fig("hinoki_verify_binary_ms", sig(vstages["binary"], 3))
    fig("hinoki_verify_binary_pct", round(100 * vstages["binary"] / vtotal))
    fig("hinoki_verify_binary_gate_ns", round(1e6 * vstages["binary"] / hk["binary_gates"]))
    fig("hinoki_verify_opening_ms", sig(vstages["opening"] + vstages["opening_weights"], 3))
    fig("hinoki_verify_bits_ms", sig(vstages["bits"], 3))
    fig("hinoki_verify_products_ms", sig(vstages["pallas"] + vstages["batch"], 3))
    fig(
        "hinoki_verify_fixed_ms",
        round(vstages["opening"] + vstages["opening_weights"] + vstages["bits"]),
    )
    tanuki_v = tanuki_js["verify_parts"]
    tanuki_v_ms = sum(tanuki_v.values())
    fig("tanuki_verify_ms", round(tanuki_v_ms))
    fig("tanuki_verify_opening_ms", sig(tanuki_v["opening"], 3))
    fig("tanuki_verify_constraints_ms", sig(tanuki_v["constraints"], 2))
    fig(
        "tanuki_verify_recovery_ms",
        round(sum(TANUKI_ESTIMATES["recovery", TANUKI_ROUTE]["verify_parts"].values())),
    )
    guard(
        "tanuki_verify",
        "Tanuki's estimated verifier for the IronwoodJoinSplit takes under a third of Hinoki's measured one, and the evaluation of the constraints is over half of it",
        tanuki_v_ms < hk_verify / 3 and tanuki_v["constraints"] > tanuki_v_ms / 2,
    )
    guard(
        "decider_one_proof",
        "every one-proof configuration of Hinoki and Tanuki has a decider for each circuit that it carries; and what a Kishu decider adds for the IronwoodJoinSplit by the fingerprint route with no proof-carrying data is the constraints' part of Tanuki's verifier",
        all(
            set(p["verify_by_app"]) == set(p["measured"])
            for p in points
            if p["family"] in (Family.HINOKI_PASTA, Family.TANUKI)
        )
        and abs(
            PIOP_WORK["ironwood_joinsplit"].verifier[KISHU_ARITH[TANUKI_ROUTE]][HashPolicy.BLAKE3]
            / WORD_MULTS_PER_MS
            - tanuki_v["constraints"]
        )
        < 0.01,
    )
    tanuki_hash = {
        app: (
            TANUKI_ESTIMATES[app, TANUKI_ROUTE]["prove_ms"],
            HINOKI_ESTIMATES[app, "hashes"]["prove_ms"],
        )
        for app, design in HINOKI_ESTIMATES
        if design == "hashes" and (app, TANUKI_ROUTE) in TANUKI_ESTIMATES
    }
    fig("tanuki_bonsai_ms", round(tanuki_hash["bonsai"][0]))
    fig("tanuki_leansphincs_blake3_ms", round(tanuki_hash["leansphincs_blake3"][0]))
    fig("tanuki_hinoki_bonsai_s", sig(tanuki_hash["bonsai"][1] / 1000, 3))
    fig("tanuki_hinoki_leansphincs_blake3_s", sig(tanuki_hash["leansphincs_blake3"][1] / 1000, 3))
    fig("tanuki_hash_apps", len(tanuki_hash))
    tanuki_hash_ratios = [t / h for t, h in tanuki_hash.values()]
    fig("tanuki_hash_min_pct", round(100 * min(tanuki_hash_ratios)))
    fig("tanuki_hash_max_pct", round(100 * max(tanuki_hash_ratios)))
    guard(
        "tanuki_hash_apps",
        "for every application of hashes alone that both price, a Bonsai verifier and a leanSPHINCS verifier with BLAKE3 among them, Tanuki's estimated proof takes under two thirds of Hinoki's estimated one",
        max(tanuki_hash_ratios) < 2 / 3
        and all(app in tanuki_hash for app in ("bonsai", "leansphincs_blake3")),
    )
    sha3_apps = [app for app, design in HINOKI_ESTIMATES if design == "hashes" and "keccak" in app]
    sha3_bits = {
        app: (
            tanuki_application(app, TANUKI_ROUTE)["witness_bits"],
            HINOKI_ESTIMATES[app, "hashes"]["witness_bits"],
        )
        for app in sha3_apps
    }
    fig(
        "tanuki_sha3_bits_x",
        sig(statistics.mean(t / h for t, h in sha3_bits.values()), 2),
    )
    guard(
        "tanuki_hash_sha3",
        "the applications hashed with SHA-3 that Hinoki prices have no estimate for Tanuki: its witness for each is over twice Hinoki's and pads beyond the priced lengths",
        bool(sha3_apps)
        and all((app, TANUKI_ROUTE) not in TANUKI_ESTIMATES for app in sha3_apps)
        and all(t > 2 * h for t, h in sha3_bits.values()),
    )
    # Tanuki against the measured Hinoki proof of the IronwoodJoinSplit, part by part.
    hk_untraced = HINOKI_PROVE_S * 1000 / hk["traced_prove_ms"]
    hst = {k: v * hk_untraced for k, v in hk["stage_ms"].items()}
    hk_by_part = hinoki_parts(hk)
    # The rows are against the hybrid, which is masked, so Tanuki's side is its estimate with
    # Hinoki's masking. The hybrid's stages are its traced proofs', scaled to its untraced one.
    hy_row = HINOKI_HYBRID_VARIANTS[HINOKI_HYBRID]
    hy_untraced = hy_row["prove_ms"] / hy_row["traced_prove_ms"]
    hy_binary = hy_row["opening_binary_claim_ms"] + hy_row["opening_ring_switch_ms"]
    tz = tanuki_zk["parts"]
    against = [
        (name, h * hy_untraced, tanuki)
        for name, h, tanuki in (
            ("Building the witness", hy_row["witness_ms"], tz["witness"]),
            ("The commitment", hy_row["commit_ms"], tz["commitment"]),
            (
                "The reductions over Pallas, or the constraints",
                hy_row["Pallas_reductions_ms"],
                tz["constraints"],
            ),
            ("The bit sum-check", hy_row["bit_sumcheck_ms"], tz["bit_sumcheck"]),
            ("The product trees", hy_row["opening_product_reduction_ms"], tz["trees"]),
            ("The binary relation's claim, and the ring switch", hy_binary, 0),
            (
                "The rest of the opening, with its grinding",
                hy_row["opening_ms"] - hy_row["opening_product_reduction_ms"] - hy_binary,
                tz["opening"] + tz["grinding"],
            ),
        )
    ]
    (
        against_witness,
        against_commitment,
        against_constraints,
        against_bits,
        against_trees,
        against_binary,
        against_rest,
    ) = (name for name, _, _ in against)
    against_cell = lambda x: f'<td style="text-align: right">{round(x)} ms</td>'
    fig(
        "tanuki_against_hinoki_rows",
        "\n"
        + "\n".join(
            f"<tr><td>{name}</td>{against_cell(h)}{against_cell(t)}{against_cell(h - t)}</tr>"
            for name, h, t in against
        )
        + "\n<tr><td>A proof</td>"
        + against_cell(sum(h for _, h, _ in against))
        + against_cell(sum(t for _, _, t in against))
        + against_cell(sum(h - t for _, h, t in against))
        + "</tr>",
    )
    lift_bits_share = hk["binary_bits"] / hk["witness_bits"]
    lift_min = lift_bits_share * hst["product_trees"]
    lift_max = lift_bits_share * hk_by_part["bits"] * hk_untraced
    tanuki_saving = hy["prove_ms"][0] - tanuki_zk["prove_ms"]
    savings = {name: h - t for name, h, t in against}
    by_saving = sorted(savings, key=savings.get, reverse=True)
    fig("hinoki_binary_lift_min_ms", round(lift_min))
    fig("hinoki_binary_lift_max_ms", round(lift_max))
    fig("tanuki_saving_ms", round(tanuki_saving))
    fig("tanuki_saving_pct", round(100 * tanuki_saving / hy["prove_ms"][0]))
    fig("tanuki_bits_over_hinoki_x", sig(tanuki_js["witness_bits"] / hy_row["witness_bits"], 2))
    guard(
        "tanuki_against_hinoki_sums",
        "part by part, Tanuki's estimate with Hinoki's masking and the hybrid's measured proof of the IronwoodJoinSplit each sum to the whole within a hundredth",
        abs(sum(h for _, h, _ in against) / hy["prove_ms"][0] - 1) < 0.01
        and abs(sum(t for _, _, t in against) / tanuki_zk["prove_ms"] - 1) < 0.01,
    )
    guard(
        "tanuki_against_hinoki",
        "having no binary relation to open is the largest of Tanuki's savings against the hybrid's measured proof of the IronwoodJoinSplit",
        by_saving[0] == against_binary,
    )
    guard(
        "tanuki_against_hinoki_witness",
        "against the hybrid's measured proof of the IronwoodJoinSplit, building the witness is the second largest of Tanuki's savings",
        by_saving[1] == against_witness,
    )
    guard(
        "tanuki_against_hinoki_bits",
        "Tanuki's bit sum-check for the IronwoodJoinSplit is estimated within a twentieth of the hybrid's measured one",
        abs(savings[against_bits]) < dict((n, h) for n, h, _ in against)[against_bits] / 20,
    )
    guard(
        "tanuki_against_hinoki_trees",
        "Tanuki's product trees for the IronwoodJoinSplit are estimated to take longer than the hybrid's measured ones, by between a quarter and a half",
        1.25 < tz["trees"] / dict((n, h) for n, h, _ in against)[against_trees] < 1.5,
    )
    guard(
        "tanuki_against_hinoki_constraints",
        "Tanuki's constraints for the IronwoodJoinSplit are estimated within a tenth of the hybrid's measured reductions over Pallas",
        abs(savings[against_constraints])
        < dict((n, h) for n, h, _ in against)[against_constraints] / 10,
    )
    guard(
        "tanuki_more_bits",
        "Tanuki's witness for the IronwoodJoinSplit has more bits than the hybrid's, by under a tenth, and pads to the same length",
        1 < tanuki_js["witness_bits"] / hy_row["witness_bits"] < 1.1
        and 2 ** tanuki_js["padded_log"] == hy_row["padded_bits"],
    )
    guard(
        "tanuki_route",
        "for the IronwoodJoinSplit the limb route takes over one and a half times the witness bits of the fingerprint route, and its estimated proof takes longer in every part but the grinding; Tanuki's configurations take the fingerprint route",
        tanuki_limbs["witness_bits"] > 1.5 * tanuki_js["witness_bits"]
        and all(tanuki_limbs["parts"][k] > tanuki_parts[k] for k in tanuki_parts if k != "grinding")
        and TANUKI_ROUTE == KishuMulRoute.FINGERPRINT,
    )
    guard(
        "tanuki_parts",
        "in Tanuki's estimate of the IronwoodJoinSplit by the fingerprint route the product trees are the largest part, at between three tenths and two fifths",
        tanuki_parts["trees"] == max(tanuki_parts.values())
        and 0.3 < tanuki_parts["trees"] / tanuki_js["prove_ms"] < 0.4,
    )
    fig(
        "tanuki_under_hinoki_pct",
        round(100 * (1 - tanuki_js["prove_ms"] / (1000 * HINOKI_PROVE_S))),
    )
    guard(
        "tanuki_against_others",
        "Tanuki's estimated proof of the IronwoodJoinSplit takes between a half and two thirds of Hinoki's measured time with no masking",
        0.5 < tanuki_js["prove_ms"] / (1000 * HINOKI_PROVE_S) < 2 / 3,
    )
    guard(
        "tanuki_against_kishu",
        "Tanuki's estimated proof of the IronwoodJoinSplit takes longer than the model's one proof by Kishu with conventional hashes, no zero knowledge, and no proof-carrying data at the default floor, by between a tenth and a third",
        1.1 < tanuki_js["prove_ms"] / tanuki_kishu_ms < 4 / 3,
    )
    guard(
        "tanuki_against_kishu_recovery",
        "Tanuki's estimated proof of a recovery transaction of one input takes less time than the model's one proof by Kishu with conventional hashes, no zero knowledge, and no proof-carrying data at the default floor",
        tanuki_recovery["prove_ms"] < tanuki_kishu_recovery_ms,
    )
    guard(
        "ironwood_joinsplit_families",
        "at the 147-bit floor with zero knowledge the IronwoodJoinSplit takes least time in BitZ in one proof with no proof-carrying data, then Kishu in one such proof, whose proof is the smallest of the three, then Flock, which has no configuration that proves it in one step, at over a hundred times either's time",
        bitz_js[1] < one_w < flock_js[1] / 100
        and bitz_js[2]
        and not flock_js[2]
        and one_p["bytes"] < min(bitz_js[0]["nopcd_bytes"], flock_js[0]["bytes"]),
    )
    guard(
        "bonsai_one_step",
        "at the 147-bit floor with zero knowledge BitZ proves a Bonsai verifier in one proof with no proof-carrying data, Flock has no configuration that proves it in one step, and BitZ's proof takes less time than Kishu's one proof or Flock's best configuration",
        others["bitz"]["bonsai"][2]
        and not others["flock"]["bonsai"][2]
        and not any(
            tx_steps(q, "bonsai", HashPolicy.BLAKE2S) == 1
            for q in shown(Family.FLOCK_ARC, zk=True)
            if q["step_prover"] is not None
        )
        and others["bitz"]["bonsai"][1] < min(bonsai_w["bonsai", ""], others["flock"]["bonsai"][1]),
    )
    for app in BONSAI_VARIANTS:
        b_p, b_w = kishu_best(app, HashPolicy.BLAKE2S, zk=True)
        fig(f"tx_{app}_kishu_zk_s", secs(b_w))
        fig(f"tx_{app}_kishu_zk_steps", tx_steps(b_p, app, HashPolicy.BLAKE2S))
        fig(f"tx_{app}_kishu_zk_kb", kb(b_p["bytes"]))
    # The variants against the preferred candidate.
    for tag in ("level3_", ""):
        for app in ("bonsai_sha2", "bonsai_blake2b"):
            fig(
                f"tx_{app}_{tag}more_pct",
                round(100 * (bonsai_w[app, tag] / bonsai_w["bonsai", tag] - 1)),
            )
        fig(
            f"tx_bonsai_blake3_{tag}saving_pct",
            round(100 * (1 - bonsai_w["bonsai_blake3", tag] / bonsai_w["bonsai", tag])),
        )
    fig("bonsai_blake2b_narrow_compressions", sum(BONSAI_BLAKE2B_NARROW.values()))
    fig("bonsai_over_ironwood_joinsplit_x", sig(bonsai_w["bonsai", "level3_"] / one170_w))
    guard(
        "bonsai_variants_kishu",
        "in Kishu with zero knowledge, in one step at either floor, a Bonsai verifier with BLAKE3 as its narrow hash costs less than the preferred candidate, one with SHA-256 and SHA-512 costs more, and one with BLAKE2b as its narrow hash costs more again",
        all(
            bonsai_w["bonsai_blake3", tag]
            < bonsai_w["bonsai", tag]
            < bonsai_w["bonsai_sha2", tag]
            < bonsai_w["bonsai_blake2b", tag]
            for tag in ("level3_", "")
        ),
    )
    guard(
        "bonsai_variants_others",
        "at the 147-bit floor with zero knowledge, in BitZ and in Flock, a Bonsai verifier with BLAKE3 as its narrow hash costs the same as the preferred candidate, and one with SHA-256 and SHA-512 or with BLAKE2b as its narrow hash costs more; in BitZ those two do not fit one step and are two steps with proof-carrying data",
        all(
            others[n]["bonsai_blake3"][1] == others[n]["bonsai"][1]
            and others[n]["bonsai_sha2"][1] > others[n]["bonsai"][1]
            and others[n]["bonsai_blake2b"][1] > others[n]["bonsai"][1]
            for n in others
        )
        and all(others["bitz"][v][2] for v in ("bonsai", "bonsai_blake3"))
        and all(
            not others["bitz"][v][2] and tx_steps(others["bitz"][v][0], v, HashPolicy.BLAKE2S) == 2
            for v in ("bonsai_sha2", "bonsai_blake2b")
        ),
    )
    guard(
        "bonsai_over_ironwood_joinsplit",
        "in one step at the 170-bit floor a Bonsai verifier costs Kishu more than the IronwoodJoinSplit, and under three times it",
        one170_w < bonsai_w["bonsai", "level3_"] < 3 * one170_w,
    )
    guard(
        "ironwood_joinsplit_level3_dearer",
        "in one step the IronwoodJoinSplit costs more in Kishu at the 170-bit floor with BLAKE2b-384 than at the 147-bit floor with BLAKE3, and its proof is larger",
        one170_w > one_w and one170_p["bytes"] > one_p["bytes"],
    )
    js_outputs = IRONWOOD_JOINSPLIT_OUTPUTS * ironwood_output_part(js_route)[0]
    fig(
        "ironwood_joinsplit_outputs_pct",
        round(100 * js_outputs / APP[js][one_p["arith"]][HashPolicy.BLAKE2S]),
    )
    fig(
        "app_ironwood_joinsplit_level3_kishu",
        millions(APP[js][one170_p["arith"]][LEVEL3_BLAKE2B], 3),
    )
    guard(
        "ironwood_joinsplit_outputs_small",
        "in Kishu the IronwoodJoinSplit's two outputs are under a third of its digits",
        js_outputs < APP[js][one_p["arith"]][HashPolicy.BLAKE2S] / 3,
    )
    guard(
        "ironwood_joinsplit_one_step",
        "at the 147-bit floor, with proof-carrying data Kishu's best configuration for the IronwoodJoinSplit takes two steps, by the limb route, and one proof with no proof-carrying data, which is by the fingerprint route and makes the opening proof too, takes less time than those steps, by between a fifth and a quarter",
        0.75 * js_w < one_w < 0.8 * js_w
        and tx_steps(js_p, js, HashPolicy.BLAKE2S) == 2
        and kishu_route(js_p["arith"]) == KishuMulRoute.LIMBS
        and js_route == KishuMulRoute.FINGERPRINT,
    )
    # The IronwoodJoinSplit by part, in Kishu's digits by its best configuration's route.
    js_a = one_p["arith"]
    assert one170_p["arith"] == js_a
    for name, notes in IRONWOOD_JOINSPLIT_PART_NOTES.items():
        fig(f"ijs_ops_{name}", ops_text(IRONWOOD_JOINSPLIT_PARTS[name][1], notes))
    js_part = lambda name, hp: ironwood_joinsplit_part(name, js_a, hp)
    js_fixed, js_keys, js_balance, js_checks = (
        js_part(name, HashPolicy.BLAKE2S) for name in ("second_ivk", "keys", "balance", "checks")
    )
    js_rest = set()
    for tag, hp in (("", HashPolicy.BLAKE2S), ("level3_", LEVEL3_BLAKE2B)):
        js_path = js_part("input_path", hp)
        js_input = js_part("input", hp) + js_path
        # The circuit is the sum of its parts, each as many times as it has it.
        js_total = sum(
            times * js_part(name, hp) for name, (times, _) in IRONWOOD_JOINSPLIT_PARTS.items()
        )
        assert (
            abs(
                js_total
                - (
                    js_keys
                    + js_fixed
                    + IRONWOOD_JOINSPLIT_INPUTS * js_input
                    + js_outputs
                    + js_balance
                    + js_checks
                )
            )
            < 1e-6
        )
        assert round(js_total) == APP[js][js_a][hp]
        fig(f"ijs_{tag}total_digits", fmt(APP[js][js_a][hp]))
        fig(f"ijs_{tag}path_digits", fmt(round(js_path)))
        fig(f"ijs_{tag}input_digits", fmt(round(js_input)))
        js_rest.add(round(js_input - js_path))
    assert len(js_rest) == 1  # an input differs between the floors by its path alone
    fig("ijs_input_rest_digits", fmt(js_rest.pop()))
    fig("ijs_keys_digits", fmt(round(js_keys)))
    fig("ijs_second_ivk_digits", fmt(round(js_fixed)))
    fig("ijs_balance_digits", fmt(round(js_balance)))
    fig("ijs_check_mults", IRONWOOD_JOINSPLIT_CHECK_MULTS)
    fig("ironwood_joinsplit_tree_height", IRONWOOD_JOINSPLIT_TREE_HEIGHT)
    # How long the tree's levels would last at a load far beyond any expected: blocks of
    # TREE_BOUND_BLOCK_BYTES every TREE_BOUND_BLOCK_S seconds that hold nothing but one-step
    # proofs of this statement, each adding its two outputs' commitments.
    tree_rate = (
        IRONWOOD_JOINSPLIT_OUTPUTS * TREE_BOUND_BLOCK_BYTES / one_p["bytes"] / TREE_BOUND_BLOCK_S
    )
    fig("ijs_tree_bound_block_mb", round(TREE_BOUND_BLOCK_BYTES / 1e6))
    fig("ijs_tree_bound_block_s", TREE_BOUND_BLOCK_S)
    fig("ijs_tree_bound_days", round(2**IRONWOOD_JOINSPLIT_TREE_HEIGHT / tree_rate / 86400))
    fig(
        "ijs_tree_level_pct",
        sig(
            100
            * IRONWOOD_JOINSPLIT_INPUTS
            * ironwood_joinsplit_path(js_a, HashPolicy.BLAKE2S)
            / (IRONWOOD_JOINSPLIT_TREE_HEIGHT + 1)
            / APP[js][js_a][HashPolicy.BLAKE2S],
            2,
        ),
    )
    fig("ijs_checks_digits", fmt(round(js_checks)))
    # The SproutRecovery circuit by part, in the same digits.
    for name, notes in SPROUT_RECOVERY_PART_NOTES.items():
        fig(f"sprout_recovery_ops_{name}", ops_text(SPROUT_RECOVERY_PARTS[name][1], notes))
    sprout_part = lambda name, hp: sprout_recovery_part(name, js_a, hp)
    sprout_recovery_fixed = {
        name: sprout_part(name, HashPolicy.BLAKE2S) for name in ("input", "balance", "checks")
    }
    for name, digits in sprout_recovery_fixed.items():
        assert digits == sprout_part(name, LEVEL3_BLAKE2B)  # only a path differs between the floors
        fig(f"sprout_recovery_{name}_digits", fmt(round(digits)))
    for tag, hp in (("", HashPolicy.BLAKE2S), ("level3_", LEVEL3_BLAKE2B)):
        sprout_recovery_total = sprout_recovery_cost(js_a, hp)
        assert (
            abs(
                sprout_recovery_total
                - sum(
                    times * sprout_part(name, hp)
                    for name, (times, _) in SPROUT_RECOVERY_PARTS.items()
                )
            )
            < 1e-6
        )
        fig(f"sprout_recovery_{tag}path_digits", fmt(round(sprout_part("input_path", hp))))
        fig(f"sprout_recovery_{tag}total_digits", fmt(round(sprout_recovery_total)))
        fig(
            f"sprout_recovery_{tag}over_ijs_pct",
            round(100 * sprout_recovery_total / APP[js][js_a][hp]),
        )
    fig("sprout_recovery_check_mults", SPROUT_RECOVERY_PARTS["checks"][1][Op.FIELD_MULT])
    fig("sprout_recovery_tree_height", RECOVERY_TREE_HEIGHT)
    # The SaplingRecovery circuit by part, in the same digits.
    for name, notes in SAPLING_RECOVERY_PART_NOTES.items():
        fig(f"sapling_recovery_ops_{name}", ops_text(SAPLING_RECOVERY_PARTS[name][1], notes))
    sapling_part = lambda name, hp: sapling_recovery_part(name, js_a, hp)
    for name in ("keys", "balance", "limit"):
        digits = sapling_part(name, HashPolicy.BLAKE2S)
        assert digits == sapling_part(name, LEVEL3_BLAKE2B)  # no hash of the tree's in them
        fig(f"sapling_recovery_{name}_digits", fmt(round(digits)))
    for tag, hp in (("", HashPolicy.BLAKE2S), ("level3_", LEVEL3_BLAKE2B)):
        sapling_recovery_total = sapling_recovery_cost(js_a, hp)
        assert (
            abs(
                sapling_recovery_total
                - sum(
                    times * sapling_part(name, hp)
                    for name, (times, _) in SAPLING_RECOVERY_PARTS.items()
                )
            )
            < 1e-6
        )
        fig(f"sapling_recovery_{tag}input_digits", fmt(round(sapling_part("input", hp))))
        fig(
            f"sapling_recovery_{tag}path_digits",
            fmt(round(sapling_part("input_path", hp))),
        )
        fig(f"sapling_recovery_{tag}total_digits", fmt(round(sapling_recovery_total)))
        fig(
            f"sapling_recovery_{tag}over_ijs_pct",
            round(100 * sapling_recovery_total / APP[js][js_a][hp]),
        )
    sapling_recovery_input = SAPLING_RECOVERY_PARTS["input"][1]
    sapling_recovery_mults = lambda part, reduced: ops_jubjub_mults(
        part, sum(curve_counts("fixed_base_full", kishu_route(js_a))[1].values()), False, reduced
    )
    fig("sapling_recovery_input_mults", fmt(sapling_recovery_mults(sapling_recovery_input, False)))
    fig(
        "sapling_recovery_input_mults_reduced",
        fmt(sapling_recovery_mults(sapling_recovery_input, True)),
    )
    fig(
        "sapling_recovery_variable_base_pct",
        round(
            100
            * sapling_recovery_mults(
                {Op.VARIABLE_BASE_JUBJUB: sapling_recovery_input[Op.VARIABLE_BASE_JUBJUB]}, False
            )
            / sapling_recovery_mults(sapling_recovery_input, False)
        ),
    )
    # The OrchardRecovery circuit by part, in the same digits.
    for name, notes in ORCHARD_RECOVERY_PART_NOTES.items():
        fig(f"orchard_recovery_ops_{name}", ops_text(ORCHARD_RECOVERY_PARTS[name][1], notes))
    orchard_part = lambda name, hp: orchard_recovery_part(name, js_a, hp)
    for name in ("keys", "second_ivk", "balance", "checks"):
        digits = orchard_part(name, HashPolicy.BLAKE2S)
        assert digits == orchard_part(name, LEVEL3_BLAKE2B)  # no hash of the tree's in them
        fig(f"orchard_recovery_{name}_digits", fmt(round(digits)))
    for tag, hp in (("", HashPolicy.BLAKE2S), ("level3_", LEVEL3_BLAKE2B)):
        orchard_total = orchard_recovery_cost(js_a, hp)
        assert (
            abs(
                orchard_total
                - sum(
                    times * orchard_part(name, hp)
                    for name, (times, _) in ORCHARD_RECOVERY_PARTS.items()
                )
            )
            < 1e-6
        )
        fig(f"orchard_recovery_{tag}input_digits", fmt(round(orchard_part("input", hp))))
        fig(f"orchard_recovery_{tag}path_digits", fmt(round(orchard_part("input_path", hp))))
        fig(f"orchard_recovery_{tag}total_digits", fmt(round(orchard_total)))
        fig(f"orchard_recovery_{tag}over_ijs_pct", round(100 * orchard_total / APP[js][js_a][hp]))
    fig("orchard_recovery_check_mults", ORCHARD_RECOVERY_PARTS["checks"][1][Op.FIELD_MULT])
    fig("diversify_hash_map_mults", DIVERSIFY_HASH_MAP_MULTS)
    fig(
        "ciphertext_leaf_calls",
        NUMBER_WORDS[study_calls(HashPolicy.BLAKE2S, "ciphertext_leaf")],
    )
    fig(
        "ciphertext_rho_leaf_calls",
        NUMBER_WORDS[study_calls(HashPolicy.BLAKE2S, "ciphertext_rho_leaf")],
    )
    fig("sapling_recovery_chacha20_digits", fmt(CHACHA20_BITS))
    fig("sapling_recovery_blake2s_digits", fmt(BLAKE2S_BITS))
    guard(
        "sapling_recovery_smaller",
        "in Kishu's digits the SaplingRecovery circuit is smaller than the IronwoodJoinSplit",
        sapling_recovery_cost(js_a, HashPolicy.BLAKE2S) < APP[js][js_a][HashPolicy.BLAKE2S],
    )
    guard(
        "sapling_input_variable_base_most",
        "a SaplingRecovery input's two variable-base multiplications are over half of its multiplications over Jubjub's base field",
        2
        * sapling_recovery_mults(
            {Op.VARIABLE_BASE_JUBJUB: sapling_recovery_input[Op.VARIABLE_BASE_JUBJUB]}, False
        )
        > sapling_recovery_mults(sapling_recovery_input, False),
    )
    shared_others = {
        "flock": best_for(Family.FLOCK_ARC, "recovery_shared4")[1],
        "bitz": best_for(Family.BITZ_ARC, "recovery_shared4", zk=True)[1],
    }
    separate_others = {
        "flock": best_for(Family.FLOCK_ARC, "recovery", count=4)[1],
        "bitz": best_for(Family.BITZ_ARC, "recovery", count=4, zk=True)[1],
    }
    for scheme, work in shared_others.items():
        fig(f"tx_recovery4_shared_{scheme}_s", secs(work))
        fig(f"tx_recovery4_separate_{scheme}_s", secs(separate_others[scheme]))
        fig(
            f"tx_recovery4_shared_{scheme}_saving_pct",
            round(100 * (1 - work / separate_others[scheme])),
        )
    best_route = kishu_route(q["arith"]) if "arith" in q else KishuMulRoute.FINGERPRINT
    key_digits, key_piop = recovery_key_part(best_route)
    whole = recovery_cost(KISHU_ARITH[best_route], HashPolicy.BLAKE2S)
    key_doodads = doodads(key_digits, key_piop, True)
    whole_doodads = doodads(whole, recovery_piop(best_route), True)
    fig("recovery_key_digits", millions(key_digits, 3))
    fig("recovery_key_digits_pct", round(100 * key_digits / whole))
    fig("recovery_key_doodads_zk", millions(key_doodads, 3))
    fig("recovery_key_doodads_zk_pct", round(100 * key_doodads / whole_doodads))
    _, w2 = kishu_best("recovery", zk=True, count=2)
    for notes, separate in ((2, w2), (4, w4)):
        configuration, work = shared[notes]
        fig(f"tx_recovery{notes}_shared_kishu_zk_s", secs(work))
        fig(f"tx_recovery{notes}_shared_kishu_zk_note_s", secs(work / notes))
        fig(f"tx_recovery{notes}_separate_kishu_zk_s", secs(separate))
        fig(f"tx_recovery{notes}_shared_saving_pct", round(100 * (1 - work / separate)))
        fig(f"tx_recovery{notes}_shared_kishu_zk_rank", tex_step(step_rank_text(configuration)))
    guard(
        "recovery_shared_key_saves",
        "proving the key's part once saves between 3% and 10% of a zero-knowledge Kishu recovery transaction of four notes under one key, which is less than the key's share of the circuit's doodads, and less again for two notes",
        0.03 < 1 - shared[4][1] / w4 < 0.1
        and 1 - shared[4][1] / w4 < key_doodads / whole_doodads
        and 0 < 1 - shared[2][1] / w2 < 1 - shared[4][1] / w4,
    )

    # The minimum over the width is shallow: the widths on the grid within two percent of it.
    def band(app, n, sample):
        least = kishu_zk_optimum(app, n, sample)[2]
        close = [a for a in MASK_ALPHA_GRID if kishu_zk_best(app, a, sample, n)[1] < 1.02 * least]
        return min(close), max(close)

    excess, optima = {}, {}
    for name, sample in SAMPLER_RATES.items():
        worst = 0
        for app, n in PAGE_APPLICATIONS:
            a, q, wo = kishu_zk_optimum(app, n, sample)
            w_page = kishu_zk_best(app, MASK_ALPHA, sample, n)[1]
            # The device's statement alone is one compression: its transaction is its merges,
            # and its optimum is no transaction's. The transactions using BLINCS or SLH-DSA at
            # NIST Level 3 are tens or hundreds of millions of digits, and are left out of both
            # statements too.
            if app != "qk" and not any(auth in app for auth in LARGE_SIGNATURE_AUTHS):
                optima[(name, app, n)] = a
                worst = max(worst, w_page / wo - 1)
            KISHU_ZK_ALPHA.setdefault(f"{app}:{n}", {})[name] = dict(
                alpha=round(a, 1),
                step_rank=step_rank_text(q),
                zk_s=secs(wo),
                page_alpha_s=secs(w_page),
            )
        excess[name] = worst
    lo, hi = band("recovery", 1, MASK_SAMPLE_WORD_MULTS)
    fig("kishu_zk_alpha_recovery_band_min", sig(lo))
    fig("kishu_zk_alpha_grid_top", fmt(round(max(MASK_ALPHA_GRID))))
    fig("kishu_zk_alpha_page_excess_pct", sig(100 * excess["page"]))
    fig("kishu_zk_alpha_least_min", sig(min(optima.values())))
    guard(
        "alpha_optimum_above_page",
        "the transaction measure's least zero-knowledge work is at a width several times the page's for every transaction-sized application except those using BLINCS or SLH-DSA at NIST Level 3, at every sampler rate, and at the top of the width grid for the recovery circuit, since the masked matrix does not move across the grid",
        all(a > 4 * MASK_ALPHA for a in optima.values())
        and hi == max(MASK_ALPHA_GRID)
        and len({FIGURES[f"mask_matrix_alpha{a}"] for a in MASK_ALPHAS}) == 1,
    )
    guard(
        "alpha_page_excess",
        "the page's width keeps nine digit planes a coordinate and is within a quarter of the measure's least for every transaction-sized application except those using BLINCS or SLH-DSA at NIST Level 3, at the page's sampler",
        mask_length(log_n=recovery_log_n, digit_max=kishu_bits) == 9 and excess["page"] < 0.25,
    )
    p, w = best_for(
        Family.AKITA_PASTA_Q64, "recovery", HashPolicy.POSEIDON, zk=True, hashes=HashPolicy.POSEIDON
    )
    fig("tx_recovery_pasta_q64_zk_s", secs(w))
    fig("tx_recovery_pasta_q64_zk_rank", p["step_rank"])
    p, w = best_for(Family.BITZ_ARC, "recovery", zk=True)
    fig("tx_recovery_bitz_zk_s", secs(w))
    fig("tx_recovery_bitz_zk_more_kb", kb(p["bytes"] - bitz_recovery_bytes))
    guard(
        "bitz_recovery_zk_unchanged",
        "BitZ's recovery prover is unchanged with zero knowledge",
        abs(w / bitz_recovery_work - 1) < 0.01,
    )

    # Tachyon transactions (the Tachyon transactions paragraph). Over Pasta the nodes are the
    # measured circuits; over Goldilocks and in a Boolean circuit a node is many steps.
    for node, (gates, *_) in TACHYON_STEPS.items():
        if node != "Rerandomize":
            fig(f"tachyon_{node}_gates", fmt(gates))
    fig("tachyon_rank13_gates", fmt(gate_budget(13)))
    guard(
        "tachyon_nodes_fit_rank13",
        "every Tachyon node fits step rank 13's circuit",
        all(g <= gate_budget(13) for g, *_ in TACHYON_STEPS.values()),
    )
    action_nodes = ("SpendBind", "SpendAction", "OutputBind", "OutputAction", "FeeFuse")
    gold_upper = [
        math.ceil(
            tachyon_node_cost(Arithmetization.FIELD64, HashPolicy.POSEIDON, n, bits_as_mults=True)
            / gate_budget(17)
        )
        for n in action_nodes
    ]
    fig("tachyon_node_gold17_upper_min", min(gold_upper))
    fig("tachyon_node_gold17_upper_max", max(gold_upper))
    gold_steps = [
        math.ceil(
            tachyon_node_cost(Arithmetization.FIELD64, HashPolicy.POSEIDON, n) / gate_budget(17)
        )
        for n in action_nodes
    ]
    bool_steps = [
        math.ceil(tachyon_node_cost(Arithmetization.BOOLEAN, HashPolicy.BLAKE3, n) / BOOL_STEP_BITS)
        for n in action_nodes
    ]
    fig("tachyon_node_gold17_min", min(gold_steps))
    fig("tachyon_node_gold17_max", max(gold_steps))
    fig("tachyon_node_bool_min", min(bool_steps))
    fig("tachyon_node_bool_max", max(bool_steps))
    guard(
        "tachyon_bits_as_mults_more_steps",
        "pricing a Tachyon node's remaining gates as multiplications gives more steps over Akita's 64-bit field than pricing them as bits, for every action node",
        all(u > s for u, s in zip(gold_upper, gold_steps)),
    )
    fig("tachyon2_nodes", len(tachyon_nodes(*TACHYON_TRANSACTIONS[2])))
    fig("tachyon2_pedersen13_steps", tx_steps(checked_in, "tachyon2", HashPolicy.POSEIDON))
    guard(
        "tachyon2_rank13_packing",
        "at step rank 13 no two action circuits of two tachyactions share a step and the merge rides with the fee step",
        tx_steps(checked_in, "tachyon2", HashPolicy.POSEIDON)
        == len(tachyon_nodes(*TACHYON_TRANSACTIONS[2])) - 1,
    )
    rank15, rank16 = (
        best_for(Family.RAGU_PEDERSEN, "tachyon2", HashPolicy.POSEIDON, step_rank=r, floor=128)[0]
        for r in (15, 16)
    )
    guard(
        "tachyon2_rank16_one_step",
        "at step rank 16, and not at 15, every circuit of two tachyactions fits one step beside the two rerandomization fuses",
        tx_steps(rank16, "tachyon2", HashPolicy.POSEIDON) == 3
        and tx_steps(rank15, "tachyon2", HashPolicy.POSEIDON) > 3,
    )
    w = tx_work(checked_in, "tachyon2", HashPolicy.POSEIDON)
    tx_checks.append(
        dict(
            family=Family.RAGU_PEDERSEN,
            label=checked_in["label"],
            app="tachyon2",
            policy=HashPolicy.POSEIDON,
            count=1,
            transaction=w,
        )
    )
    fig("tx_tachyon2_pedersen_s", secs(w))
    fig(
        "tx_tachyon2_tachyon_tree_s",
        secs(
            len(tachyon_nodes(*TACHYON_TRANSACTIONS[2]))
            * (checked_in["step_prover"] + checked_in["accumulation_prover"]),
            3,
        ),
    )
    p, w = best_for(Family.RAGU_PEDERSEN, "tachyon2", HashPolicy.POSEIDON, step_rank=15, floor=128)
    fig("tx_tachyon2_pedersen15_s", secs(w))
    fig("tx_tachyon2_pedersen15_E", p["E"])
    fig("tx_tachyon2_pedersen15_steps", tx_steps(p, "tachyon2", HashPolicy.POSEIDON))
    p, w = best_for(
        Family.AKITA_PASTA_Q64, "tachyon2", HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON
    )
    fig("tx_tachyon2_pasta_q64_s", secs(w))
    fig("tx_tachyon2_pasta_q64_rank", p["step_rank"])
    p, w = best_for(Family.BITZ_ARC, "tachyon2")
    fig("tx_tachyon2_bitz_s", secs(w))
    fig("tx_tachyon2_bitz_rank", p["step_rank"])
    bitz_tachyon2_work = w
    p, w = kishu_best("tachyon2")
    fig("tx_tachyon2_kishu_route", p["route"].value)
    fig("tx_tachyon2_kishu_s", secs(w))
    fig("tx_tachyon2_kishu_rank", tex_step(step_rank_text(p)))
    fig("tx_tachyon2_kishu_hash", HASH_LABEL[p["hashes"]][2:])
    p, w = best_for(Family.AKITA_FP64, "tachyon2", HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON)
    fig("tx_tachyon2_fp64_s", secs(w))
    fig("tx_tachyon2_fp64_steps", tx_steps(p, "tachyon2", HashPolicy.POSEIDON))
    p, w = best_for(Family.FLOCK_ARC, "tachyon2")
    fig("tx_tachyon2_f2_s", secs(w))
    fig("tx_tachyon2_f2_steps", tx_steps(p, "tachyon2", HashPolicy.BLAKE3))
    p, w = best_for(
        Family.AKITA_PASTA_Q64, "tachyon2", HashPolicy.POSEIDON, zk=True, hashes=HashPolicy.POSEIDON
    )
    fig("tx_tachyon2_pasta_q64_zk_s", secs(w))
    p, w = kishu_best("tachyon2", zk=True)
    fig("tx_tachyon2_kishu_zk_s", secs(w))
    p, w = best_for(Family.BITZ_ARC, "tachyon2", zk=True)
    guard(
        "bitz_tachyon2_zk_unchanged",
        "BitZ's two-tachyaction prover is unchanged with zero knowledge",
        abs(w / bitz_tachyon2_work - 1) < 0.01,
    )
    w = tx_work(checked_in, "tachyon16", HashPolicy.POSEIDON)
    tx_checks.append(
        dict(
            family=Family.RAGU_PEDERSEN,
            label=checked_in["label"],
            app="tachyon16",
            policy=HashPolicy.POSEIDON,
            count=1,
            transaction=w,
        )
    )
    fig("tx_tachyon16_pedersen_s", secs(w))
    fig("tx_tachyon16_pedersen_steps", tx_steps(checked_in, "tachyon16", HashPolicy.POSEIDON))
    p, w = best_for(Family.RAGU_PEDERSEN, "tachyon16", HashPolicy.POSEIDON, step_rank=15, floor=128)
    fig("tx_tachyon16_pedersen15_s", secs(w))
    fig("tx_tachyon16_pedersen15_steps", tx_steps(p, "tachyon16", HashPolicy.POSEIDON))
    fig(
        "tx_tachyon16_pasta_q64_s",
        secs(
            best_for(
                Family.AKITA_PASTA_Q64, "tachyon16", HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON
            )[1]
        ),
    )
    fig("tx_tachyon16_bitz_s", secs(best_for(Family.BITZ_ARC, "tachyon16")[1]))
    fig("tx_tachyon16_kishu_s", secs(kishu_best("tachyon16")[1]))
    fig(
        "tx_tachyon16_fp64_s",
        secs(
            best_for(
                Family.AKITA_FP64, "tachyon16", HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON
            )[1]
        ),
    )
    # Orchard's Halo 2 prover on the same machine with assembly, one thread (2026-11-14): two
    # actions and sixteen.
    HALO2_SECONDS = {2: 1.88, 16: 14.0}
    fig("halo2_2_s", HALO2_SECONDS[2])
    fig("halo2_16_s", sig(HALO2_SECONDS[16]))
    ratios = sorted(
        tx_work(checked_in, f"tachyon{n}", HashPolicy.POSEIDON) / RATE_PER_S / HALO2_SECONDS[n]
        for n in HALO2_SECONDS
    )
    fig("tachyon_over_halo2_min", sig(ratios[0]))
    fig("tachyon_over_halo2_max", sig(ratios[-1]))

    # The decider's ranges by family group (the axes list), in milliseconds over the configurations
    # shown under either hash policy at the default floor.
    def decider_ms(families, hashes=None):
        """Pedersen-IPA and Flock-Akita are shown at the 128-bit floor alone."""
        return sorted(
            p["verify"] / WORD_MULTS_PER_MS
            for f in families
            for p in shown(
                f,
                HashPolicy.POSEIDON,
                floor=128
                if f in (Family.RAGU_PEDERSEN, Family.FLOCK_AKITA_Q128)
                else DEFAULT_FLOOR,
            )
            if hashes is None or p["hashes"] == hashes
        )

    fast = decider_ms(
        (
            Family.AKITA_FP128,
            Family.AKITA_FP64,
            Family.FLOCK_ARC,
            Family.FLOCK_REC,
            Family.FLOCK_AKITA_Q128,
        )
    ) + decider_ms(
        (
            Family.WHIR_PASTA_ARC,
            Family.WHIR_GOLD_ARC,
            Family.WHIR_PASTA_GOLD_ARC,
            Family.WHIR_PASTA_REC,
            Family.WHIR_GOLD_REC,
            Family.WHIR_PASTA_GOLD_REC,
            Family.PLONKY3_GOLD_ARC,
            Family.PLONKY3_GOLD_REC,
        ),
        HashPolicy.BLAKE3,
    )
    guard(
        "fast_deciders_under_10ms",
        "the 64-bit and 128-bit lattice configurations, the binary-field families and the BLAKE3 hash-based deciders take under ten milliseconds",
        max(fast) < 10,
    )

    for name, families, hashes in (
        (
            "pasta",
            (
                Family.AKITA_PASTA,
                Family.AKITA_PASTA_Q64,
                Family.AKITA_PASTA_SIS,
                *KISHU,
                Family.BITZ_ARC,
                Family.BITZ_REC,
            ),
            None,
        ),
        ("pedersen", (Family.RAGU_PEDERSEN,), None),
        ("whir_gold", (Family.WHIR_GOLD_ARC, Family.WHIR_GOLD_REC), HashPolicy.POSEIDON),
        ("whir_pasta", (Family.WHIR_PASTA_ARC, Family.WHIR_PASTA_REC), HashPolicy.POSEIDON),
    ):
        ms = decider_ms(families, hashes)
        fig(f"decider_{name}_ms_min", sig(ms[0], 3))
        fig(f"decider_{name}_ms_max", sig(ms[-1], 3))

    # The stage groups' support (the accumulation prover paragraph): Ragu's native stages'
    # values, and the bits they are in Kishu.
    fig("stage_values", fmt(STAGE_VALUES_TOTAL))
    fig(
        "kishu_stage_digits",
        sig(STAGE_VALUES_TOTAL * STAGE_VALUE_COEFFICIENTS[LatticeVariant.KISHU], 2),
    )
    # Kishu's accumulation prover against its step's length: the fold's sum-checks run over the
    # accumulator, which is the step.
    zk_configurations = sorted(
        shown(
            Family.KISHU_FP64_CONVENTIONAL, HashPolicy.BLAKE3, zk=True, route=KishuMulRoute.LIMBS
        ),
        key=lambda p: p["step_rank"],
    )
    fig("kishu_step_shortest", tex_step(step_label(round(2 ** zk_configurations[0]["step_rank"]))))
    fig("kishu_step_longest", tex_step(step_label(round(2 ** zk_configurations[-1]["step_rank"]))))
    fig("kishu_accumulation_shortest_m", mil(zk_configurations[0]["accumulation_prover"]))
    fig("kishu_accumulation_longest_m", mil(zk_configurations[-1]["accumulation_prover"]))
    guard(
        "kishu_accumulation_grows_with_step",
        "Kishu's accumulation prover grows with its step's length",
        all(
            a["accumulation_prover"] < b["accumulation_prover"]
            for a, b in zip(zk_configurations, zk_configurations[1:])
        ),
    )

    # Accumulator memory (the axes list).
    fig(
        "memory_pasta_q64_rank17",
        mb(pick(Family.AKITA_PASTA_Q64, step_rank=17, hashes=HashPolicy.POSEIDON)["memory"], 3),
    )
    fig(
        "memory_kishu_rank21",
        mb(
            pick(
                Family.KISHU_FP64_CONVENTIONAL,
                step_rank=21,
                hashes=HashPolicy.BLAKE3,
                check="sumcheck",
                route=KishuMulRoute.LIMBS,
            )["memory"]
        ),
    )
    fig(
        "memory_pedersen_rank13",
        mb(
            pick(Family.RAGU_PEDERSEN, floor=128, step_rank=13, E=4, binders=4, packing=False)[
                "memory"
            ]
        ),
    )
    fig(
        "memory_pedersen_rank13_3",
        mb(
            pick(Family.RAGU_PEDERSEN, floor=128, step_rank=13, E=4, binders=4, packing=False)[
                "memory"
            ],
            3,
        ),
    )

    # Peak fuse memory (the axes list): Kishu at step rank 21 with and without zero knowledge, Akita over Pasta with commitments over 𝔽_{2⁶⁴ − 59} at step rank 17, and Pedersen-IPA at step rank 13.
    kishu21 = dict(
        step_rank=21, hashes=HashPolicy.BLAKE3, check="sumcheck", route=KishuMulRoute.LIMBS
    )
    fig(
        "peak_kishu_rank21_zk",
        mb(pick(Family.KISHU_FP64_CONVENTIONAL, zk=True, **kishu21)["peak_memory"]),
    )
    fig("peak_kishu_rank21", mb(pick(Family.KISHU_FP64_CONVENTIONAL, **kishu21)["peak_memory"]))
    fig(
        "peak_pasta_q64_rank17",
        mb(
            pick(Family.AKITA_PASTA_Q64, step_rank=17, hashes=HashPolicy.POSEIDON)["peak_memory"], 3
        ),
    )
    fig(
        "peak_pedersen_rank13",
        mb(
            pick(Family.RAGU_PEDERSEN, floor=128, step_rank=13, E=4, binders=4, packing=False)[
                "peak_memory"
            ]
        ),
    )
    fig("packed_digit_bits", PACKED_DIGIT_BITS - 1)

    # The circuit budget table: the rows of its body.
    def budget_row(b):
        fixed = (
            _model["packed"](_model["NATIVE_FIXED"], b["step_rank"]),
            _model["packed"](_model["NESTED_FIXED"], b["step_rank"]),
        )
        today = (len(_model["NATIVE_FIXED"]), len(_model["NESTED_FIXED"]))
        packed = "as today" if fixed == today else f"{fixed[0]}, {fixed[1]}"
        binders = "none fits" if b["binders"] is None else b["binders"]
        return (
            f'    <tr><td>{b["step_rank"]}</td><td class="num">{fmt(b["gates"])}</td><td class="num">{b["endoscalings"]}</td>'
            f'<td class="num">{binders}</td><td class="num">{packed}</td></tr>'
        )

    fig("budget_rows", "\n" + "\n".join(budget_row(b) for b in budget) + "\n  ")
    fig("fixed_native_count", len(_model["NATIVE_FIXED"]))
    fig("fixed_nested_count", len(_model["NESTED_FIXED"]))
    for side, fixed in (("native", "NATIVE_FIXED"), ("nested", "NESTED_FIXED")):
        for name, gates in _model[fixed].items():
            fig(f"fixed_{side}_{name}", fmt(gates))
    fig("step_gates_per_point", _model["STEP_GATES_PER_POINT"])
    fig("step_gates_overhead", _model["STEP_GATES_OVERHEAD"])
    fig(
        "endoscaling_step_gates",
        fmt(4 * _model["STEP_GATES_PER_POINT"] + _model["STEP_GATES_OVERHEAD"]),
    )
    fig("binder_gates_per_challenge", _model["BINDER_GATES_PER_CHALLENGE"])
    fig("binder_gates_overhead", _model["BINDER_GATES_OVERHEAD"])
    fig("challenges_bound", _model["CHALLENGES_BOUND"])
    fig("budget_gates_13", fmt(gate_budget(13)))
    fig("budget_constraints_13", fmt(4 * gate_budget(13)))
    for r in (14, 15):
        fig(f"packed_native_{r}", _model["packed"](_model["NATIVE_FIXED"], r))
        fig(f"packed_nested_{r}", _model["packed"](_model["NESTED_FIXED"], r))

    # Pedersen-IPA's checked-in configuration and the smallest proofs that fit (the Proof bytes
    # item, the Rank paragraph, and pasta-proof-size.md's budget paragraphs).
    ch = pick(Family.RAGU_PEDERSEN, floor=128, step_rank=13, E=4, binders=4, packing=False)
    fig("pedersen_checked_in_bytes", fmt(ch["bytes"] + 4 * HEADER_ELEMENT_BYTES))
    # Ragu's wire format: the payload behind a 28-byte envelope, with no headers.
    fig("pedersen_checked_in_wire_bytes", fmt(ch["bytes"] + 28))
    assert ch["bytes"] + 28 == 28 + 4 + (104 + 17 + 2 * (6 + 2 * 13 + 21)) * 32, (
        "the size model no longer gives the length that Ragu's own test pins "
        "(crates/ragu_pcd/src/serialization/format.rs)"
    )
    nat, nes = _model["counts"](*fixed_counts(13, False), 4, 4, 4)
    fig("ragu_rev", RAGU_REVISION[:8])
    fig("tachyon_rev", TACHYON_REVISION[:7])
    fig("pedersen_native_rx", nat)
    fig("pedersen_nested_rx", nes)
    fig("pedersen_components", nat + nes)
    fig("pedersen_instance_native", nat + 2)
    fig("pedersen_instance_nested", nes + 2)
    fig("pedersen_instance_points", _model["instance_points"](nat, nes))
    fig("pedersen_instance_scalars", _model["INSTANCE_SCALARS"])
    fig("pedersen_instance_bytes", fmt(_model["instance_bytes"](nat, nes)))
    fig("pedersen_per_curve_bytes", fmt(_model["per_curve_bytes"](13)))
    fig("pedersen_online_commitment_bytes", _model["ONLINE_POLYS"] * 32)
    native_steps = nat - fixed_counts(13, False)[0] - 4
    nested_steps = nes - fixed_counts(13, False)[1]
    fig("pedersen_endoscaling_steps", native_steps + nested_steps)
    fig("pedersen_binders", 4)
    fig("pedersen_fuse_seconds", f"{PEDERSEN_FUSE_SECONDS:.2f}")
    fig("pedersen_fuse_seconds_before", f"{PEDERSEN_FUSE_SECONDS_BEFORE:.2f}")
    fig(
        "pedersen_fuse_faster_pct",
        round(100 * (1 - PEDERSEN_FUSE_SECONDS / PEDERSEN_FUSE_SECONDS_BEFORE)),
    )
    fig("pedersen_fuse_commitments", PEDERSEN_FUSE_COMMITMENTS)
    fig(
        "pedersen_estimate_over_pct",
        round(100 * (11 * 32 * 255 / 13 / pedersen_per_coefficient(13) - 1)),
    )
    fig("binder_gates_min", fmt(min(_model["BINDER_GATES"])))
    fig("binder_gates_max", fmt(max(_model["BINDER_GATES"])))
    # The effect of the endoscalings a step holds on the proof, at step rank 14 with four
    # binders: the components and bytes that wider steps remove.
    by_E = {E: _model["counts"](*fixed_counts(14, False), 4, E, E) for E in (4, 8, 16)}
    fig("pedersen_E4_to_E8_components", sum(by_E[4]) - sum(by_E[8]))
    fig("pedersen_E4_to_E8_bytes", fmt(32 * (sum(by_E[4]) - sum(by_E[8]))))
    fig("pedersen_E8_to_E16_bytes", fmt(32 * (sum(by_E[8]) - sum(by_E[16]))))
    # What no parameter changes, at step rank 14: the circuit index, the instance's scalars,
    # the online polynomial commitments, and both curves' messages.
    fig(
        "pedersen_fixed_kb",
        sig(
            (
                4
                + (_model["INSTANCE_SCALARS"] + _model["ONLINE_POLYS"]) * 32
                + 2 * _model["per_curve_bytes"](14)
            )
            / 1000
        ),
    )
    fig("pedersen_checked_in_h2_bytes", fmt(ch["bytes"] + 2 * HEADER_ELEMENT_BYTES))
    fig("pedersen_checked_in_h0_bytes", fmt(ch["bytes"]))
    guard(
        "rank14_adds_128_bytes",
        "step rank 14 adds 128 bytes to the checked-in proof",
        pick(Family.RAGU_PEDERSEN, floor=128, step_rank=14, E=4, binders=4, packing=False)["bytes"]
        - ch["bytes"]
        == 128,
    )
    least = {
        r: min(
            shown(Family.RAGU_PEDERSEN, HashPolicy.POSEIDON, step_rank=r, floor=128),
            key=lambda p: (p["bytes"], p["prover"]),
        )
        for r in (14, 15, 16)
    }
    # The note compares these with the checked-in proof at a two-element header.
    fig("pedersen_least14_bytes", fmt(least[14]["bytes"] + 2 * HEADER_ELEMENT_BYTES))
    fig("pedersen_least15_bytes", fmt(least[15]["bytes"] + 2 * HEADER_ELEMENT_BYTES))
    fig("pedersen_least15_E", least[15]["E"])
    guard(
        "smallest_pedersen_proofs",
        "the smallest step rank-14 proof has the fixed circuits packed, and the smallest step rank-15 proof one binder and the fixed circuits packed",
        least[14]["packing"] and least[15]["packing"] and least[15]["binders"] == 1,
    )
    guard(
        "rank16_no_bytes_gain",
        "step rank 16 gains no bytes over step rank 15",
        least[16]["bytes"] >= least[15]["bytes"],
    )
    guard(
        "rank14_packed_beats_13",
        "step rank 14 with the fixed circuits packed beats step rank 13 on bytes, prover commitment work and atoms",
        any(
            p["bytes"] < ch["bytes"]
            and p["prover"] < ch["prover"]
            and p["accumulation"] < ch["accumulation"]
            for p in shown(
                Family.RAGU_PEDERSEN, HashPolicy.POSEIDON, step_rank=14, packing=True, floor=128
            )
        ),
    )
    guard(
        "ranks_15_16_trade_prover",
        "step ranks 15 and 16 buy bytes and atoms with prover commitment work",
        all(
            least[r]["bytes"] < least[14]["bytes"]
            and least[r]["accumulation"] < least[14]["accumulation"]
            and least[r]["prover"] > least[14]["prover"]
            for r in (15, 16)
        ),
    )
    fig("pedersen_rank14_E16_b1_bytes", fmt(size(*fixed_counts(14, False), 1, 16, 16, 14, 2)[0]))
    fig("pedersen13_decider_ms", sig(ch["verify"] / WORD_MULTS_PER_MS, 3))
    fig("pedersen_per_coeff_13", sig(pedersen_per_coefficient(13)))
    fig("pedersen_per_coeff_14", sig(pedersen_per_coefficient(14)))
    for v in (
        LatticeVariant.PASTA,
        LatticeVariant.PASTA_Q64,
        LatticeVariant.FP128,
        LatticeVariant.FP64,
    ):
        fig(f"ajtai_per_coeff_{v.value}", sig(ajtai_per_coefficient(v)))
    fig("min_binders_14", min_binders(14))
    guard(
        "rank12_configurations",
        "step rank 12 has no Pedersen-IPA configurations and no Akita configurations under BLAKE3",
        not shown(Family.RAGU_PEDERSEN, HashPolicy.POSEIDON, step_rank=12, floor=128)
        and not any(shown(AKITA_FAMILY[v], step_rank=12, hashes=HashPolicy.BLAKE3) for v in DIGITS),
    )
    fig("bitz_max_rank", BITZ_STEP_RANKS[-1])
    fig(
        "kishu_max_step",
        tex_step(
            step_label(
                round(2 ** max(p["step_rank"] for f in KISHU for p in points if p["family"] == f))
            )
        ),
    )

    # Akita at step rank 16 under the two hash policies (the Hashes paragraph), and step rank 17 under
    # BLAKE3 (the Rank paragraph).
    VARIANTS = tuple(DIGITS)
    PASTA_VARIANTS = (LatticeVariant.PASTA_Q64, LatticeVariant.PASTA_SIS, LatticeVariant.PASTA)
    a16 = {
        (v, hp): pick(AKITA_FAMILY[v], step_rank=16, hashes=hp)
        for v in VARIANTS
        for hp in QUOTED_HASH_POLICIES
    }
    Kg = STAGES + 1
    absorbed = [
        akita_absorbed_bytes(v, Kg, a16[(v, HashPolicy.BLAKE3)]["circuits"], False)
        for v in VARIANTS
    ]
    fig("akita16_absorbed_kb_min", sig(min(absorbed) / 1000, 1))
    fig("akita16_absorbed_kb_max", sig(max(absorbed) / 1000, 1))
    fig("blake3_parent_overhead_pct", sig(100 * BLAKE3_BLOCK / BLAKE3_CHUNK, 3))
    fig("blake3_chunk_bytes", fmt(BLAKE3_CHUNK))
    fig("akita16_compressions_min", transcript_compressions(min(absorbed)))
    fig("akita16_compressions_max", transcript_compressions(max(absorbed)))
    atoms = [a16[(v, HashPolicy.POSEIDON)]["accumulation"] for v in VARIANTS]
    fig("akita16_atoms_min", min(atoms))
    fig("akita16_atoms_max", max(atoms))
    fig(
        "fp128_16_poseidon_gates",
        millions(a16[(LatticeVariant.FP128, HashPolicy.POSEIDON)]["gates"]),
    )
    fig("fp128_16_blake3_gates", millions(a16[(LatticeVariant.FP128, HashPolicy.BLAKE3)]["gates"]))
    fig(
        "pasta_q64_16_blake3_gates",
        millions(a16[(LatticeVariant.PASTA_Q64, HashPolicy.BLAKE3)]["gates"]),
    )
    guard(
        "blake3_rank16_small_fields_same",
        "Akita's 64-bit field and the 128-bit field have the same merge gates and circuits under BLAKE3 at step rank 16",
        a16[(LatticeVariant.FP64, HashPolicy.BLAKE3)]["gates"]
        == a16[(LatticeVariant.FP128, HashPolicy.BLAKE3)]["gates"]
        and a16[(LatticeVariant.FP64, HashPolicy.BLAKE3)]["circuits"]
        == a16[(LatticeVariant.FP128, HashPolicy.BLAKE3)]["circuits"],
    )
    guard(
        "blake3_rank16_pasta_same",
        "the three Pasta variants have the same merge gates and circuits under BLAKE3 at step rank 16 to within 5%",
        max(a16[(v, HashPolicy.BLAKE3)]["gates"] for v in PASTA_VARIANTS)
        < 1.05 * min(a16[(v, HashPolicy.BLAKE3)]["gates"] for v in PASTA_VARIANTS)
        and len({a16[(v, HashPolicy.BLAKE3)]["circuits"] for v in PASTA_VARIANTS}) == 1,
    )
    fig("fp128_16_blake3_circuits", a16[(LatticeVariant.FP128, HashPolicy.BLAKE3)]["circuits"])
    fig(
        "pasta_q64_16_blake3_circuits",
        a16[(LatticeVariant.PASTA_Q64, HashPolicy.BLAKE3)]["circuits"],
    )
    fig("fp128_16_poseidon_circuits", a16[(LatticeVariant.FP128, HashPolicy.POSEIDON)]["circuits"])
    guard(
        "poseidon_rank16_two_circuits",
        "Akita's merge takes two circuits with Poseidon at step rank 16",
        all(a16[(v, HashPolicy.POSEIDON)]["circuits"] == 2 for v in VARIANTS),
    )
    for v in (LatticeVariant.FP128, LatticeVariant.FP64):
        fig(f"{v.value}_16_blake3_prover", sci(a16[(v, HashPolicy.BLAKE3)]["prover"]))
        fig(f"{v.value}_16_poseidon_prover", sci(a16[(v, HashPolicy.POSEIDON)]["prover"]))
    ratio = {
        v: a16[(v, HashPolicy.BLAKE3)]["prover"] / a16[(v, HashPolicy.POSEIDON)]["prover"]
        for v in VARIANTS
    }
    for v in (
        LatticeVariant.FP128,
        LatticeVariant.FP64,
        LatticeVariant.PASTA,
        LatticeVariant.PASTA_Q64,
    ):
        fig(f"{v.value}_16_prover_ratio", sig(ratio[v]))
    guard(
        "blake3_prover_ratios",
        "the two Pasta-modulus variants have the same BLAKE3-to-Poseidon merge prover ratio; the 64-bit field's is above the 128-bit field's and the 64-bit-commitment variant's above the Pasta-modulus ones', since at the 64-bit modulus the wider BLAKE3 accumulator takes the matrix to degree 1,024",
        ratio[LatticeVariant.FP64] > 1.05 * ratio[LatticeVariant.FP128]
        and sig(ratio[LatticeVariant.PASTA_SIS]) == sig(ratio[LatticeVariant.PASTA])
        and ratio[LatticeVariant.PASTA_Q64] > 1.05 * ratio[LatticeVariant.PASTA],
    )
    more_bytes = {
        v: a16[(v, HashPolicy.BLAKE3)]["bytes"] - a16[(v, HashPolicy.POSEIDON)]["bytes"]
        for v in VARIANTS
    }
    fig(
        "akita16_more_kb_small_min",
        round(min(more_bytes[v] for v in (LatticeVariant.FP128, LatticeVariant.FP64)) / 1000),
    )
    fig(
        "akita16_more_kb_small_max",
        round(max(more_bytes[v] for v in (LatticeVariant.FP128, LatticeVariant.FP64)) / 1000),
    )
    fig("akita16_more_kb_pasta_min", round(min(more_bytes[v] for v in PASTA_VARIANTS) / 1000))
    fig("akita16_more_kb_pasta_max", round(max(more_bytes[v] for v in PASTA_VARIANTS) / 1000))
    more_atoms = [
        a16[(v, HashPolicy.BLAKE3)]["accumulation"] - a16[(v, HashPolicy.POSEIDON)]["accumulation"]
        for v in VARIANTS
    ]
    fig("akita16_more_atoms_min", sig(min(more_atoms)))
    fig("akita16_more_atoms_max", sig(max(more_atoms)))
    cuts = [
        1
        - pick(AKITA_FAMILY[v], step_rank=17, hashes=HashPolicy.BLAKE3)["prover"]
        / a16[(v, HashPolicy.BLAKE3)]["prover"]
        for v in VARIANTS
    ]
    fig("akita17_blake3_cut_pct_min", round(100 * min(cuts)))
    fig("akita17_blake3_cut_pct_max", round(100 * max(cuts)))
    less = {
        v: a16[(v, HashPolicy.BLAKE3)]["bytes"]
        - pick(AKITA_FAMILY[v], step_rank=17, hashes=HashPolicy.BLAKE3)["bytes"]
        for v in VARIANTS
    }
    fig(
        "akita17_blake3_less_kb_small",
        kb(max(less[v] for v in (LatticeVariant.FP128, LatticeVariant.FP64)), 1),
    )
    fig("akita17_blake3_less_kb_pasta", kb(max(less[v] for v in PASTA_VARIANTS), 1))
    akita_ms = sorted(
        p["verify"] / WORD_MULTS_PER_MS
        for v in (LatticeVariant.FP128, LatticeVariant.FP64)
        for p in shown(AKITA_FAMILY[v], HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON)
    )
    fig("akita_decider_ms_min", sig(akita_ms[0], 3))
    fig("akita_decider_ms_max", sig(akita_ms[-1], 3))
    pasta_ms = sorted(
        p["verify"] / WORD_MULTS_PER_MS
        for v in PASTA_VARIANTS
        for p in shown(AKITA_FAMILY[v], HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON)
    )
    fig("akita_pasta_decider_ms_max", sig(pasta_ms[-1], 3))
    for v in VARIANTS:
        fig(f"image_share_pct_{v.value}", round(100 * IMAGE_SHARE[v]))
    fig("whir_scale_147_pct", round(100 * (WHIR_SCALE[147] - 1)))
    # The 170-bit floor: its lattice configurations under BLAKE2b-384 beside the 147-bit ones
    # under BLAKE3, that floor's other two hashes beside those, and why the hash-based families
    # have no configuration.
    fig("level3_block", BLOCK_SIZES[LEVEL3_FLOOR])
    fig("opening_challenge_atoms", OPENING_CHALLENGE_ATOMS)
    # The illustrative SLH-DSA authorization, and why its small-signature parameter set.
    fig("slhdsa_192s_perms", fmt(SLHDSA_192S_VERIFY))
    fig("slhdsa_192f_perms", fmt(SLHDSA_192F_VERIFY))
    fig("slhdsa_192s_sig_bytes", fmt(SLHDSA_192S_SIG_BYTES))
    fig("slhdsa_192f_sig_bytes", fmt(SLHDSA_192F_SIG_BYTES))
    fig("slhdsa_192s_layers", SLHDSA_192S["d"])
    fig("slhdsa_192_chains", slhdsa_chains(SLHDSA_192S))
    fig("slhdsa_192_chain_steps", 2 ** SLHDSA_192S["lg_w"] - 1)
    fig("slhdsa_192f_layers", SLHDSA_192F["d"])
    fig("slhdsa_192f_over_s_perms", sig(SLHDSA_192F_VERIFY / SLHDSA_192S_VERIFY))
    fig(
        "slhdsa_192s_over_leansphincs",
        sig(SLHDSA_192S_VERIFY / LEANSPHINCS_VERIFY[ApplicationHash.KECCAK]),
    )
    # The two signatures' transactions under Kishu's BLAKE3 variant with zero knowledge, at the
    # default floor with BLAKE3 and at the 170-bit floor with each of its hashes: the least
    # transaction work over the step ranks, in seconds on one core, and against the first.
    settings = {
        "147": dict(floor=DEFAULT_FLOOR, hashes=HashPolicy.BLAKE3),
        "level3_blake2b": dict(floor=LEVEL3_FLOOR, hashes=LEVEL3_BLAKE2B),
        "level3_blake2s": dict(floor=LEVEL3_FLOOR, hashes=LEVEL3_BLAKE2S),
        "level3_sha3_384": dict(floor=LEVEL3_FLOOR, hashes=LEVEL3_SHA3_384),
    }
    signature_apps = {"leansphincs": "zoodles_leansphincs_blake3", "slhdsa": "zoodles_slhdsa192s"}
    tx_configurations = {
        (sig_, setting): best_for(
            Family.KISHU_FP64_CONVENTIONAL, app, HashPolicy.BLAKE3, zk=True, **where
        )
        for sig_, app in signature_apps.items()
        for setting, where in settings.items()
    }
    tx_table = {key: work for key, (_, work) in tx_configurations.items()}
    base = tx_table[("leansphincs", "147")]
    slhdsa_configuration = tx_configurations[("slhdsa", "147")][0]
    fig("sigtx_slhdsa_147_rank", tex_step(step_rank_text(slhdsa_configuration)))
    fig(
        "sigtx_slhdsa_147_steps",
        tx_steps(slhdsa_configuration, "zoodles_slhdsa192s", HashPolicy.BLAKE3),
    )
    for (sig_, setting), work in tx_table.items():
        fig(f"sigtx_{sig_}_{setting}_s", sig(work / WORD_MULTS_PER_SECOND, 3))
        fig(f"sigtx_{sig_}_{setting}_x", sig(work / base, 2))
    guard(
        "sigtx_each_change_dearer",
        "the Zoodles transaction is dearer for Kishu with SLH-DSA than with leanSPHINCS at every setting; and under either signature it is dearer at the 170-bit floor than at 147 bits whichever of that floor's hashes is used, BLAKE3 being the cheapest of them and SHA3-384 the dearest",
        all(tx_table[("slhdsa", s_)] > tx_table[("leansphincs", s_)] for s_ in settings)
        and all(
            tx_table[(g, "147")]
            < tx_table[(g, "level3_blake2s")]
            < tx_table[(g, "level3_blake2b")]
            < tx_table[(g, "level3_sha3_384")]
            for g in signature_apps
        ),
    )
    guard(
        "slhdsa_192s_cheaper_to_verify",
        "SLH-DSA-SHAKE-192s takes fewer Keccak permutations to verify and a smaller signature than SLH-DSA-SHAKE-192f, and more than ten times leanSPHINCS's permutations",
        SLHDSA_192S_VERIFY < SLHDSA_192F_VERIFY
        and SLHDSA_192S_SIG_BYTES < SLHDSA_192F_SIG_BYTES
        and SLHDSA_192S_VERIFY > 10 * LEANSPHINCS_VERIFY[ApplicationHash.KECCAK],
    )
    fig("level3_challenge_weight", challenge_l1(LEVEL3_FLOOR))
    # The compression chain at the level, and the shipped one's two figures.
    fig("compression_shipped_first_bits", sig(SHIPPED_COMPRESSION_CHAIN[0][2], 4))
    fig("compression_shipped_second_bits", sig(SHIPPED_COMPRESSION_CHAIN[1][2], 4))
    chain3 = LEVEL3_COMPRESSION_CHAIN
    fig("compression_level3_first", fmt(chain3[0][1]))
    fig("compression_level3_second", fmt(chain3[1][1]))
    fig("compression_level3_min_bits", sig(min(c[2] for c in chain3), 4))
    fig("compression_level3_two_map_bytes", chain3[1][1] // 8)
    fig("compression_level3_four_map_bytes", LEVEL3_COMPRESSION_FOURTH[1] // 8)
    fig("compression_level3_fourth_bits", sig(LEVEL3_COMPRESSION_FOURTH[2], 4))
    guard(
        "level3_compression_chain_reaches_floor",
        "the three-map compression chain reaches the 170-bit floor at every map and chains its maps' sizes from the 8 KiB source to the shipped 1,024-bit payload; a fourth map, which was sized for a level of 165 bits, falls short of this one, as the shipped chain's maps do",
        all(c[2] >= LEVEL3_FLOOR for c in chain3)
        and 165 <= LEVEL3_COMPRESSION_FOURTH[2] < LEVEL3_FLOOR
        and chain3[0][0] == 8 * 8192
        and chain3[-1][1] == 8 * IMAGE_BYTES == LEVEL3_COMPRESSION_FOURTH[0]
        and all(x[1] == y[0] for x, y in zip(chain3, chain3[1:]))
        and all(c[2] < LEVEL3_FLOOR for c in SHIPPED_COMPRESSION_CHAIN),
    )
    fig("challenge_weight", MASK_CHALLENGE_L1)
    fig("challenge_space", f"$2^{{{round(challenge_space_bits(MASK_CHALLENGE_L1))}}}$")
    fig(
        "level3_challenge_bound_bits",
        sig(2 * math.log2(challenge_l1(LEVEL3_FLOOR) / MASK_CHALLENGE_L1), 2),
    )
    guard(
        "level3_challenge_weight_small_effect",
        "the 170-bit floor's heavier fold challenge raises the masked bound by under a bit",
        2 * math.log2(challenge_l1(LEVEL3_FLOOR) / MASK_CHALLENGE_L1) < 1,
    )
    fig("level3_classical_bits", round(CORE_SVP_EXPONENTS["classical"] * BLOCK_SIZES[LEVEL3_FLOOR]))

    # The level's planned opening against the 147-bit plan, summed over the group counts,
    # beside what the line through the 128- and 147-bit plans gives.
    def over_147(table, v):
        return 100 * (sum(table[v]) / sum(AKITA_147[v]) - 1)

    for v in (LatticeVariant.FP128, LatticeVariant.FP64):
        fig(f"level3_plan_{v.value}_pct", sig(over_147(AKITA_170_PLANNED, v)))
        fig(f"level3_line_{v.value}_pct", sig(over_147(AKITA_170_EXTRAPOLATED, v)))
    guard(
        "level3_plan_below_line",
        "that floor's planned opening is below the line through the 128- and 147-bit plans for every variant but the 64-bit field, where the two are within a point",
        all(
            over_147(AKITA_170_PLANNED, v) < over_147(AKITA_170_EXTRAPOLATED, v)
            for v in AKITA_147
            if v != LatticeVariant.FP64
        )
        and abs(
            over_147(AKITA_170_PLANNED, LatticeVariant.FP64)
            - over_147(AKITA_170_EXTRAPOLATED, LatticeVariant.FP64)
        )
        < 1,
    )
    chain_floor = math.floor(min(bits for _, _, bits in LEVEL3_COMPRESSION_CHAIN))
    fig("compression_level3_floor", chain_floor)
    guard(
        "level3_chain_allows_170",
        "the three-map chain allows the 170-bit floor and no floor above it, as the shipped chain allows the 147-bit floor and no more",
        chain_floor == LEVEL3_FLOOR
        and math.floor(min(bits for _, _, bits in SHIPPED_COMPRESSION_CHAIN)) == DEFAULT_FLOOR,
    )
    spare = [100 * (width / needed - 1) for _, _, width, needed in LEVEL3_COMPRESSION_CELLS]
    fig("compression_level3_spare_min_pct", math.floor(min(spare)))
    fig("compression_level3_spare_max_pct", math.floor(max(spare)))
    fig("compression_level3_rank", LEVEL3_COMPRESSION_CELLS[0][0])
    guard(
        "level3_compression_cells_certified",
        "the estimator's tables at the 170-bit floor certify each map of the chain at its rank with width to spare, the first two maps at rank 9 over rings of dimension 2 and 1, and the outputs are the chain's",
        all(width >= needed for _, _, width, needed in LEVEL3_COMPRESSION_CELLS)
        and [module_rank * d * 128 for module_rank, d, _, _ in LEVEL3_COMPRESSION_CELLS]
        == [out for _, out, _ in LEVEL3_COMPRESSION_CHAIN]
        and [128 * needed * d for _, d, _, needed in LEVEL3_COMPRESSION_CELLS]
        == [128 * inp for inp, _, _ in LEVEL3_COMPRESSION_CHAIN],
    )
    fig("level3_rank_scale_own", MODULE_RANK_SCALE[LEVEL3_FLOOR][LatticeVariant.FP128])
    fig("level3_rank_scale_q64", MODULE_RANK_SCALE[LEVEL3_FLOOR][LatticeVariant.FP64])
    fig("level3_rank_scale_pallas", MODULE_RANK_SCALE[LEVEL3_FLOOR][LatticeVariant.PASTA])
    fig("level3_opening_challenge_atoms", fmt(LEVEL3_OPENING_CHALLENGE_ATOMS))
    fig("projection_error", tex_pow2(-PROJECTION_ERROR_BITS))
    fig("transcript_security_bits", TRANSCRIPT_SECURITY_BITS)
    guard(
        "floor_is_lattice_assumption",
        "the transcript's target is 128 bits, the lower floor's and under the default floor's, so the default floor is the lattice assumption's; and Kishu's claim reduction in a 128-bit field falls short of the target by a few bits",
        TRANSCRIPT_SECURITY_BITS == min(LOWER_FLOORS) < DEFAULT_FLOOR
        and 0 < TRANSCRIPT_SECURITY_BITS - (2 * FP64_BITS - math.log2(LEVEL3_CLAIM_NUMERATOR)) < 8,
    )
    # How far Kishu's own claim reduction, in its 128-bit field, is short of that target when
    # counted in attempts. An attempt costs more than that many bits of work, the hash of the
    # challenge and the check of its outcome, so no proof of work is charged (the user,
    # 2026-11-27).
    fig(
        "kishu_claim_error_128",
        tex_pow2(-math.floor(2 * FP64_BITS - math.log2(LEVEL3_CLAIM_NUMERATOR))),
    )
    fig(
        "kishu_claim_grind_bits",
        math.ceil(TRANSCRIPT_SECURITY_BITS - (2 * FP64_BITS - math.log2(LEVEL3_CLAIM_NUMERATOR))),
    )
    # Where each of the level's inputs comes from.
    derived, certified = "linf-accumulation-widths-derived.tsv", "linf-accumulation-widths-170.tsv"
    guard(
        "level3_sources",
        "at the 170-bit floor the opening and its slope are the plan's for every variant, with that floor's own count of checking-field atoms; the accumulation widths are the estimator's for the 64-bit and 128-bit moduli and derived for Pallas alone; the module-rank growth is computed for the catalog's own moduli and extrapolated for the others; and no configuration uses the Booleanity check by projection, whose error is short of the 170-bit floor and within the transcript's 128-bit target at the lower floors",
        all(
            AKITA[LEVEL3_FLOOR][v]
            == [x + LEVEL3_OPENING_EXTRA.get(v, 0) for x in AKITA_170_PLANNED[v]]
            for v in AKITA_147
        )
        and LINF_SOURCES[(Modulus.Q64, LEVEL3_FLOOR)] == {certified}
        and LINF_SOURCES[(Modulus.Q128, LEVEL3_FLOOR)] == {certified}
        and LINF_SOURCES[(Modulus.PALLAS, LEVEL3_FLOOR)] == {derived}
        and all(
            src == {"linf-accumulation-widths.tsv"}
            for (_, fl), src in LINF_SOURCES.items()
            if fl != LEVEL3_FLOOR
        )
        and MODULE_RANK_SUMS_170[RankMapping.OWN] == 160
        and TRANSCRIPT_SECURITY_BITS <= PROJECTION_ERROR_BITS < LEVEL3_FLOOR
        and TRANSCRIPT_SECURITY_BITS == min(LOWER_FLOORS) < DEFAULT_FLOOR
        and not any(p["floor"] == LEVEL3_FLOOR and p.get("check") == "projection" for p in points)
        and any(p["floor"] == 147 and p.get("check") == "projection" for p in points),
    )
    # The checking field and the transcript hash that the level needs.
    lost = math.log2(LEVEL3_CLAIM_NUMERATOR)
    fig("level3_claim_numerator", LEVEL3_CLAIM_NUMERATOR)
    # The level's field is set by the largest loss factor of any one challenge, which is the
    # ring-switch challenge's for the 64-bit modulus.
    lost = math.log2(LEVEL3_RING_SWITCH_LOSS[Modulus.Q64])
    lost_fp128 = math.log2(LEVEL3_RING_SWITCH_LOSS[Modulus.Q128])
    fig("level3_ring_dimension", fmt(LEVEL3_INNER_RING_DIMENSION[Modulus.Q64]))
    fig("level3_ring_switch_loss", fmt(LEVEL3_RING_SWITCH_LOSS[Modulus.Q64]))
    fig("level3_claim_bits_needed", LEVEL3_FLOOR + math.ceil(lost))
    fig("level3_claim_error_128", tex_pow2(-math.floor(128 - lost)))
    fig("level3_claim_error_cubic", tex_pow2(-math.floor(3 * FP64_BITS - lost)))
    guard(
        "level3_claim_field_reaches_level",
        "the largest loss factor of a challenge at the 170-bit floor is the ring-switch challenge's, above the numerator of Kishu's claim reduction; its error is below 2^-170 in the cubic extension of the 64-bit field and in the quadratic extension of the 128-bit field, and above 2^-170 in a 128-bit field; and that floor's claims are in those extensions",
        LEVEL3_RING_SWITCH_LOSS[Modulus.Q64] > LEVEL3_CLAIM_NUMERATOR
        and 3 * FP64_BITS - lost >= LEVEL3_FLOOR > 128 - lost
        and 2 * 128 - lost_fp128 >= LEVEL3_FLOOR
        and LEVEL3_CLAIM_BYTES
        == {LatticeVariant.FP128: 32, LatticeVariant.FP64: 24, LatticeVariant.KISHU: 24},
    )
    fig("level3_state_bits_needed", 2 * LEVEL3_FLOOR)
    fig("level3_blake2s_provable_work", tex_pow2(BLAKE2S_STATE_BITS - LEVEL3_FLOOR))
    guard(
        "level3_transcript_hash_requirement",
        "a hash is provable at the 170-bit floor with a state and a digest of twice that floor's bits, which BLAKE2b's chaining value, SHA3-384's capacity, and a digest of 384 bits exceed, and BLAKE2s's chaining value does not",
        BLAKE2S_STATE_BITS
        < 2 * LEVEL3_FLOOR
        <= min(BLAKE2B_STATE_BITS, SHA3_384_CAPACITY_BITS, 8 * SHA3_384_DIGEST),
    )
    # A call of each of that floor's hashes against a BLAKE3 compression, in Kishu's doodads.
    blake3_doodads = doodads(BLAKE3_BITS, BLAKE3_PIOP)
    fig(
        "blake2b_over_blake3_kishu",
        sig(doodads(BLAKE2B_384_BITS_KISHU, BLAKE2B_384_PIOP) / blake3_doodads),
    )
    fig("keccak_over_blake3_kishu", sig(doodads(KECCAK_BITS, KECCAK_PIOP) / blake3_doodads))
    # BLAKE2b's count of prime-field gates is an estimate, which Akita's configurations at the
    # 170-bit floor rest on; the recovery circuit's estimate of the same compression is near it.
    fig("blake2b_gates", fmt(BLAKE2B_384_GATES))
    fig("blake2b_gates_chained", fmt(BLAKE2B_GATES))
    fig("blake2b_over_blake3_gates", sig(BLAKE2B_384_GATES / BLAKE3_GATES))
    fig("blake2b_gates_recovery_estimate", fmt(ESTIMATE_BLAKE2B_GATES))
    fig(
        "blake2b_gates_estimate_gap_pct",
        sig(100 * abs(1 - BLAKE2B_GATES / ESTIMATE_BLAKE2B_GATES)),
    )
    guard(
        "blake2b_gates_near_recovery_estimate",
        "the estimate of a BLAKE2b compression's prime-field gates, scaled from BLAKE3's count, is within 2% of the recovery circuit's estimate of the same compression",
        abs(1 - BLAKE2B_GATES / ESTIMATE_BLAKE2B_GATES) < 0.02,
    )
    # Zoodles's hashed messages under each of the study's hashes: bytes, and calls of the
    # hash's compression or permutation.
    message_policies = {
        "blake3": HashPolicy.BLAKE3,
        "blake2b": LEVEL3_BLAKE2B,
        "sha3_384": LEVEL3_SHA3_384,
    }
    fig("epoch_bytes", EPOCH_BYTES)
    fig("sha3_separator_bytes", SHA3_SEPARATOR_BYTES)
    guard(
        "sha3_separator_adds_no_permutation",
        "under SHA3-384 the domain separator prefixed to each of Zoodles's hashed messages adds no Keccak permutation to any of them",
        all(
            sha3_384_permutations(message_bytes(name, LEVEL3_SHA3_384))
            == sha3_384_permutations(message_bytes(name, LEVEL3_SHA3_384) - SHA3_SEPARATOR_BYTES)
            for name in ZOODLES_MESSAGES
        ),
    )
    for name in ZOODLES_MESSAGES:
        for hash_, hp in message_policies.items():
            fig(f"message_{name}_{hash_}_bytes", message_bytes(name, hp))
            fig(f"message_{name}_{hash_}_calls", study_calls(hp, name))
    fig("digest_bytes_blake3", digest_bytes(HashPolicy.BLAKE3))
    fig("digest_bytes_384", digest_bytes(LEVEL3_BLAKE2B))
    guard(
        "messages_calls",
        "each of Zoodles's hashed messages is one call of BLAKE2b-384; under BLAKE3 and under SHA3-384 each is one call but a note's commitment, which is two",
        all(study_calls(LEVEL3_BLAKE2B, name) == 1 for name in ZOODLES_MESSAGES)
        and all(
            study_calls(hp, name) == (2 if name == "note" else 1)
            for hp in (HashPolicy.BLAKE3, LEVEL3_SHA3_384)
            for name in ZOODLES_MESSAGES
        ),
    )
    fig("blake2b_block_bytes", BLAKE2B_BLOCK)
    fig("blake2b_state_bits", BLAKE2B_STATE_BITS)
    fig("level3_rank_sum_own", MODULE_RANK_SUMS_170[RankMapping.OWN])
    g147 = pick(Family.AKITA_FP64, step_rank=16, zk=True, hashes=HashPolicy.BLAKE3)
    g170 = pick(Family.AKITA_FP64, step_rank=16, zk=True, floor=LEVEL3_FLOOR, hashes=LEVEL3_BLAKE2B)
    fig("level3_fp64_16_circuits", g170["circuits"])
    fig("fp64_16_zk_circuits", g147["circuits"])
    # An Akita configuration's step is its circuits of 2^(step rank) gates each, given as a length.
    fig("level3_fp64_16_step", tex_step(step_text(g170["circuits"] * 2**16)))
    fig("fp64_16_zk_step", tex_step(step_text(g147["circuits"] * 2**16)))
    fig(
        "level3_fp64_16_accumulation_x",
        sig(g170["accumulation_prover"] / g147["accumulation_prover"]),
    )
    fig("level3_fp64_16_bytes_pct", round(100 * (g170["bytes"] / g147["bytes"] - 1)))

    # Kishu at each setting's shortest step: its merge's digits, the commitments of that
    # merge, and its proof.
    def kishu_shortest(**where):
        configurations = shown(
            Family.KISHU_FP64_CONVENTIONAL,
            zk=True,
            route=KishuMulRoute.LIMBS,
            check="sumcheck",
            **where,
        )
        return min(configurations, key=lambda p: p["step_rank"])

    k147 = kishu_shortest(hashes=HashPolicy.BLAKE3)
    k170 = kishu_shortest(floor=LEVEL3_FLOOR, hashes=LEVEL3_BLAKE2B)
    k170_blake2s = kishu_shortest(floor=LEVEL3_FLOOR, hashes=LEVEL3_BLAKE2S)
    k170_sha3_384 = kishu_shortest(floor=LEVEL3_FLOOR, hashes=LEVEL3_SHA3_384)
    for name, configuration in (
        ("kishu", k147),
        ("level3_kishu", k170),
        ("level3_blake2s_kishu", k170_blake2s),
        ("level3_sha3_384_kishu", k170_sha3_384),
    ):
        fig(f"{name}_shortest_step", tex_step(step_rank_text(configuration)))
        fig(f"{name}_merge_digits_m", sig(configuration["gates"] / 1e6, 2))
    fig("level3_kishu_prover_x", sig(k170["prover"] / k147["prover"]))
    fig(
        "level3_blake2s_kishu_prover_pct",
        round(100 * (1 - k170_blake2s["prover"] / k170["prover"])),
    )
    fig("level3_kishu_bytes_pct", round(100 * (k170["bytes"] / k147["bytes"] - 1)))
    fig("level3_sha3_384_kishu_prover_x", sig(k170_sha3_384["prover"] / k170["prover"]))
    guard(
        "level3_sha3_384_kishu_dearer",
        "at the 170-bit floor Kishu's merge, its commitments, and its shortest step are less with BLAKE2s than with BLAKE2b-384, and greater with SHA3-384",
        all(k170_blake2s[k] < k170[k] < k170_sha3_384[k] for k in ("gates", "prover", "step_rank")),
    )
    guard(
        "level3_lattice_configurations_dearer",
        "at the 170-bit floor Akita over its 64-bit field takes a longer step, more accumulation prover, and more bytes than at 147 bits, and Kishu's merge is more digits, with more commitment work and more bytes",
        all(g170[k] > g147[k] for k in ("circuits", "accumulation_prover", "bytes"))
        and all(k170[k] > k147[k] for k in ("gates", "prover", "bytes")),
    )
    lattice_variants = (
        LatticeVariant.FP128,
        LatticeVariant.FP64,
        LatticeVariant.PASTA_Q64,
        LatticeVariant.PASTA_SIS,
        LatticeVariant.PASTA,
    )
    sha3_384_circuits = {
        step_rank: [
            akita_circuits(v, STAGES + 1, step_rank, True, LEVEL3_SHA3_384)
            for v in lattice_variants
        ]
        for step_rank in STEP_RANKS
    }
    # The least step in which each variant's merge fits with a SHA3-384 transcript: over the
    # step ranks where its circuit count converges, the fewest gates, circuits of 2^(step rank) each.
    sha3_384_steps = [
        min(
            sha3_384_circuits[step_rank][i] * 2**step_rank
            for step_rank in STEP_RANKS
            if sha3_384_circuits[step_rank][i] is not None
        )
        for i in range(len(lattice_variants))
    ]
    fig("level3_sha3_384_akita_step_min", tex_step(step_text(min(sha3_384_steps))))
    fig("level3_sha3_384_akita_step_max", tex_step(step_text(max(sha3_384_steps))))
    w147 = arc_circuits(
        HashVariant.WHIR, "1/8", 16, DEFAULT_FLOOR, GRIND_DEFAULT, HashPolicy.BLAKE3
    )
    w170 = arc_circuits(HashVariant.WHIR, "1/8", 16, LEVEL3_FLOOR, GRIND_DEFAULT, LEVEL3_BLAKE2B)
    fig("whir_16_blake3_circuits", fmt(w147))
    fig("level3_whir_16_circuits", fmt(w170))
    fig("level3_whir_circuits_x", sig(w170 / w147))
    fig(
        "keccak_over_blake3_gates",
        sig(HASH_UNITS[ApplicationHash.KECCAK][HashUnit.GATES] / BLAKE3_GATES),
    )
    f2_147 = f2_merge("1/8", DEFAULT_FLOOR, GRIND_DEFAULT, 256)[1]
    f2_170 = f2_merge("1/8", LEVEL3_FLOOR, GRIND_DEFAULT, 256, block=KECCAK_FLOCK_BLOCK)[1]
    fig("level3_f2_merge_mbits", mil(f2_170))
    fig("f2_256_merge_mbits", mil(f2_147))
    fig("level3_f2_merge_x", sig(f2_170 / f2_147))
    guard(
        "level3_hash_based_impractical",
        "at the 170-bit floor WHIR over Pasta with BLAKE2b-384 trees would need over four times the circuits at step rank 16, and the binary-field family's merge with SHA3-384 would be over four times the bits",
        w170 > 4 * w147 and f2_170 > 4 * f2_147,
    )
    fig("whir_hashes_147_pct", round(100 * (WHIR_HASHES_SCALE[147] - 1)))
    fig("arc_floor_pct", ARC_FLOOR_PCT)
    # The width shrink by ring-dimension group, across the moduli; the medians of 30 and more are
    # the few cells at the largest dimensions, reported apart.
    GROUPS = {"small": (8, 16, 32), "64": (64,), "mid": (128, 256), "large": (512, 1024, 2048)}
    outliers = []
    for group, ds in GROUPS.items():
        meds = [
            m for shrink in WIDTH_SHRINK_147.values() for d, (m, _) in shrink.items() if d in ds
        ]
        typical = [m for m in meds if m < 30]
        outliers += [m for m in meds if m >= 30]
        fig(f"shrink_{group}_min", round(min(typical)))
        fig(f"shrink_{group}_max", round(max(typical)))
    fig("shrink_outlier", round(statistics.mean(outliers)))
    guard(
        "shrink_q32_least",
        "the 32-bit modulus shrinks least at every ring dimension from 64 up",
        all(
            WIDTH_SHRINK_147[Modulus.Q32][d][0]
            <= min(s[d][0] for s in WIDTH_SHRINK_147.values() if d in s)
            for d in (64, 128, 256, 512, 1024)
        ),
    )
    guard(
        "shrink_36fold_large_dims",
        "the 36-fold cells are at ring dimension 512 and above only",
        all(d >= 512 for s in WIDTH_SHRINK_147.values() for d, (m, _) in s.items() if m >= 30),
    )
    fig("rank_instances", MODULE_RANK_INSTANCES)
    # The cost models' bits at each floor's block size (the cost-model table).
    for floor in FLOORS:
        fig(f"block_{floor}", BLOCK_SIZES[floor])
        for model, exponent in CORE_SVP_EXPONENTS.items():
            fig(f"bits_{model}_{floor}", round(exponent * BLOCK_SIZES[floor]))
    guard(
        "floors_block_sizes",
        "each floor's block size, and the 170-bit floor's, gives its bits under quantum sieving",
        all(round(CORE_SVP_EXPONENTS["quantum"] * BLOCK_SIZES[f]) == f for f in FLOORS),
    )
    # ML-DSA's SIS instances by security level, as BKZ block sizes ([Dil21], the round-3
    # specification's table of parameters), for calibration.
    ML_DSA_SIS_BLOCKS = {2: 423, 3: 638, 5: 909}
    guard(
        "floors_between_mldsa_levels",
        "the block sizes of the 128-bit and 147-bit floors lie between those of ML-DSA's SIS instances at its levels 2 and 3, and the 170-bit floor's is just above that of level 3",
        LOWER_FLOORS == (128, 147)
        and FLOORS == (128, 147, 170)
        and all(ML_DSA_SIS_BLOCKS[2] < BLOCK_SIZES[f] < ML_DSA_SIS_BLOCKS[3] for f in LOWER_FLOORS)
        and ML_DSA_SIS_BLOCKS[3] < BLOCK_SIZES[LEVEL3_FLOOR] < 1.01 * ML_DSA_SIS_BLOCKS[3],
    )
    for m, (low, high, moves) in MODULE_RANK_SUMS_147.items():
        fig(f"rank_sum_{m.value}_128", low)
        fig(f"rank_sum_{m.value}_147", high)
        fig(f"rank_moves_{m.value}", moves)
        fig(f"rank_scale_{m.value}", f"{high / low:.2f}")

    # The WHIR-type configurations at rate 1/8 and step rank 13 (the hash-based families, ARC
    # against recursion, Hashes and Decider work paragraphs).
    WHIR_TYPES = (
        Family.WHIR_PASTA_ARC,
        Family.WHIR_GOLD_ARC,
        Family.WHIR_PASTA_GOLD_ARC,
        Family.PLONKY3_GOLD_ARC,
    )
    w13 = {
        (f, hp): pick(f, rate="1/8", step_rank=13, hashes=hp)
        for f in WHIR_TYPES
        for hp in QUOTED_HASH_POLICIES
    }
    whir8 = w13[(Family.WHIR_PASTA_ARC, HashPolicy.POSEIDON)]
    arc_pos = [
        p for f in WHIR_TYPES for p in shown(f, HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON)
    ]
    fig("whir_poseidon_kb_min", kb(min(p["bytes"] for p in arc_pos)))
    fig("whir_poseidon_kb_max", kb(max(p["bytes"] for p in arc_pos)))
    over_ped = sorted(p["prover"] / ch["prover"] for p in arc_pos)
    fig("whir_poseidon_over_pedersen_min", sig(over_ped[0]))
    fig("whir_poseidon_over_pedersen_max", sig(over_ped[-1]))
    fig("whir_poseidon_gates_min", mil(min(p["gates"] for p in arc_pos)))
    fig("whir_poseidon_gates_max", mil(max(p["gates"] for p in arc_pos)))
    over_akita = sorted(
        p["gates"] / a16[(LatticeVariant.FP128, HashPolicy.POSEIDON)]["gates"] for p in arc_pos
    )
    fig("whir_poseidon_over_akita_min", sig(over_akita[0]))
    fig("whir_poseidon_over_akita_max", sig(over_akita[-1]))
    log_elems = (
        13 + math.log2(whir8["circuits"]) + math.log2(HASH_VARIANTS[HashVariant.WHIR]["elems"])
    )
    fig(
        "whir13_standalone_kb",
        kb(whir_bytes(HashVariant.WHIR, "1/8", log_elems, whir8["grind_bits"])),
    )
    fig("whir13_kb", kb(whir8["bytes"]))
    whir32 = pick(Family.WHIR_PASTA_ARC, rate="1/32", step_rank=13, hashes=HashPolicy.POSEIDON)
    fig("whir13_1_32_kb", kb(whir32["bytes"]))
    fig("whir32_over_8_prover", sig(whir32["prover"] / whir8["prover"]))
    guard(
        "whir_rate32_third_off",
        "rate 1/32 takes about a third off WHIR's proof and merge against rate 1/8",
        0.6 <= whir32["bytes"] / whir8["bytes"] <= 0.75
        and 0.6 <= whir32["gates"] / whir8["gates"] <= 0.75,
    )
    gold8 = w13[(Family.WHIR_GOLD_ARC, HashPolicy.POSEIDON)]
    fig("whir_gold_prover_cut", sig(whir8["prover"] / gold8["prover"], 1))
    guard(
        "whir_gold_sixth_off",
        "Goldilocks cuts WHIR's proof by about a sixth and grows its merge",
        0.78 <= gold8["bytes"] / whir8["bytes"] <= 0.9 and gold8["gates"] > whir8["gates"],
    )
    rec8 = pick(Family.WHIR_PASTA_REC, rate="1/8", step_rank=13, hashes=HashPolicy.POSEIDON)
    fig("whir_rec13_kb", kb(rec8["bytes"]))
    guard(
        "rec_proofs_half_arc",
        "the recursive configurations' proofs are a little over half the ARC configurations'",
        0.5 < rec8["bytes"] / whir8["bytes"] < 0.62,
    )
    fig("arc_openings_1_8", round(arc_openings("1/8", 128, 0)))
    # The frontier page's own ARC comparisons run at its default floor.
    fig("arc_openings_1_8_default", round(arc_openings("1/8", DEFAULT_FLOOR, 0)))
    for rate in ("1/2", "1/4"):
        fig(f"arc_openings_{rate.replace('/', '_')}", round(arc_openings(rate, 128, 0)))
    guard(
        "whir_rec_wash_rate8",
        "WHIR's recursion is about a wash on the prover at rate 1/8, and its merge about two fifths larger",
        0.9 <= rec8["prover"] / whir8["prover"] <= 1.15
        and 1.3 <= rec8["gates"] / whir8["gates"] <= 1.5,
    )
    rec2, arc2 = (
        pick(Family.WHIR_PASTA_REC, rate="1/2", step_rank=13, hashes=HashPolicy.POSEIDON),
        pick(Family.WHIR_PASTA_ARC, rate="1/2", step_rank=13, hashes=HashPolicy.POSEIDON),
    )
    guard(
        "whir_rec_rate2_saves",
        "at rate 1/2 recursion saves about a third of WHIR's prover and a twentieth of its merge",
        0.6 <= rec2["prover"] / arc2["prover"] <= 0.72
        and 0.9 <= rec2["gates"] / arc2["gates"] <= 0.98,
    )
    ALL_MEASURES = (
        "bytes",
        "prover",
        "accumulation_prover",
        "accumulation",
        "gates",
        "verify",
        "memory",
    )

    def dominated(p, qs):
        return any(
            all(q[m] <= p[m] for m in ALL_MEASURES) and any(q[m] < p[m] for m in ALL_MEASURES)
            for q in qs
        )

    guard(
        "poseidon_rate2_rec_dominates",
        "with Poseidon trees every rate-1/2 ARC configuration of WHIR over Pasta, WHIR over Goldilocks and the limb hybrid is dominated on every measure by a recursive configuration of its family",
        all(
            dominated(
                a, shown(recursive_family(f), HashPolicy.POSEIDON, hashes=HashPolicy.POSEIDON)
            )
            for f in (Family.WHIR_PASTA_ARC, Family.WHIR_GOLD_ARC, Family.WHIR_PASTA_GOLD_ARC)
            for a in shown(f, HashPolicy.POSEIDON, rate="1/2", hashes=HashPolicy.POSEIDON)
        ),
    )
    guard(
        "blake3_no_rec_dominance",
        "under BLAKE3 trees no ARC configuration is dominated by its family's recursive configuration, nor the 𝔽₂ family's or BitZ's under either hash",
        not any(
            dominated(a, shown(recursive_family(f), HashPolicy.POSEIDON, hashes=HashPolicy.BLAKE3))
            for f in WHIR_TYPES
            for a in shown(f, HashPolicy.POSEIDON, hashes=HashPolicy.BLAKE3)
        )
        and not any(
            dominated(a, shown(recursive_family(f), HashPolicy.POSEIDON))
            for f in (Family.FLOCK_ARC, Family.BITZ_ARC)
            for a in shown(f, HashPolicy.POSEIDON)
        ),
    )
    fri_rec8 = pick(Family.PLONKY3_GOLD_REC, rate="1/8", step_rank=13, hashes=HashPolicy.POSEIDON)
    guard(
        "fri_rec_twice_arc",
        "FRI's recursion costs about twice ARC",
        1.7
        <= fri_rec8["prover"] / w13[(Family.PLONKY3_GOLD_ARC, HashPolicy.POSEIDON)]["prover"]
        <= 2.4,
    )
    for hp in QUOTED_HASH_POLICIES:
        fig(f"whir13_{hp.value}_gates", mil(w13[(Family.WHIR_PASTA_ARC, hp)]["gates"]))
        fig(f"whir13_{hp.value}_circuits", fmt(w13[(Family.WHIR_PASTA_ARC, hp)]["circuits"]))
    g_ratio = sorted(
        w13[(f, HashPolicy.BLAKE3)]["gates"] / w13[(f, HashPolicy.POSEIDON)]["gates"]
        for f in WHIR_TYPES
    )
    fig("whir13_blake3_gates_ratio_min", sig(g_ratio[0]))
    fig("whir13_blake3_gates_ratio_max", sig(g_ratio[-1]))
    p_ratio = sorted(
        w13[(f, HashPolicy.BLAKE3)]["prover"] / w13[(f, HashPolicy.POSEIDON)]["prover"]
        for f in (Family.WHIR_PASTA_ARC, Family.WHIR_GOLD_ARC, Family.PLONKY3_GOLD_ARC)
    )
    fig("whir13_blake3_prover_ratio_min", sig(p_ratio[0]))
    fig("whir13_blake3_prover_ratio_max", sig(p_ratio[-1]))
    fig(
        "hybrid13_blake3_prover_cut",
        sig(
            w13[(Family.WHIR_PASTA_GOLD_ARC, HashPolicy.POSEIDON)]["prover"]
            / w13[(Family.WHIR_PASTA_GOLD_ARC, HashPolicy.BLAKE3)]["prover"]
        ),
    )
    v_ratio = sorted(
        w13[(f, HashPolicy.POSEIDON)]["verify"] / w13[(f, HashPolicy.BLAKE3)]["verify"]
        for f in WHIR_TYPES
    )
    fig("whir13_blake3_verify_cut_min", sig(v_ratio[0]))
    fig("whir13_blake3_verify_cut_max", sig(v_ratio[-1]))
    guard(
        "blake3_whir_proofs_deciders",
        "with BLAKE3 trees the WHIR-type proofs grow by about a sixth, and the deciders take a few milliseconds",
        all(
            1.1
            <= w13[(f, HashPolicy.BLAKE3)]["bytes"] / w13[(f, HashPolicy.POSEIDON)]["bytes"]
            <= 1.25
            and w13[(f, HashPolicy.BLAKE3)]["verify"] / WORD_MULTS_PER_MS < 3
            for f in WHIR_TYPES
        ),
    )
    guard(
        "blake3_whir_grind_24",
        "with BLAKE3 trees the WHIR-type configurations take 24 bits of grinding at rate 1/8 and step rank 13",
        all(w13[(f, HashPolicy.BLAKE3)]["grind_bits"] == 24 for f in WHIR_TYPES),
    )
    for f in (
        Family.WHIR_PASTA_ARC,
        Family.WHIR_GOLD_ARC,
        Family.WHIR_PASTA_REC,
        Family.WHIR_GOLD_REC,
    ):
        fig(
            f"{f.value}13_poseidon_decider_ms",
            sig(
                pick(f, rate="1/8", step_rank=13, hashes=HashPolicy.POSEIDON)["verify"]
                / WORD_MULTS_PER_MS,
                3,
            ),
        )
    guard(
        "blake3_whir_deciders_ms",
        "the WHIR-type deciders take about a millisecond with BLAKE3 trees",
        all(
            0.5
            <= pick(f, rate="1/8", step_rank=13, hashes=HashPolicy.BLAKE3)["verify"]
            / WORD_MULTS_PER_MS
            <= 2
            for f in WHIR_TYPES + (Family.WHIR_PASTA_REC, Family.WHIR_GOLD_REC)
        ),
    )
    log_len = 13 + math.log2(whir8["circuits"])
    fig(
        "whir_per_coeff_poseidon",
        sig(arc_per_coefficient(HashVariant.WHIR, "1/8", log_len, HashPolicy.POSEIDON)),
    )
    guard(
        "whir_blake3_prover_per_coeff",
        "WHIR's prover with BLAKE3 trees is a few thousand word multiplications per coefficient",
        1000
        < arc_per_coefficient(
            HashVariant.WHIR,
            "1/8",
            13 + math.log2(w13[(Family.WHIR_PASTA_ARC, HashPolicy.BLAKE3)]["circuits"]),
            HashPolicy.BLAKE3,
        )
        < 10000,
    )
    for g in (0, 16, 20, 24):
        fig(f"whir_meas_1_8_g{g}_kb", kb(WHIR_MEAS[(WhirField.FIELD256, g, "1/8")][17]["bytes"]))
        fig(f"whir_meas_1_32_g{g}_kb", kb(WHIR_MEAS[(WhirField.FIELD256, g, "1/32")][17]["bytes"]))
    for rate in ("1/2", "1/4", "1/8"):
        m = WHIR_MEAS[(WhirField.FIELD256, 20, rate)][17]
        fig(f"whir_sweep_{rate.replace('/', '_')}_kb", kb(m["bytes"]))
        fig(f"whir_sweep_{rate.replace('/', '_')}_khashes", sig(m["hashes"] / 1000) + "k")
    for g in (17, 20):
        fig(
            f"grind_{g}_pct",
            sig(
                100
                * grind_prover(hv(HashVariant.WHIR, HashPolicy.POSEIDON)["native"], g)
                / whir8["prover"],
                1,
            ),
        )
    whir_rates = [
        pick(Family.WHIR_PASTA_ARC, rate=r, step_rank=13, hashes=HashPolicy.POSEIDON)
        for r in ("1/2", "1/4", "1/8")
    ]
    fig("whir13_rates_gates_min", mil(min(p["gates"] for p in whir_rates)))
    fig("whir13_rates_gates_max", mil(max(p["gates"] for p in whir_rates)))
    fig(
        "whir13_over_akita_poseidon",
        sig(
            min(p["gates"] for p in whir_rates)
            / a16[(LatticeVariant.FP128, HashPolicy.POSEIDON)]["gates"],
            1,
        ),
    )
    fig("whir13_over_today_min", sig(min(p["gates"] for p in whir_rates) / ch["gates"], 1))
    fig("whir13_over_today_max", sig(max(p["gates"] for p in whir_rates) / ch["gates"], 1))
    gold_rates = [
        pick(Family.WHIR_GOLD_ARC, rate=r, step_rank=13, hashes=HashPolicy.POSEIDON)
        for r in ("1/2", "1/4", "1/8")
    ]
    fig("whir_gold13_kb_min", kb(min(p["bytes"] for p in gold_rates)))
    fig("whir_gold13_kb_max", kb(max(p["bytes"] for p in gold_rates)))

    # The 𝔽₂ family (the binary-field paragraph and the Hashes paragraph).
    f192 = {p["rate"]: p for p in shown(Family.FLOCK_ARC, field=192, zkv=None)}
    f8 = f192["1/8"]
    fig("f2_gates_min", mil(min(p["gates"] for p in f192.values())))
    fig("f2_gates_max", mil(max(p["gates"] for p in f192.values())))
    hashes_8, ands_8 = f2_merge("1/8", DEFAULT_FLOOR, GRIND_DEFAULT, 128)
    f2_piop_mults = f2_piop_verifier_mults(math.log2(ands_8))
    f2_piop_ands = 2 * f2_piop_mults * CLMUL_ANDS[128]
    fig("f2_piop_mults", fmt(round(f2_piop_mults, -1)))
    fig("f2_piop_mands", sig(f2_piop_ands / 1e6, 2))
    fig("f2_piop_pct", sig(100 * f2_piop_ands / ands_8, 2))
    guard(
        "f2_piop_verifier_small",
        "the F2 family's PIOP verifiers are under a fifth of its merge at every rate",
        all(
            2 * f2_piop_verifier_mults(math.log2(a)) * CLMUL_ANDS[128] < a / 5
            for a in (f2_merge(r, DEFAULT_FLOOR, GRIND_DEFAULT, 128)[1] for r in RATES)
        ),
    )
    bitz17 = bitz_point("arc", "1/8", 17, DEFAULT_FLOOR)
    bitz_bits = 2**17 + bitz17["gates"]
    bitz_piop_mults = bitz_piop_verifier_mults(math.log2(bitz_bits))
    bitz_piop_bits = 2 * bitz_piop_mults * BITZ_FIELD_BITS
    fig("bitz_piop_mults", fmt(round(bitz_piop_mults, -2)))
    fig("bitz_piop_kbits", fmt(round(bitz_piop_bits / 1000)))
    fig("bitz_piop_pct", sig(100 * bitz_piop_bits / bitz17["gates"], 2))
    guard(
        "bitz_piop_verifier_small",
        "BitZ's PIOP and GKR verifiers are under two percent of its merge",
        bitz_piop_bits < bitz17["gates"] / 50,
    )
    fig("f2_rate_highest", min(f192, key=lambda r: int(r.split("/")[1])))
    fig("f2_rate_lowest", max(f192, key=lambda r: int(r.split("/")[1])))
    for fld in (192, 191, 256):
        fig(
            f"f2_1_8_{fld}_kb", kb(pick(Family.FLOCK_ARC, rate="1/8", field=fld, zkv=None)["bytes"])
        )
    # The three designs at the rate-1/8 merge: the list and the queries of each configuration's
    # proof at the configuration's own grinding, and the smaller fields' bytes against the 256-bit
    # design's.
    designs = {}
    for fld in (256, 192, 191):
        configuration = pick(Family.FLOCK_ARC, rate="1/8", field=fld, zkv=None)
        proof = frib_proof(
            configuration["gates"],
            "1/8",
            DEFAULT_FLOOR,
            configuration["grind_bits"],
            fld,
            ARC_DECIDER_TREES,
        )
        designs[fld] = (configuration["bytes"], proof["lb"], proof["queries"])
        fig(f"f2_1_8_{fld}_list_bits", proof["lb"])
        fig(f"f2_1_8_{fld}_queries", proof["queries"])
    for fld in (192, 191):
        fig(f"f2_1_8_{fld}_bytes_less_pct", sig(100 * (1 - designs[fld][0] / designs[256][0]), 1))
    guard(
        "f2_smaller_fields_smaller_proofs",
        "at rate 1/8 the 192- and 191-bit designs have a smaller list than the 256-bit one, no fewer queries, and a smaller proof",
        all(
            designs[fld][0] < designs[256][0]
            and designs[fld][1] < designs[256][1]
            and designs[fld][2] >= designs[256][2]
            for fld in (192, 191)
        ),
    )
    fig("f2_192_1_64_prover", f"{sig(f192['1/64']['prover'] / 1e9)}\u00a0billion")
    # WHIR over Goldilocks under BEEP: the quadratic extension against the cubic one, at the
    # 128-bit floor and step rank 13.
    wg = {
        (q["rate"], q.get("profile")): q
        for q in shown(Family.WHIR_GOLD_ARC, floor=BEEP_FLOOR, step_rank=13)
    }
    wg_less = [100 * (1 - wg[(r, "beep")]["bytes"] / wg[(r, None)]["bytes"]) for r in RATES]
    wg_memory = [100 * (1 - wg[(r, "beep")]["memory"] / wg[(r, None)]["memory"]) for r in RATES]
    fig("whir_beep_less_pct_min", sig(min(wg_less), 2))
    fig("whir_beep_less_pct_max", sig(max(wg_less), 2))
    fig("whir_beep_memory_less_pct", sig(min(wg_memory), 2))
    fig("whir_beep_1_8_kb", kb(wg[("1/8", "beep")]["bytes"]))
    fig("whir_cubic_low_1_8_kb", kb(wg[("1/8", None)]["bytes"]))
    guard(
        "whir_beep_smaller_same_prover",
        "at the 128-bit floor WHIR over Goldilocks's quadratic extension under BEEP has a smaller proof and accumulator than over the cubic extension at every rate, with the same merge and merge prover",
        min(wg_less) > 0
        and min(wg_memory) > 0
        and all(wg[(r, "beep")][k] == wg[(r, None)][k] for r in RATES for k in ("prover", "gates")),
    )
    # The design under BEEP, against the 192-bit design, both at the 128-bit floor.
    beep_floor = F2_DESIGNS[128]["floors"][0]
    f128 = {p["rate"]: p for p in shown(Family.FLOCK_ARC, floor=beep_floor, field=128, zkv=None)}
    f192_low = {
        p["rate"]: p for p in shown(Family.FLOCK_ARC, floor=beep_floor, field=192, zkv=None)
    }
    for rate in ("1/8", "1/64"):
        tag = rate.replace("/", "_")
        fig(f"f2_beep_{tag}_kb", kb(f128[rate]["bytes"]))
        fig(f"f2_192_low_{tag}_kb", kb(f192_low[rate]["bytes"]))
    bytes_less = [100 * (1 - f128[r]["bytes"] / f192_low[r]["bytes"]) for r in RATES]
    prover_less = [100 * (1 - f128[r]["prover"] / f192_low[r]["prover"]) for r in RATES]
    fig("f2_beep_less_pct_min", sig(min(bytes_less), 1))
    fig("f2_beep_less_pct_max", sig(max(bytes_less), 1))
    fig("f2_beep_prover_less_pct_min", sig(min(prover_less), 2))
    fig("f2_beep_prover_less_pct_max", sig(max(prover_less), 2))
    fig("f2_beep_list_bits", tex_pow2(F2_BEEP_LIST_BITS))
    fig("f2_beep_samples", F2_DESIGNS[128]["beep"])
    guard(
        "f2_beep_smaller_cheaper",
        "at the 128-bit floor the binary-field design under BEEP has a smaller proof and a cheaper merge prover than the 192-bit design at every rate",
        min(bytes_less) > 0 and min(prover_less) > 0,
    )
    f256 = {p["rate"]: p for p in shown(Family.FLOCK_ARC, field=256, zkv=None)}
    f191 = {p["rate"]: p for p in shown(Family.FLOCK_ARC, field=191, zkv=None)}
    r256 = [f256[r]["prover"] / f192[r]["prover"] for r in f192 if r in f256]
    fig("f2_256_more_pct_max", sig(100 * (max(r256) - 1), 1))
    guard(
        "f2_256_prover_not_less",
        "the 256-bit design's prover is never less than the 192-bit one's by more than a percent",
        min(r256) >= 0.99,
    )
    pct191 = sorted(100 * (f191[r]["prover"] / f192[r]["prover"] - 1) for r in f192 if r in f191)
    fig("f2_191_less_pct", sig(-pct191[0], 1))
    fig("f2_191_more_pct", sig(pct191[-1], 1))
    guard(
        "f2_191_prover_rates",
        "the 191-bit design's prover is less than the 192-bit one's at the highest rate and more at the lowest",
        f191["1/2"]["prover"] < f192["1/2"]["prover"]
        and f191["1/64"]["prover"] > f192["1/64"]["prover"],
    )
    fig("f2_decider_ms_min", sig(min(p["verify"] for p in f192.values()) / WORD_MULTS_PER_MS, 3))
    fig("f2_decider_ms_max", sig(max(p["verify"] for p in f192.values()) / WORD_MULTS_PER_MS, 3))
    fig("f2_192_kb_min", kb(min(p["bytes"] for p in f192.values())))
    fig("f2_192_kb_max", kb(max(p["bytes"] for p in f192.values())))
    frec = {p["rate"]: p for p in shown(Family.FLOCK_REC, field=192, zkv=None)}
    fig("f2_rec_192_kb_min", kb(min(p["bytes"] for p in frec.values())))
    fig("f2_rec_192_kb_max", kb(max(p["bytes"] for p in frec.values())))
    f_least = min(f192.values(), key=lambda p: p["prover"])
    fig("f2_192_prover_least", mil(f_least["prover"]))
    guard(
        "f2_prover_least_rate_4",
        "the 𝔽₂ family's prover is least at rate 1/4",
        f_least["rate"] == "1/4",
    )
    fig("f2_1_8_over_least_pct", round(100 * (f192["1/8"]["prover"] / f_least["prover"] - 1)))
    below = [f192[r]["prover"] for r in RATES if int(r.split("/")[1]) >= 4]
    guard(
        "f2_prover_grows_below_quarter",
        "the 𝔽₂ family's prover grows with each halving of the rate from 1/4",
        len(below) >= 2 and all(a < b for a, b in zip(below, below[1:])),
    )
    # The constants that the 𝔽₂ family's paragraphs quote.
    fig("flock_block_log", f"$2^{{{round(math.log2(BLAKE3_ANDS_PADDED))}}}$")
    fig("flock_block_bits", fmt(BLAKE3_ANDS_PADDED))
    fig("blake3_ands", fmt(BLAKE3_ANDS))
    # The estimates of a BLAKE2s compression for the families other than Kishu.
    fig("blake2s_gates", fmt(BLAKE2S_GATES))
    fig("blake2s_native", fmt(round(BLAKE2S_NATIVE)))
    fig("blake2s_ands", fmt(BLAKE2S_ANDS))
    fig("blake2s_flock_bits", fmt(int(round(BLAKE2S_FLOCK_BITS, -2))))
    fig("flock_blake3_per_second", fmt(BLAKE3_PER_SECOND))
    fig("flock_witness_pct", sig(100 * FLOCK_PIOP_SHARE[0], 2))
    fig("flock_check_pct", sig(100 * FLOCK_PIOP_SHARE[1], 2))
    for bits_ in (128, 192, 256, 191):
        fig(f"clmuls_{bits_}", CLMULS[bits_])
    fig("frib_commit_ms", FRIB_MEASURED_MS[0])
    fig("frib_open_ms", FRIB_MEASURED_MS[1])
    fig("f2_scale_commit", sig(F2_SCALE[0], 2))
    fig("f2_scale_open", sig(F2_SCALE[1], 2))
    fig(
        "f2_flock_pipeline_m",
        mil(f8["gates"] / BLAKE3_ANDS_PADDED * WORD_MULTS_PER_SECOND / BLAKE3_PER_SECOND),
    )
    fig(
        "f2_over_gold_poseidon",
        sig(f_least["prover"] / a16[(LatticeVariant.FP64, HashPolicy.POSEIDON)]["prover"], 1),
    )
    fig(
        "f2_over_gold_blake3",
        sig(f_least["prover"] / a16[(LatticeVariant.FP64, HashPolicy.BLAKE3)]["prover"]),
    )
    guard(
        "f2_prover_more_than_gold_blake3",
        "the 𝔽₂ family's least prover is more than Akita over its 64-bit field's with BLAKE3, and less than three times it",
        1 < f_least["prover"] / a16[(LatticeVariant.FP64, HashPolicy.BLAKE3)]["prover"] < 3,
    )
    fig("f2_1_8_prover", sci(f8["prover"]))
    fig("f2_1_8_kb", kb(f8["bytes"]))
    fig("f2_1_8_gates", mil(f8["gates"]))
    fig("fp64_16_blake3_kb", kb(a16[(LatticeVariant.FP64, HashPolicy.BLAKE3)]["bytes"]))
    fig(
        "fp64_16_poseidon_kb",
        kb(a16[(LatticeVariant.FP64, HashPolicy.POSEIDON)]["bytes"]),
    )
    guard(
        "gold_poseidon_dominates_f2_rate8",
        "Akita over its 64-bit field with Poseidon dominates the 𝔽₂ family's rate-1/8 configuration on bytes and prover",
        a16[(LatticeVariant.FP64, HashPolicy.POSEIDON)]["bytes"] < f8["bytes"]
        and a16[(LatticeVariant.FP64, HashPolicy.POSEIDON)]["prover"] < f8["prover"],
    )
    frec8 = {
        fld: pick(Family.FLOCK_REC, rate="1/8", field=fld, zkv=None) for fld in (192, 191, 256)
    }
    for fld, p in frec8.items():
        fig(f"f2_rec_1_8_{fld}_bits", mil(p["gates"]))
        fig(f"f2_pack_{fld}", F2_DESIGNS[fld]["pack"])
    by_pack = sorted(frec8, key=lambda fld: F2_DESIGNS[fld]["pack"])
    guard(
        "f2_rec_merge_grows_with_packing",
        "the 𝔽₂ family's recursion merge at rate 1/8 is larger the greater the design's packing degree, which the ring-switching verifier's multiplications are proportional to",
        all(frec8[a]["gates"] < frec8[b]["gates"] for a, b in zip(by_pack, by_pack[1:])),
    )
    rr = sorted(p["prover"] / f8["prover"] for p in frec8.values())
    fig("f2_rec_over_arc_prover_min", sig(rr[0]))
    fig("f2_rec_over_arc_prover_max", sig(rr[-1]))
    fig("f2_rec_1_8_192_kb", kb(frec8[192]["bytes"]))
    guard(
        "f2_rec_proof_quarter_smaller",
        "the 𝔽₂ family's recursive proof is about a quarter smaller than its ARC one at rate 1/8",
        0.68 <= frec8[192]["bytes"] / f8["bytes"] <= 0.8,
    )
    fm = pick(Family.FLOCK_ARC, rate="1/8", field=192, zkv="mask", zk=True)
    fz = pick(Family.FLOCK_ARC, rate="1/8", field=192, zkv="zook", zk=True)
    fig("f2_mask_more_kb", kb(fm["bytes"] - f8["bytes"]))
    fig("f2_mask_kb", kb(fm["bytes"]))
    fig("f2_zook_more_kb", kb(fz["bytes"] - f8["bytes"]))
    guard(
        "f2_mask_fold_shares",
        "the batched mask costs two thirds of the configuration's prover in the fold, and the Zook-style masks about a hundredth",
        0.55 <= fm["fold"] / f8["prover"] <= 0.8 and fz["fold"] / f8["prover"] < 0.03,
    )

    # BitZ (the BitZ paragraph, ARC against recursion, zero knowledge) and Kishu (its paragraph).
    b13 = pick(Family.BITZ_ARC, step_rank=13, rate="1/8")
    fig("bitz13_kb", kb(b13["bytes"]))
    fig("bitz13_prover", sci(b13["prover"]))
    fig("bitz13_merge_bits", millions(b13["gates"]))
    fig("bitz13_merge_bits_m", mil(b13["gates"]))
    fig("bitz13_decider_ms", sig(b13["verify"] / WORD_MULTS_PER_MS, 3))
    HASH_FAMILIES = (
        Family.WHIR_PASTA_ARC,
        Family.WHIR_GOLD_ARC,
        Family.WHIR_PASTA_GOLD_ARC,
        Family.PLONKY3_GOLD_ARC,
        Family.FLOCK_ARC,
        Family.BITZ_ARC,
        Family.WHIR_PASTA_REC,
        Family.WHIR_GOLD_REC,
        Family.WHIR_PASTA_GOLD_REC,
        Family.PLONKY3_GOLD_REC,
        Family.FLOCK_REC,
        Family.BITZ_REC,
    )
    guard(
        "bitz_unbeaten_among_hash_pasta",
        "no other hash-based family's configuration that serves a Pasta application has both a smaller proof and a cheaper prover than BitZ at step rank 13, rate 1/8",
        not any(
            q["pasta"] and q["bytes"] <= b13["bytes"] and q["prover"] <= b13["prover"]
            for f in HASH_FAMILIES
            if f != Family.BITZ_ARC
            for q in shown(f, HashPolicy.POSEIDON)
        ),
    )
    fig("frontier_tolerance_pct", round(100 * FRONTIER_TOLERANCE))
    fig("bitz_piop_prover_factor", BITZ_PIOP["prover"])
    fig("bitz_piop_verify_ms", sig(BITZ_PIOP["verify_ms"], 3))
    fig("bitz_piop_kb", kb(BITZ_PIOP["bytes"]))
    # BitZ's measurements at 2^25 bits and 128 bits of security (BITZ_MEASURED).
    udr25 = {r: BITZ_MEASURED["udr"][r][25] for r in BITZ_MEASURED["udr"]}
    beep25 = {r: BITZ_MEASURED["beep"][r][25] for r in BITZ_MEASURED["beep"]}
    fig("bitz_rate_1_8_lig", sig(udr25[3][5] / udr25[1][5], 2))
    fig("bitz_25_rate_penalty", sig((udr25[3][0] + udr25[3][1]) / (udr25[1][0] + udr25[1][1]), 3))
    fig("bitz_prover_25_ms", sig(udr25[1][0] + udr25[1][1], 3))
    fig("bitz_gkr_25_ms", sig(udr25[1][2]))
    fig("bitz_25_verify_ms", sig(udr25[1][3], 3))
    fig("bitz_gkr_share_pct", round(100 * udr25[1][2] / (udr25[1][0] + udr25[1][1])))
    for r in udr25:
        fig(f"bitz_commit_25_r{r}_ms", sig(udr25[r][0], 3))
    fig("bitz_commit_25_r6_ms", sig(beep25[6][0], 3))
    shares = {r: [v[2] / (v[0] + v[1]) for v in BITZ_MEASURED["udr"][r].values()] for r in udr25}
    guard(
        "bitz_gkr_four_fifths",
        "the grand-product GKR is about four fifths of BitZ's prover at rate 1/2, and a smaller share at rate 1/8",
        all(0.72 <= s <= 0.84 for s in shares[1]) and max(shares[3]) < min(shares[1]),
    )
    # The stand-alone proofs at 2^25 bits, by regime and rate, and BEEP's samples.
    for r in udr25:
        fig(f"bitz_udr_25_r{r}_kb", kb(udr25[r][4] + udr25[r][5]))
    deep_bytes = bitz_beep_overhead(25, 1)[0]
    for r in beep25:
        fig(f"bitz_beep_25_r{r}_kb", kb(beep25[r][4] + beep25[r][5] + deep_bytes))
    fig("bitz_beep_folds", sum(k for _, k, _ in bitz_levels("beep", 25, 1)))
    fig("bitz_beep_samples", BEEP_SAMPLES)
    fig("bitz_beep_deep_kb", kb(deep_bytes))
    fig("bitz_udr_queries_25", bitz_queries("udr", 25, 3, BITZ_MEASURED_FLOOR))
    # The constants and the shapes that the BitZ section's sentences state.
    fig("bitz_gate_value_bits", BITZ_GATE_BITS // 2)
    sizes = sorted(BITZ_MEASURED["udr"][3])
    fig("bitz_measured_log_min", f"$2^{{{sizes[0]}}}$")
    fig("bitz_measured_log_max", f"$2^{{{sizes[-1]}}}$")
    ratios = [a / b for a, b in BITZ_HYBRID_MS.values()]
    fig("bitz_hybrid_ratio_min", sig(min(ratios), 2))
    fig("bitz_hybrid_ratio_max", sig(max(ratios), 2))
    fig("bitz_hybrid_log_min", f"$2^{{{min(BITZ_HYBRID_MS)}}}$")
    fig("bitz_hybrid_log_max", f"$2^{{{max(BITZ_HYBRID_MS)}}}$")
    udr_q = BITZ_QUERIES["udr"]
    fig("bitz_udr_level_queries_r1", udr_q[1])
    fig("bitz_udr_level_queries_r3", udr_q[3])
    fig("bitz_udr_level_queries_last", udr_q[max(udr_q)])
    fig("bitz_udr_level_last_rate", f"1/{2 ** max(udr_q)}")
    guard(
        "bitz_udr_query_under_a_bit",
        "under unique decoding every level takes more queries than the floor has bits, fewer at a lower rate",
        all(q > BITZ_MEASURED_FLOOR for q in udr_q.values())
        and all(udr_q[e] > udr_q[e + 1] for e in udr_q if e + 1 in udr_q),
    )
    beep_q = BITZ_QUERIES["beep"]
    guard(
        "bitz_johnson_squaring_halves",
        "under the Johnson bound squaring the rate about halves a level's queries, to between 0.45 and 0.6 of them",
        all(0.45 < beep_q[2 * e] / beep_q[e] < 0.6 for e in beep_q if 2 * e in beep_q),
    )
    per_halving = [
        (udr25[3][0] / udr25[1][0]) ** (1 / 2),
        (beep25[6][0] / udr25[3][0]) ** (1 / 3),
    ]
    guard(
        "bitz_commit_doubles_per_halving",
        "BitZ's commitment about doubles with each halving of the rate",
        all(1.8 < x < 2.2 for x in per_halving),
    )
    b13_hash_bits = (
        b13["gates"] - 2 * bitz_piop_verifier_mults(math.log2(b13["gates"])) * BITZ_FIELD_BITS
    )
    guard(
        "bitz_merge_mostly_hashing",
        "the Merkle hashing is most of a BitZ step's witness at step rank 13, and the merge is the size of the 𝔽₂ family's at the same rate",
        b13_hash_bits > 0.9 * (b13["gates"] + 2**13) and 0.5 < b13["gates"] / f8["gates"] < 2,
    )
    pasta_akita = [
        q
        for fam in (Family.AKITA_PASTA_Q64, Family.AKITA_PASTA_SIS)
        for q in shown(fam, policy=HashPolicy.POSEIDON)
    ]
    guard(
        "akita_pasta_smaller_than_bitz13",
        "every Akita configuration over Pasta has a smaller proof than BitZ's step rank-13 ARC configuration",
        bool(pasta_akita) and all(q["bytes"] < b13["bytes"] for q in pasta_akita),
    )
    fig("bitz_beep_queries_25", bitz_queries("beep", 25, 3, BITZ_MEASURED_FLOOR))
    fig("bitz_beep_queries_25_r6", bitz_queries("beep", 25, 6, BITZ_MEASURED_FLOOR))
    # The configurations at the 128-bit floor: the smallest proof under each regime.
    rows128 = shown(Family.BITZ_ARC, floor=BITZ_MEASURED_FLOOR)
    least = {
        profile: min((q for q in rows128 if q["profile"] == profile), key=lambda q: q["bytes"])
        for profile in BITZ_MEASURED
    }
    fig("bitz_udr128_min_kb", kb(least["udr"]["bytes"]))
    fig("bitz_beep128_min_kb", kb(least["beep"]["bytes"]))
    fig("bitz_beep128_min_rate", least["beep"]["rate"])
    fig("bitz_beep128_min_prover_over_udr", sig(least["beep"]["prover"] / least["udr"]["prover"]))
    guard(
        "bitz_beep_halves_proof",
        "at the 128-bit floor BitZ's smallest configuration under the Johnson bound with BEEP is under half of its smallest unique-decoding configuration's bytes, at the lowest rate and a greater merge prover",
        least["beep"]["bytes"] < 0.5 * least["udr"]["bytes"]
        and least["beep"]["rate"] == RATES[-1]
        and least["beep"]["prover"] > least["udr"]["prover"],
    )
    b12 = pick(Family.BITZ_ARC, step_rank=12, rate="1/8")
    guard(
        "bitz_rank12_slightly_smaller",
        "step rank 12 gives BitZ a slightly smaller proof and merge prover",
        b12["bytes"] < b13["bytes"] and b12["prover"] < b13["prover"],
    )
    # The recursion configuration beside the ARC configuration, both under unique decoding at the
    # 128-bit floor: at the default floor the recursion's merge is larger than any measured size, so
    # it has no configuration there.
    arc128 = pick(Family.BITZ_ARC, step_rank=13, rate="1/8", floor=128, profile="udr")
    bz_rec13 = pick(Family.BITZ_REC, step_rank=13, rate="1/8", floor=128, profile="udr")
    fig("bitz13_128_merge_bits_m", mil(arc128["gates"]))
    fig("bitz_rec13_merge_bits", mil(bz_rec13["gates"]))
    fig("bitz_rec_over_arc_hashing", sig(bz_rec13["gates"] / arc128["gates"], 1))
    fig("bitz_rec_over_arc_prover", sig(bz_rec13["prover"] / arc128["prover"]))
    fig("bitz_rec_less_pct", round(100 * (1 - bz_rec13["bytes"] / arc128["bytes"])))
    guard(
        "bitz_rec_smaller_proof_dearer",
        "at the 128-bit floor BitZ's recursion configuration has a smaller proof than its ARC configuration at a greater prover and merge",
        bz_rec13["bytes"] < arc128["bytes"]
        and bz_rec13["prover"] > arc128["prover"]
        and bz_rec13["gates"] > arc128["gates"],
    )
    fig("arc_openings_1_8_128", round(arc_openings("1/8", 128, 0)))
    fig("ligerito_columns", bitz_queries("udr", math.log2(bz_rec13["gates"]), 3, 128))
    fig("ligerito_levels", len(bitz_levels("udr", math.log2(bz_rec13["gates"]), 3)))
    b13z = pick(Family.BITZ_ARC, step_rank=13, rate="1/8", zk=True)
    fig("bitz13_zk_more_kb", kb(b13z["bytes"] - b13["bytes"]))
    fig("bitz_mask_elements_25", fmt(round(bitz_mask_elements(25))))
    ba = pick(Family.FLOCK_AKITA_Q128, floor=128)
    fig("flock_akita_decider_ms", sig(ba["verify"] / WORD_MULTS_PER_MS, 3))
    fig("flock_akita_gates", millions(ba["gates"]))
    fig("flock_akita_kb", kb(ba["bytes"]))
    fig("flock_akita_prover", sci(ba["prover"]))
    # The Boolean-over-Akita merge's parts (the family's merge paragraph).
    parts = flock_akita_merge_parts(K, 1, BINARY_MEASURED["field"])
    fig(
        "flock_akita_transcript_kb",
        sig(akita_absorbed_bytes(LatticeVariant.FP128, K, 1, False) / 1000, 2),
    )
    for part in ("hashing", "fold", "sumcheck", "verifier"):
        fig(f"flock_akita_{part}_mands", sig(parts[part] / 1e6, 2))
    fig("flock_akita_merge_mands", sig(flock_akita_ands / 1e6, 2))
    guard(
        "flock_akita_sumcheck_dominates",
        "the sum-check verifier's field multiplications are the largest part of the Boolean-over-Akita merge",
        parts["sumcheck"] > max(v for k, v in parts.items() if k != "sumcheck"),
    )
    fig("flock_akita_f2_merge_ratio", sig(f8["gates"] / ba["gates"], 2))
    guard(
        "flock_akita_merge_below_f2",
        "the Flock-Akita merge is smaller than the 𝔽₂ family's ARC merge at rate 1/8",
        ba["gates"] < f8["gates"],
    )
    fig(
        "flock_akita_mults_per_pasta_gate",
        sig(
            ba["step_prover"]
            / BOOL_STEP_BITS
            * APP["recovery"][Arithmetization.BOOLEAN][HashPolicy.BLAKE3]
            / APP["recovery"][Arithmetization.PASTA][HashPolicy.BLAKE3]
        ),
    )
    fig("pasta_q64_mults_per_pasta_gate", sig(4 * ajtai_per_coefficient(LatticeVariant.PASTA_Q64)))
    k_b = pick(
        Family.KISHU_FP64_CONVENTIONAL,
        step_rank=21,
        hashes=HashPolicy.BLAKE3,
        check="sumcheck",
        route=KishuMulRoute.LIMBS,
    )
    k_p = pick(
        Family.KISHU_FP64_POSEIDON, step_rank=21, check="sumcheck", route=KishuMulRoute.LIMBS
    )
    q_b = pick(Family.AKITA_PASTA_Q64, step_rank=17, hashes=HashPolicy.BLAKE3)
    q_p = pick(Family.AKITA_PASTA_Q64, step_rank=17, hashes=HashPolicy.POSEIDON)
    fig("kishu21_blake3_digits", millions(k_b["gates"]))
    fig("kishu21_blake3_kb", kb(k_b["bytes"]))
    fig("kishu21_blake3_prover", sci(k_b["prover"]))
    fig("kishu21_blake3_decider_ms", sig(k_b["verify"] / WORD_MULTS_PER_MS, 3))
    fig("kishu21_poseidon_digits", millions(k_p["gates"]))
    fig("kishu21_poseidon_kb", kb(k_p["bytes"]))
    fig("kishu21_poseidon_prover", sci(k_p["prover"]))
    sum_bytes, sum_mults, sum_bits = (BOOL_CHECK["sumcheck"][i] for i in (1, 3, 4))
    for f in KISHU:
        least = min(p["step_rank"] for p in points if p["family"] == f and not p.get("nopcd_only"))
        fig(f"{f.value}_min_step", tex_step(step_label(round(2**least))))
    fig("pasta_q64_17_blake3_prover", sci(q_b["prover"]))
    fig("kishu_vs_pasta_q64_blake3_prover", sig(q_b["prover"] / k_b["prover"]))
    fig("kishu_vs_pasta_q64_poseidon_prover", sig(q_p["prover"] / k_p["prover"]))
    guard(
        "kishu_poseidon_merge_prover_smaller",
        "under Poseidon too Kishu's merge prover at step rank 17 is smaller than the 64-bit variant's",
        k_p["prover"] < q_p["prover"],
    )
    fig("pasta_q64_17_blake3_kb", kb(q_b["bytes"]))
    guard(
        "kishu_blake3_dominates_pasta_q64",
        "under BLAKE3 Kishu at step rank 17 dominates the 64-bit variant on bytes, prover, accumulation prover, atoms, decider and memory",
        all(
            k_b[m] <= q_b[m]
            for m in ("bytes", "prover", "accumulation_prover", "accumulation", "verify", "memory")
        ),
    )
    fig("kishu_vs_pasta_q64_poseidon_kb", kb(abs(k_p["bytes"] - q_p["bytes"]), 1))
    guard(
        "kishu_poseidon_proof_smaller",
        "under Poseidon Kishu's proof at step rank 17 is smaller than the 64-bit variant's",
        k_p["bytes"] < q_p["bytes"],
    )
    bz17 = pick(Family.BITZ_ARC, step_rank=17, rate="1/8")
    fig("kishu_vs_bitz_bytes", sig(bz17["bytes"] / k_b["bytes"]))
    rk = sorted(bz17["prover"] / k["prover"] for k in (k_b, k_p))
    fig("kishu_vs_bitz_prover_min", sig(rk[0]))
    fig("kishu_vs_bitz_prover_max", sig(rk[-1]))
    proj, sumc = BOOL_CHECK["projection"], BOOL_CHECK["sumcheck"]
    fig("bool_projection_prover_ms", round(proj[0] * 2**27 / WORD_MULTS_PER_MS))
    fig("bool_sumcheck_prover_ms", round(sumc[0] * 2**27 / WORD_MULTS_PER_MS))
    fig("bool_projection_verify_ms", proj[2])
    fig("bool_sumcheck_verify_ms", sumc[2])
    fig("bool_projection_kb", kb(proj[1]))
    fig("bool_sumcheck_kb", kb(sumc[1]))
    fig("bool_projection_per_bit", sig(proj[0]))
    fig("bool_sumcheck_per_bit", sig(sumc[0]))
    fig("bool_projection_scan", millions(proj[4]))
    fig("bool_sumcheck_merge_mults", fmt(sumc[3]))
    fig("blake3_bits", fmt(BLAKE3_BITS))
    fig("blake3_chained_bits", fmt(BLAKE3_CHAINED_BITS))
    guard(
        "blake3_output_same_constraints",
        "a BLAKE3 compression has the same number of constraints whether its output is a chaining value or data",
        piop_terms(BLAKE3_CHAINED_PIOP) == piop_terms(BLAKE3_PIOP),
    )
    fig("blake3_data_more_digits", BLAKE3_BITS - BLAKE3_CHAINED_BITS)
    fig("fp64_digits", FP64_DIGITS)
    fig("e_mult_digits", E_MULT_DIGITS)
    fig("fp64_poseidon_mults", FP64_POSEIDON_MULTS)
    fig("kishu_claim_bytes", CLAIM_BYTES[LatticeVariant.KISHU])
    poseidon_of_blake3 = (
        FP64_POSEIDON_MULTS * FP64_DIGITS / FP64_POSEIDON_RATE_BYTES / (BLAKE3_BITS / BLAKE3_BLOCK)
    )
    fig("poseidon_of_blake3_digits_pct", round(100 * poseidon_of_blake3))
    guard(
        "poseidon_fewer_digits_than_blake3",
        "Poseidon over the 64-bit field commits fewer digits per absorbed byte than BLAKE3 in Kishu's merge, since its wires are tribits where BLAKE3's are bits",
        poseidon_of_blake3 < 1,
    )
    fig("sumcheck_gates", SUMCHECK_GATES)
    fig("claim_gates", CLAIM_GATES)
    guard(
        "kishu_beats_bitz13",
        "Kishu at step rank 17 under BLAKE3 beats BitZ at step rank 13 on bytes and prover",
        k_b["bytes"] < b13["bytes"] and k_b["prover"] < b13["prover"],
    )

    # The page's negative statements: configurations that do not exist, and measures that do not
    # move.
    guard(
        "blake3_akita_first_ranks",
        "under BLAKE3 there are no Akita configurations at step rank 13, and none at step rank 14 for the Pasta variants",
        not any(shown(AKITA_FAMILY[v], step_rank=13, hashes=HashPolicy.BLAKE3) for v in VARIANTS)
        and not any(
            shown(AKITA_FAMILY[v], step_rank=14, hashes=HashPolicy.BLAKE3) for v in PASTA_VARIANTS
        )
        and all(
            shown(AKITA_FAMILY[v], step_rank=14, hashes=HashPolicy.BLAKE3)
            for v in (LatticeVariant.FP128, LatticeVariant.FP64)
        )
        and all(
            shown(AKITA_FAMILY[v], step_rank=15, hashes=HashPolicy.BLAKE3) for v in PASTA_VARIANTS
        ),
    )
    fig(
        "akita14_blake3_circuits",
        fmt(pick(Family.AKITA_FP128, step_rank=14, hashes=HashPolicy.BLAKE3)["circuits"]),
    )
    fig(
        "pasta15_blake3_circuits",
        fmt(pick(Family.AKITA_PASTA_Q64, step_rank=15, hashes=HashPolicy.BLAKE3)["circuits"]),
    )
    guard(
        "blake3_first_rank_circuits_shared",
        "Akita's 64-bit field has the 128-bit field's circuit count at step rank 14 under BLAKE3, and the three Pasta variants share theirs at step rank 15",
        pick(Family.AKITA_FP64, step_rank=14, hashes=HashPolicy.BLAKE3)["circuits"]
        == pick(Family.AKITA_FP128, step_rank=14, hashes=HashPolicy.BLAKE3)["circuits"]
        and len(
            {
                pick(AKITA_FAMILY[v], step_rank=15, hashes=HashPolicy.BLAKE3)["circuits"]
                for v in PASTA_VARIANTS
            }
        )
        == 1,
    )
    for v, width in ((LatticeVariant.FP128, 16), (LatticeVariant.PASTA_Q64, 32)):
        fig(
            f"claim_gates_blake3_{width}",
            sig(circuit_slope(lambda c: akita_merge_gates(v, Kg, c, False, HashPolicy.BLAKE3))),
        )
    guard(
        "pedersen_only_under_poseidon",
        "the Pedersen-IPA configurations exist only under the arithmetic-hash option",
        all(
            p["hashes"] == HashPolicy.POSEIDON
            for p in points
            if p["family"] == Family.RAGU_PEDERSEN
        ),
    )
    guard(
        "blake3_native_configurations_unchanged",
        "the 𝔽₂ family, BitZ and the Flock-Akita family have configurations under the conventional hashes alone, so the arithmetic-hash option adds none of theirs",
        all(
            p["hashes"] in BOOLEAN_POLICIES
            for p in points
            if p["family"]
            in (
                Family.FLOCK_ARC,
                Family.FLOCK_REC,
                Family.BITZ_ARC,
                Family.BITZ_REC,
                Family.FLOCK_AKITA_Q128,
            )
        ),
    )
    guard(
        "kishu_projection_no_zk",
        "Kishu's projection form has no zero-knowledge configurations",
        not any(shown(f, HashPolicy.POSEIDON, zk=True, check="projection") for f in KISHU),
    )
    guard(
        "drop_out_at_147",
        "the Flock-Akita configuration drops out at the 147-bit floor",
        not shown(Family.FLOCK_AKITA_Q128, floor=147),
    )
    guard(
        "pedersen_zk_unchanged",
        "Pedersen-IPA's points do not change with zero knowledge",
        all(p["zk"] is None for p in points if p["family"] == Family.RAGU_PEDERSEN),
    )
    guard(
        "akita_zk_decider_small",
        "zero knowledge moves Akita's decider by under a tenth, one more circuit's evaluation claim at most",
        all(
            abs(z["verify"] / a["verify"] - 1) < 0.1
            for v in VARIANTS
            for hp in QUOTED_HASH_POLICIES
            for a in shown(AKITA_FAMILY[v], HashPolicy.POSEIDON, hashes=hp)
            for z in shown(AKITA_FAMILY[v], HashPolicy.POSEIDON, zk=True, hashes=hp)
            if z["step_rank"] == a["step_rank"]
        ),
    )
    guard(
        "pasta_native_list",
        "the 𝔽₂ family and the Flock-Akita configuration realise Pasta arithmetic in bits, Akita's 128-bit and 64-bit configurations, WHIR over Goldilocks, and Plonky3 in limbs, BitZ and Kishu as relations, and the dominance rule counts native and relation",
        all(
            PASTA_ARITH[f] == PastaArithmetic.BITS
            for f in (Family.FLOCK_ARC, Family.FLOCK_REC, Family.FLOCK_AKITA_Q128)
        )
        and all(
            PASTA_ARITH[f] == PastaArithmetic.LIMBS
            for f in (
                Family.AKITA_FP128,
                Family.AKITA_FP64,
                Family.WHIR_GOLD_ARC,
                Family.WHIR_GOLD_REC,
                Family.PLONKY3_GOLD_ARC,
                Family.PLONKY3_GOLD_REC,
            )
        )
        and all(
            PASTA_ARITH[f] == PastaArithmetic.RELATION
            for f in (Family.BITZ_ARC, Family.BITZ_REC, *KISHU)
        )
        and PASTA_COUNTS == (PastaArithmetic.NATIVE, PastaArithmetic.RELATION),
    )

    # The zero-knowledge mask's parameters (the zero-knowledge paragraph): the note's slices
    # and its Euclidean factor; and over every lattice configuration shown at either floor, under
    # both policies with zero knowledge on and off, the ℓ∞ route's accumulation matrices: the
    # masked over the unmasked rate, the bits above the unmasked bound, the bits a coordinate
    # and the slices, and how the matrices move with the floor (the margin section).
    fig("mask_rank", sig(MASK_RANK))
    fig("mask_sumcheck_atoms", MASK_SUMCHECK_ATOMS)

    def lattice_configurations(floor):
        """(key, variant, log_n, digit size, zk) of every lattice configuration shown at `floor`:
        the Akita variants under both policies, Kishu under the arithmetic-hash option."""
        configurations = []
        for v in DIGITS:
            for hp in QUOTED_HASH_POLICIES:
                for zk in (False, True):
                    for p in shown(AKITA_FAMILY[v], hp, zk=zk, floor=floor, hashes=hp):
                        n = accumulator_coefficients(v, p["step_rank"], p["circuits"]) * DIGITS[v]
                        configurations.append(
                            (
                                (AKITA_FAMILY[v], hp, zk, p["step_rank"]),
                                v,
                                math.log2(n),
                                DIGIT_MAX[v],
                                zk,
                            )
                        )
        for f in KISHU:
            for zk in (False, True):
                for p in shown(f, HashPolicy.POSEIDON, zk=zk, floor=floor):
                    n = accumulator_coefficients(
                        LatticeVariant.KISHU, p["step_rank"], p["circuits"]
                    )
                    key = (f, p["check"], p["route"], zk, p["step_rank"])
                    configurations.append(
                        (
                            key,
                            LatticeVariant.PASTA_Q64,
                            math.log2(n),
                            DIGIT_MAX[LatticeVariant.KISHU],
                            zk,
                        )
                    )
        return configurations

    def matrices(variant, table_floor, log_n, digit_max):
        """The unmasked and the masked matrix a configuration gets from a floor's table, as (rank,
        degree), with their rates."""
        unmasked = accumulation_matrix(
            variant, table_floor, unmasked_log_beta_inf(digit_max=digit_max), log_n
        )
        masked = accumulation_matrix(
            variant, table_floor, masked_log_beta_inf(log_n=log_n, digit_max=digit_max), log_n
        )
        return unmasked, masked

    shapes = {}  # (floor, key) -> the configuration's two matrices at its floor's table
    variants = {}  # (floor, key) -> the configuration's lattice variant
    for floor in LOWER_FLOORS:
        for key, v, log_n, dm, zk in lattice_configurations(floor):
            shapes[(floor, key)] = (*matrices(v, floor, log_n, dm), log_n, dm)
            variants[(floor, key)] = v
    zk_keys = [k for k in shapes if k[1][-2]]
    zk_shapes = [shapes[k] for k in zk_keys]

    def rate(variant, matrix):
        """A digit's commitment under a matrix, in word multiplications: measured at the
        64-bit modulus, counted elsewhere."""
        cost, module_rank, degree = matrix[:3]
        return commit_word_mults(variant, cost, module_rank, degree)

    factors = [rate(variants[k], shapes[k][1]) / rate(variants[k], shapes[k][0]) for k in zk_keys]
    kishu_keys = [k for k in zk_keys if k[1][0] in KISHU]
    kishu_factors = {
        shapes[k][0][2]: sig(rate(variants[k], shapes[k][1]) / rate(variants[k], shapes[k][0]), 3)
        for k in kishu_keys
    }
    fig("mask_cost_factor_min", sig(min(factors)))
    fig("mask_cost_factor_max", sig(max(factors), 3))
    assert set(kishu_factors) == set(ACCUMULATION_DEGREES)
    fig("kishu_mask_cost_factor", kishu_factors[512])
    fig("kishu_mask_cost_factor_1024", kishu_factors[1024])
    fig(
        "mask_bits_min",
        min(mask_coordinate_bits(log_n=lg, digit_max=dm) for _, _, lg, dm in zk_shapes),
    )
    fig(
        "mask_bits_max",
        max(mask_coordinate_bits(log_n=lg, digit_max=dm) for _, _, lg, dm in zk_shapes),
    )
    fig("mask_slices_min", min(mask_length(log_n=lg, digit_max=dm) for _, _, lg, dm in zk_shapes))
    fig("mask_slices_max", max(mask_length(log_n=lg, digit_max=dm) for _, _, lg, dm in zk_shapes))
    extra = [
        masked_log_beta_inf(log_n=lg, digit_max=dm) - unmasked_log_beta_inf(digit_max=dm)
        for _, _, lg, dm in zk_shapes
    ]
    fig("mask_extra_bits_min", round(min(extra)))
    fig("mask_extra_bits_max", round(max(extra)))
    plain_rates = sorted({u[0] for u, _, _, _ in shapes.values()})
    fig("ajtai_plain_mults", sig(plain_rates[0]))
    fig("ajtai_plain_mults_1024", sig(plain_rates[-1]))
    guard(
        "accumulation_unmasked_rank1",
        "every lattice configuration's unmasked accumulation matrix is rank 1, at degree 512 or 1,024",
        all(u[1] == 1 and u[2] in ACCUMULATION_DEGREES for u, _, _, _ in shapes.values())
        and plain_rates == [1 + math.log2(d) / 2 for d in ACCUMULATION_DEGREES],
    )
    guard(
        "mask_cost_factor",
        "the masked accumulation matrix's rate is 1.0 to 1.6 times the unmasked one's across the lattice configurations, with a rank and a degree more at most; Kishu's configurations go from module rank 1, at degree 512 or 1,024, to module rank 2 at 1,024",
        min(factors) >= 1.0
        and max(factors) < 1.6
        and all(m[1] <= u[1] + 2 and m[2] >= u[2] for u, m, _, _ in zk_shapes)
        and all(shapes[k][0][1] == 1 and shapes[k][1][1:3] == (2, 1024) for k in kishu_keys),
    )
    # How the matrices move with the floor: the configurations shown at both floors, those whose
    # rank or degree differs between the 128-bit and 147-bit tables, and those that would move at
    # a 150-bit table.
    shape = lambda m: m[1:3]

    def in_force(key, pair):
        """The (rank, degree) of the matrix a configuration commits under: the masked one for a
        zero-knowledge configuration (the flag is the key's second-last field), the unmasked
        otherwise."""
        return shape(pair[1] if key[-2] else pair[0])

    common = [key for (fl, key) in shapes if fl == 128 and (147, key) in shapes]
    moves147 = [
        key
        for key in common
        if in_force(key, shapes[(128, key)]) != in_force(key, shapes[(147, key)])
    ]
    at150 = {key: matrices(v, 150, lg, dm) for key, v, lg, dm, _ in lattice_configurations(147)}
    moves150 = [
        key for key in at150 if in_force(key, at150[key]) != in_force(key, shapes[(147, key)])
    ]
    fig("matrix_configurations_both_floors", len(common))
    fig("matrix_moves_147", len(moves147))
    fig("matrix_moves_150", len(moves150))
    # A Kishu configuration's key is (family, check, route, zk, step rank); an Akita configuration's
    # (family, hash, zk, step rank).
    kishu_moves147 = [key for key in moves147 if key[0] in KISHU]
    fig("matrix_moves_147_kishu", len(kishu_moves147))
    guard(
        "matrix_moves_147_blake3_wide",
        "the configurations whose accumulation matrix grows from the 128-bit floor to the 147-bit one are BLAKE3 configurations of the Akita variants and Kishu's configurations of 2^23 digits or more without zero knowledge, the longest accumulators",
        bool(kishu_moves147)
        and all(
            (len(key) == 4 and key[1] == HashPolicy.BLAKE3)
            or (key[0] in KISHU and key[3] is False and key[4] >= 23)
            for key in moves147
        ),
    )
    guard(
        "kishu_masked_matrix_same_at_150",
        "Kishu's masked accumulation matrices are the same at 147 and 150 bits",
        all(
            shape(shapes[(147, key)][1]) == shape(at150[key][1])
            for key in common
            if key[0] in KISHU
        ),
    )
    kishu_moves150 = [key for key in moves150 if key[0] in KISHU]
    fig("matrix_moves_150_kishu", len(kishu_moves150))
    fig(
        "matrix_moves_150_kishu_from",
        tex_step(step_label(round(2 ** min(k[4] for k in kishu_moves150)))),
    )
    masked_moves150 = [key for key in moves150 if key[-2]]
    fig("matrix_moves_150_unmasked", len(moves150) - len(masked_moves150))
    guard(
        "matrix_moves_150_unmasked",
        "at a 150-bit floor the unmasked accumulation matrices that move go from degree 512 to 1,024, and are those of the configurations of Akita over Pasta with commitments over 𝔽_{2⁶⁴ − 59} and of Kishu's longest steps without zero knowledge; one masked matrix moves too, that of Akita over Pasta with those commitments and BLAKE3 at step rank 17",
        len(kishu_moves150) < len(moves150)
        and all(
            key[0] in (Family.AKITA_PASTA_Q64, *KISHU)
            and shape(shapes[(147, key)][0]) == (1, 512)
            and shape(at150[key][0]) == (1, 1024)
            for key in moves150
            if not key[-2]
        )
        and masked_moves150 == [(Family.AKITA_PASTA_Q64, HashPolicy.BLAKE3, True, 17)],
    )
    # The cut of a response's tail: its chance at the note's example, and the greatest over the
    # lattice configurations at each floor. The mask's expected attempts include it
    # (mask_attempts).
    tail_cuts = [
        mask_tail_cut(lg) for f in LOWER_FLOORS for _, _, lg, _, _ in lattice_configurations(f)
    ]
    fig("mask_tail_sigmas", MASK_TAIL)
    fig("mask_tail_cut_note_one_in", fmt(int(float(f"{1 / mask_tail_cut(MASK_LOG_N):.2g}"))))
    fig("mask_tail_cut_max_pct", sig(100 * max(tail_cuts), 2))
    kishu_tail_cuts = [
        mask_tail_cut(lg)
        for f in LOWER_FLOORS
        for key, _, lg, _, _ in lattice_configurations(f)
        if key[0] in KISHU
    ]
    guard(
        "mask_tail_cut_rare",
        "the cut of a response's tail rejects under one response in fifty at every lattice configuration, and under one in five thousand at every Kishu configuration",
        max(tail_cuts) < 1 / 50 and max(kishu_tail_cuts) < 1 / 5000,
    )
    # The ℓ∞ route at the note's own example, N = 2^22 base-8 digits (its §5.5).
    note_beta_inf = masked_log_beta_inf()
    fig("note_linf_masked_beta", tex_pow2(sig(note_beta_inf, 3)))
    fig("note_linf_unmasked_beta", tex_pow2(sig(unmasked_log_beta_inf(), 3)))
    u, m = matrices(LatticeVariant.PASTA_SIS, 128, MASK_LOG_N, 4)
    fig("note_linf_pasta_masked", f"module rank {m[1]} at degree {fmt(m[2])}")
    guard(
        "note_linf_pasta_unchanged",
        "on the ℓ∞ route the note's example over the Pasta modulus has the same accumulation matrix masked and unmasked",
        shape(u) == shape(m),
    )
    u, m = matrices(LatticeVariant.PASTA_Q64, 128, MASK_LOG_N, 4)
    fig("note_linf_q64_plain", f"module rank {u[1]} at degree {fmt(u[2])}")
    fig("note_linf_q64_masked", f"module rank {m[1]} at degree {fmt(m[2])}")
    fig("note_linf_q64_factor", sig(m[0] / u[0], 3))
    # The accumulator's digit vector, N base-8 digits, and the masked one's MASK_LENGTH slices.
    unmasked_bytes = 2**MASK_LOG_N * 3 / 8
    fig("accumulator_mb", mb(unmasked_bytes))
    fig("masked_accumulator_mb", mb(MASK_LENGTH * unmasked_bytes))
    fig("masked_accumulator_mb_alpha6", mb(mask_length(6) * unmasked_bytes, 3))

    # The zero-knowledge note's worked example over Pasta (its §5.3 and §5.4), at the page's
    # parameters: weight-20 challenges in dimension 512, α = 48, N = 2^22 digits, the page's
    # sampler, and 32 word multiplications per Pasta multiplication. The masked rank is Akita's
    # estimator's at the masked bound (NOTE_MASKED_ROWS); the alternatives' rows follow the
    # (log β)² rule, which the estimator confirms at the §5.5 bounds. An attempt commits the
    # mask, N/d NTTs of size d and rows · N/d pointwise products, and draws N samples; the
    # alternatives are α = 12 and 6 at the same challenges, and Karney's sampler.
    note_c_l1, note_d = MASK_CHALLENGE_L1, 512
    assert abs(NOTE_MASKED_ROWS / (ROWS[LatticeVariant.PASTA_SIS] * MASK_RANK) - 1) < 0.01
    fig("note_cs_bound", tex_pow2(sig(math.log2(note_c_l1) + MASK_LOG_S, 3)))
    fig("note_sigma", tex_pow2(sig(mask_log_sigma(), 3)))
    fig("note_z2", tex_pow2(sig(1 + mask_log_sigma() + MASK_LOG_N / 2, 3)))
    fig("note_zinf", tex_pow2(sig(math.log2(MASK_TAIL) + mask_log_sigma(), 3)))
    fig("note_beta", tex_pow2(sig(masked_log_beta(), 3)))
    note_rows = NOTE_MASKED_ROWS
    fig("note_masked_rows", note_rows)
    fig("note_masked_kb", sig(note_rows * 32 / 1000, 3))
    fig("note_unmasked_kb", sig(ROWS[LatticeVariant.PASTA_SIS] * 32 / 1000, 2))
    fig("note_padding_kdigits", sig((note_rows * 255 + 256) / 3 / 1000, 2))
    fig("note_rank_factor", sig(MASK_RANK, 3))
    fig("note_zinf_bits", math.ceil(math.log2(MASK_TAIL) + mask_log_sigma()))
    # The least whole width at which the note's example takes a digit plane more than the page's.
    fig(
        "note_tenth_slice_alpha",
        next(a for a in range(MASK_ALPHA, 4096) if mask_length(a) > MASK_LENGTH),
    )
    assert MASK_LENGTH == 9 and mask_length(12) == mask_length(6) == 8
    fig("note_z_mb", mb(2**MASK_LOG_N * math.ceil(math.log2(MASK_TAIL) + mask_log_sigma()) / 8))

    def note_attempt(alpha, c_l1=note_c_l1, d=note_d, sample=MASK_SAMPLE_WORD_MULTS):
        rows = (
            note_rows
            if alpha == MASK_ALPHA
            else ROWS[LatticeVariant.PASTA_SIS] * mask_rank(alpha, c_l1)
        )
        commit = (
            2**MASK_LOG_N * (rows / d + math.log2(d) / 2) * WORD_MULTS[LatticeVariant.PASTA_SIS]
        )
        return commit, 2**MASK_LOG_N * sample

    fig("note_ntts", tex_pow2(sig(MASK_LOG_N + math.log2(math.log2(note_d) / 2), 3)))
    fig("note_pointwise", tex_pow2(sig(MASK_LOG_N + math.log2(note_rows / note_d), 3)))
    fig(
        "note_mults",
        tex_pow2(sig(MASK_LOG_N + math.log2(note_rows / note_d + math.log2(note_d) / 2), 3)),
    )
    commit, sampling = note_attempt(MASK_ALPHA)
    fig("note_word_mults", tex_pow2(sig(math.log2(commit), 3)))
    fold = (commit + sampling) * MASK_ATTEMPTS
    fig("zk_note_commit_s", secs(commit))
    fig("zk_note_sampling_s", secs(sampling))
    fig("zk_note_sampling_over_commit", sig(sampling / commit))
    fig("zk_note_attempt_s", secs(commit + sampling))
    fig("zk_note_fold_s", secs(fold))
    fig("zk_note_fold_alpha12_s", secs(sum(note_attempt(12)) * mask_attempts(12)))
    fig("zk_note_fold_alpha6_s", secs(sum(note_attempt(6)) * mask_attempts(6)))
    fig("zk_note_attempt_alpha6_s", secs(sum(note_attempt(6)), 2))
    fig(
        "zk_note_fold_karney_s",
        secs(sum(note_attempt(MASK_ALPHA, sample=KARNEY_SAMPLE_WORD_MULTS)) * MASK_ATTEMPTS),
    )
    fig("note_batch_alpha48", math.ceil(math.log(0.01) / math.log(1 - 1 / MASK_ATTEMPTS)))
    fig("note_batch_alpha12", math.ceil(math.log(0.01) / math.log(1 - 1 / mask_attempts(12))))
    fig("note_batch_alpha6", math.ceil(math.log(0.01) / math.log(1 - 1 / mask_attempts(6))))
    fig("note_blocks_k", math.ceil(math.log(2**-10 / 256) / math.log(1 - 1 / MASK_ATTEMPTS)))
    guard(
        "mask_fold_phone_seconds",
        "the masking fold is a fraction of a second on a fast core and a few seconds on a phone (the note's §5.8)",
        0.1 <= fold / RATE_PER_S < 1,
    )
    # The note's example is at Pasta's modulus. The transactions a post-quantum Zcash would prove
    # are the migrations, and the page prices them with Kishu, without zero knowledge and with
    # it, on each one's best configuration.
    plain = [kishu_best(app)[1] for app in MIGRATIONS]
    masked = [kishu_best(app, zk=True)[1] for app in MIGRATIONS]
    fig("zk_note_migration_min_s", secs(min(plain)))
    fig("zk_note_migration_max_s", secs(max(plain)))
    fig("zk_note_migration_zk_min_s", secs(min(masked)))
    fig("zk_note_migration_zk_max_s", secs(max(masked)))
    over = [100 * (m / q - 1) for m, q in zip(masked, plain)]
    fig("zk_note_zk_over_plain_pct_min", sig(min(over), 2))
    fig("zk_note_zk_over_plain_pct_max", sig(max(over), 2))
    guard(
        "kishu_migration_zk_overhead",
        "zero knowledge adds between a half and one and a fifth times a Kishu migration's prover without it",
        all(50 < x < 120 for x in over),
    )

    for r in (13, 14, 15, 16):
        fig(f"endoscalings_{r}", max_endoscalings(r))
        if r < 16:
            fig(
                f"challenges_per_binder_{r}",
                min(_model["challenges_per_binder"](r), _model["CHALLENGES_BOUND"]),
            )


# The page's step-rank control has a box for each whole step rank and shows a configuration when the
# box of its step rank, rounded down, is ticked. Every configuration needs such a box.
STEP_RANK_BOXES = {
    int(v)
    for v in re.findall(
        r'class="step-rank" value="(\d+)"',
        (pathlib.Path(__file__).parent / "pareto-template.html").read_text(),
    )
}
assert {
    math.floor(p["step_rank"]) for p in points if p["step_rank"] is not None
} <= STEP_RANK_BOXES, "a configuration's step rank has no box in the page's step-rank control"

define_figures()


def define_zakura_figures():
    """The figures and claims of the measurements page's section on the Zakura repository."""

    def cell(fit):
        if fit is None:
            return "none"
        notes, row = fit
        return (
            f"{notes}×{notes}, {fmt(row['data_words'])}\u00a0words, "
            f"{row['proof_bytes'] / 1000:.1f}\u00a0kbytes"
        )

    def words(statement, variant, notes):
        return ZAKURA_SIZES[statement, *variant, ZAKURA_PROFILE[statement], notes]["data_words"]

    def ms(table, statement, notes, variant):
        return float(table[statement, notes, *variant]["prove_mean_ms"])

    def pct(longer, shorter):
        return f"{(longer / shorter - 1) * 100:.0f}"

    plain, auth, js = "plain", "ijs-with-bonsai-lite", "join-split"
    blake2s, blake3 = ("blake2s", 32), ("blake3", 32)
    fig("zakura_pad_words", fmt(ZAKURA_PAD_WORDS))
    for variant in ZAKURA_VARIANTS:
        v = f"{variant[0]}_{variant[1]}"
        for k in (15, 16, 17):
            fig(f"zakura_plain_{v}_{k}", cell(zakura_largest(plain, *variant, k)))
        for k in (16, 17, 18):
            fig(f"zakura_with_{v}_{k}", cell(zakura_largest(auth, *variant, k)))
    # How far a statement is over the layout below it.
    for name, variant, notes, k in (
        ("zakura_plain_blake2s_over", blake2s, 2, 15),
        ("zakura_plain_blake2s_30_over", ("blake2s", 30), 2, 15),
        ("zakura_plain_blake3_over", blake3, 5, 16),
        ("zakura_plain_blake3_30_over", ("blake3", 30), 5, 16),
    ):
        over = words(plain, variant, notes) + ZAKURA_PAD_WORDS - (1 << k)
        assert over > 0, name
        fig(name, fmt(over))
    fig("zakura_plain_blake2s_30_pads_to_fit", fmt((1 << 15) - words(plain, ("blake2s", 30), 2)))
    # A join-split of two notes opens two paths, so two levels fewer are four levels of a path.
    for hash_name in ("blake2s", "blake3"):
        level = (words(plain, (hash_name, 32), 2) - words(plain, (hash_name, 30), 2)) / 4
        fig(f"zakura_level_words_{hash_name}", f"{level:.1f}")
    fig("zakura_auth_words", fmt(words(auth, blake2s, 2) - words(plain, blake2s, 2)))
    guard(
        "zakura_with_two_in_16",
        "With Bonsai Lite auth the largest statement in 2^16 words is 2x2, for every hash and depth.",
        all(zakura_largest(auth, *variant, 16)[0] == 2 for variant in ZAKURA_VARIANTS),
    )
    guard(
        "zakura_with_seven_or_eight_in_17",
        "With Bonsai Lite auth the largest statement in 2^17 words is 7x7, except with BLAKE3 "
        "and 30 levels, where it is 8x8.",
        all(
            zakura_largest(auth, *variant, 17)[0] == (8 if variant == ("blake3", 30) else 7)
            for variant in ZAKURA_VARIANTS
        ),
    )
    for name, notes, k in (("zakura_with_spare", 2, 16), ("zakura_with_7_spare", 7, 17)):
        fig(name, fmt((1 << k) - ZAKURA_PAD_WORDS - words(auth, blake2s, notes)))

    # The opening's profiles. One is rates, slacks, the second fold's logarithm, and grinding.
    def parts(profile):
        ladder, fold, grinding = profile.split(",")
        first_rate, rest = ladder.split("-", 1)
        return int(first_rate), rest, int(fold), int(grinding)

    own_plain, own_auth = parts(ZAKURA_PROFILE[plain]), parts(ZAKURA_PROFILE[auth])
    guard(
        "zakura_own_profiles_differ_in_second_fold",
        "The two statements' own opening profiles differ in the second fold alone, which is 8 "
        "for the IronwoodJoinSplit and 16 with Bonsai Lite auth.",
        (own_plain[2], own_auth[2]) == (3, 4)
        and own_plain[:2] + own_plain[3:] == own_auth[:2] + own_auth[3:],
    )
    first_other, second_other = map(parts, ZAKURA_OTHER_PROFILES)
    guard(
        "zakura_other_profiles",
        "Of the two other profiles tried with Bonsai Lite auth, the first differs from that "
        "statement's own in its first rate alone, 1/128 for 1/64, and the second differs from "
        "the first in its query grinding alone, 24 bits for 18.",
        (own_auth[0], first_other[0]) == (6, 7)
        and own_auth[1:] == first_other[1:]
        and (first_other[3], second_other[3]) == (18, 24)
        and first_other[:3] == second_other[:3],
    )
    searched = (ZAKURA_PROFILE[auth], *ZAKURA_OTHER_PROFILES)
    guard(
        "zakura_mask_whole_domain",
        "Each of the four profiles accepts the whole domain of every layout up to 2^18 words.",
        all(
            ZAKURA_POLICY_MAP[k, profile]["accepted"]
            == ZAKURA_POLICY_MAP[k, profile]["domain"]
            == (1 << k) - ZAKURA_PAD_WORDS
            for k in (15, 16, 17, 18)
            for profile in (ZAKURA_PROFILE[plain], *searched)
        ),
    )
    guard(
        "zakura_profiles_hold_the_same",
        "At 2^18 words each profile holds the same largest statement with Bonsai Lite auth, "
        "for every hash and depth.",
        all(
            len({zakura_largest(auth, *variant, 18, profile)[0] for profile in searched}) == 1
            for variant in ZAKURA_VARIANTS
        ),
    )
    fig("zakura_views_18_plain", fmt(ZAKURA_POLICY_MAP[18, ZAKURA_PROFILE[plain]]["views"]))
    fig("zakura_views_18_with", fmt(ZAKURA_POLICY_MAP[18, ZAKURA_PROFILE[auth]]["views"]))
    for i, profile in enumerate(searched):
        _, row = zakura_largest(auth, *blake2s, 18, profile)
        fig(f"zakura_with_18_profile{i}_kb", f"{row['proof_bytes'] / 1000:.1f}")

    # What the policy refused. A refused run has no count of its words. The size below it
    # has one, and so has the least that a further note adds among the sizes that were
    # accepted, which together bound the refused size from below.
    def over_the_largest_layout(key):
        statement, hash_name, levels, profile, notes = key
        accepted = {}  # the words of each size, which do not depend on the profile
        for (s, h, lv, _, n), row in ZAKURA_SIZES.items():
            if (s, h, lv) == (statement, hash_name, levels):
                assert accepted.setdefault(n, row["data_words"]) == row["data_words"], key
        steps = [accepted[n + 1] - accepted[n] for n in accepted if n + 1 in accepted]
        return (
            (statement, hash_name, levels, profile, notes - 1) in ZAKURA_SIZES
            and steps
            and accepted[notes - 1] + min(steps) + ZAKURA_PAD_WORDS > 1 << 18
        )

    refused = [key for key, reason in ZAKURA_REFUSED if reason == "policy"]
    guard(
        "zakura_policy_refusals_too_large",
        "Each size that the opening's policy refused is over 2^18 words with its pad words, "
        "and no size was accepted into a larger layout.",
        refused
        and all(over_the_largest_layout(key) for key in refused)
        and max(row["packed_log"] for row in ZAKURA_SIZES.values()) == 18,
    )

    # The times, of synthesis and proof together.
    bench = ZAKURA_BENCH
    fig("zakura_samples", next(iter(bench.values()))["samples"])
    fig("zakura_rounds", next(iter(bench.values()))["rounds"])
    assert len({(r["samples"], r["rounds"]) for r in bench.values()}) == 1
    for (statement, notes, hash_name, levels), row in bench.items():
        layout = int(row["packed_words"]).bit_length() - 1
        fig(
            f"zakura_ms_{statement.replace('-', '_')}_{notes}_{hash_name}_{levels}",
            f"{float(row['prove_mean_ms']):.0f}\u00a0ms in $2^{{{layout}}}$",
        )
    fig("zakura_pct_js2_32", pct(ms(bench, js, 2, blake2s), ms(bench, js, 2, blake3)))
    fig("zakura_pct_js5_32", pct(ms(bench, js, 5, blake2s), ms(bench, js, 5, blake3)))
    for statement in ("orchard-recovery", "sapling-recovery"):
        fig(
            f"zakura_pct_{statement.split('-')[0]}",
            pct(ms(bench, statement, 2, blake2s), ms(bench, statement, 2, blake3)),
        )
    guard(
        "zakura_blake2s_slower",
        "BLAKE2s takes longer than BLAKE3 for every statement measured.",
        all(
            ms(bench, statement, notes, ("blake2s", levels))
            > ms(bench, statement, notes, ("blake3", levels))
            for (statement, notes, hash_name, levels) in bench
            if hash_name == "blake2s"
        ),
    )
    guard(
        "zakura_shared_layouts",
        "With 32 levels the 5x5 and the two recovery statements are in one layout with either "
        "hash, and the 2x2 is in a larger layout with BLAKE2s than with BLAKE3.",
        all(
            bench[statement, notes, *blake2s]["packed_words"]
            == bench[statement, notes, *blake3]["packed_words"]
            for statement, notes in ((js, 5), ("orchard-recovery", 2), ("sapling-recovery", 2))
        )
        and int(bench[js, 2, *blake2s]["packed_words"])
        > int(bench[js, 2, *blake3]["packed_words"]),
    )
    depth_pairs = [
        (row, bench[statement, notes, hash_name, 32])
        for (statement, notes, hash_name, levels), row in bench.items()
        if levels == 30
    ]
    guard(
        "zakura_depth_same_layout",
        "A tree of 30 levels leaves each statement in the layout that it has with 32 levels.",
        depth_pairs and all(a["packed_words"] == b["packed_words"] for a, b in depth_pairs),
    )
    guard(
        "zakura_depth_no_difference",
        "With a tree of 30 levels a statement's time changes by under 1%.",
        depth_pairs
        and all(
            abs(float(a["prove_mean_ms"]) / float(b["prove_mean_ms"]) - 1) < 0.01
            for a, b in depth_pairs
        ),
    )

    # The statement with Bonsai Lite auth beside the plain one of its size, in rounds of
    # their own.
    ijs_with_and_without_bonsai_lite = ZAKURA_IJS_WITH_BONSAI_LITE_BENCH
    added = []
    for notes in (2, 5, 7):
        plain_row, auth_row = (
            ijs_with_and_without_bonsai_lite[js, notes, *blake2s],
            ijs_with_and_without_bonsai_lite[auth, notes, *blake2s],
        )
        added.append(float(auth_row["prove_mean_ms"]) - float(plain_row["prove_mean_ms"]))
        fig(f"zakura_with_{notes}_js_ms", f"{float(plain_row['prove_mean_ms']):.0f}")
        fig(f"zakura_with_{notes}_ms", f"{float(auth_row['prove_mean_ms']):.0f}")
        fig(
            f"zakura_with_{notes}_pct",
            pct(float(auth_row["prove_mean_ms"]), float(plain_row["prove_mean_ms"])),
        )
        fig(f"zakura_with_{notes}_js_verify", f"{float(plain_row['verify_mean_ms']):.1f}")
        fig(f"zakura_with_{notes}_verify", f"{float(auth_row['verify_mean_ms']):.1f}")
        fig(f"zakura_with_{notes}_js_kb", f"{int(plain_row['proof_bytes_median']) / 1000:.1f}")
        fig(f"zakura_with_{notes}_kb", f"{int(auth_row['proof_bytes_median']) / 1000:.1f}")
    fig("zakura_with_added_ms_least", f"{min(added):.0f}")
    fig("zakura_with_added_ms_most", f"{max(added):.0f}")
    fig(
        "zakura_with_7_over_5_pct",
        pct(
            ms(ijs_with_and_without_bonsai_lite, auth, 7, blake2s),
            ms(ijs_with_and_without_bonsai_lite, auth, 5, blake2s),
        ),
    )
    fig(
        "zakura_with_5_over_2_pct",
        pct(
            ms(ijs_with_and_without_bonsai_lite, auth, 5, blake2s),
            ms(ijs_with_and_without_bonsai_lite, auth, 2, blake2s),
        ),
    )
    # Synthesis apart from proving, from traced runs of their own, and the plotted statements.
    records = {app: zakura_plotted_record(app) for app in ZAKURA_PLOTTED}
    for app, (statement, notes, table) in ZAKURA_PLOTTED.items():
        fig(f"zakura_synthesis_{app}", sig(records[app]["synthesis_ms"], 3))
    synthesis_rows = list(ZAKURA_SYNTHESIS.values())
    fig("zakura_synthesis_samples", synthesis_rows[0]["samples"])
    fig("zakura_synthesis_rounds", synthesis_rows[0]["rounds"])
    assert len({(r["samples"], r["rounds"]) for r in synthesis_rows}) == 1
    assert set(ZAKURA_SYNTHESIS) == {(s, n) for s, n, _ in ZAKURA_PLOTTED.values()}
    share = {
        app: r["synthesis_ms"] / (r["synthesis_ms"] + r["prove_ms"]) for app, r in records.items()
    }
    fig("zakura_synthesis_sapling_pct", round(100 * share["sapling_recovery"]))
    guard(
        "zakura_synthesis_small",
        "Synthesis is under 3% of the time of each statement but SaplingRecovery, and over a tenth of SaplingRecovery's.",
        all(s < 0.03 for app, s in share.items() if app != "sapling_recovery")
        and share["sapling_recovery"] > 0.1,
    )
    guard(
        "zakura_trace_agrees",
        "For each statement a traced proof's time, with its synthesis, is within 4% of the untraced one's.",
        all(
            abs(
                float(ZAKURA_SYNTHESIS[statement, notes]["traced_prove_mean_ms"])
                / float(table[statement, notes, *blake2s]["prove_mean_ms"])
                - 1
            )
            < 0.04
            for statement, notes, table in ZAKURA_PLOTTED.values()
        ),
    )
    hinoki_points = [p for p in points if p["family"] == Family.HINOKI_PASTA]
    fig("hinoki_plotted_statements", len(hinoki_points))
    # The IronwoodJoinSplit of 2 notes as it is plotted, for its statement's page.
    fig("zakura_tree_levels", ZAKURA_VARIANTS[0][1])
    fig("hinoki_plotted_ijs_s", sig(records["ironwood_joinsplit"]["prove_ms"] / 1000, 3))
    guard(
        "hinoki_plotted_statements",
        "Hinoki's configurations are of the IronwoodJoinSplit and the one with Bonsai Lite auth, each at 2, 5, and 7 notes, OrchardRecovery, and SaplingRecovery, and each is for its own application alone.",
        sorted(app for p in hinoki_points for app in p["measured"])
        == sorted(
            [
                f"{kind}{size}"
                for kind in ("ironwood_joinsplit", "ijs_with_bonsai_lite")
                for size in ("", "_5x5", "_7x7")
            ]
            + ["orchard_recovery", "sapling_recovery"]
        )
        and all(len(p["measured"]) == 1 for p in hinoki_points),
    )
    guard(
        "hinoki_plotted_either_way",
        "Each of Hinoki's configurations is shown whether zero knowledge is required or not, and has no measure but the transaction prover and the decider.",
        all(
            p["zk"] is None and tuple(p["measures"]) == ("transaction", "verify")
            for p in hinoki_points
        ),
    )
    # Each statement's words and its layout at those sizes, for the page on Bonsai Lite. A
    # benchmark's layout is the one that the count of sizes has.
    for notes in (2, 5, 7):
        for short_name, statement in (("plain", plain), ("with", auth)):
            row = ZAKURA_SIZES[statement, *blake2s, ZAKURA_PROFILE[statement], notes]
            bench_statement = js if statement == plain else auth
            assert int(
                ijs_with_and_without_bonsai_lite[bench_statement, notes, *blake2s]["packed_words"]
            ) == (1 << row["packed_log"]), (statement, notes)
            fig(f"zakura_{short_name}_{notes}_words", fmt(row["data_words"]))
            fig(f"zakura_{short_name}_{notes}_layout", tex_pow2(row["packed_log"]))
    guard(
        "zakura_with_layouts",
        "With Bonsai Lite auth the 5x5 and the 7x7 are in one layout, and the 2x2 is in the "
        "layout below it.",
        int(ijs_with_and_without_bonsai_lite[auth, 5, *blake2s]["packed_words"])
        == int(ijs_with_and_without_bonsai_lite[auth, 7, *blake2s]["packed_words"])
        == 2 * int(ijs_with_and_without_bonsai_lite[auth, 2, *blake2s]["packed_words"]),
    )

    # What a layout costs: each statement of 2 notes at its own layout and at larger ones, and
    # under the other statement's second fold.
    lay = ZAKURA_LAYOUT_BENCH
    fig("zakura_layout_samples", next(iter(lay.values()))["samples"])
    fig("zakura_layout_rounds", next(iter(lay.values()))["rounds"])
    assert len({(r["samples"], r["rounds"]) for r in lay.values()}) == 1
    short = {js: "plain", auth: "with"}
    own_fold = {s: 1 << int(ZAKURA_PROFILE[ZAKURA_BENCH_STATEMENT[s]].split(",")[1]) for s in short}
    assert own_fold == {js: 8, auth: 16}
    for (statement, fold, k), row in lay.items():
        fig(
            f"zakura_layout_{short[statement]}_fold{fold}_{k}",
            f"{float(row['prove_mean_ms']):.0f}",
        )

    def step(statement, fold, k):
        return float(lay[statement, fold, k + 1]["prove_mean_ms"]) - float(
            lay[statement, fold, k]["prove_mean_ms"]
        )

    steps = {(s, fold): step(s, fold, 16) for s in short for fold in (8, 16)}
    for (s, fold), value in steps.items():
        fig(f"zakura_layout_step_{short[s]}_fold{fold}", f"{value:.0f}")
    guard(
        "zakura_layout_follows_fold",
        "From 2^16 to 2^17 words, each step with a second fold of 8 is larger than each with a "
        "second fold of 16.",
        min(steps[s, 8] for s in short) > max(steps[s, 16] for s in short),
    )
    guard(
        "zakura_layout_per_word",
        "For each statement under its own profile, the step from 2^17 to 2^18 words is within "
        "5% of twice the step from 2^16 to 2^17.",
        all(abs(step(s, own_fold[s], 17) / (2 * steps[s, own_fold[s]]) - 1) < 0.05 for s in short),
    )
    for fold in (8, 16):
        microseconds = sum(steps[s, fold] for s in short) / len(short) / (1 << 16) * 1000
        fig(f"zakura_layout_us_fold{fold}", f"{microseconds:.1f}")
    # The larger layout takes fewer queries.
    smaller, larger = lay[js, 8, 16], lay[js, 8, 17]
    fig(
        "zakura_layout_verify_pct",
        pct(float(larger["verify_mean_ms"]), float(smaller["verify_mean_ms"])),
    )
    shrink = 1 - int(larger["proof_bytes_median"]) / int(smaller["proof_bytes_median"])
    fig("zakura_layout_proof_pct", f"{shrink * 100:.0f}")

    # A statement's time from its relation: the counts, the fit, and what the fit returns.
    titles = {
        plain: "IronwoodJoinSplit",
        auth: "With Bonsai Lite auth",
        "orchard-recovery": "OrchardRecovery",
        "sapling-recovery": "SaplingRecovery",
    }

    def right(cell):
        return f'<td style="text-align: right">{cell}</td>'

    relation_rows = []
    for (statement, notes), row in ZAKURA_RELATION.items():
        size = f", {notes}×{notes}" if statement in ZAKURA_PROFILE else ""
        cells = (row["data_words"], row["bits"], row["binary_bits"], row["products"])
        relation_rows.append(
            f"<tr><td>{titles[statement]}{size}</td>"
            + "".join(right(fmt(c)) for c in cells)
            + "</tr>"
        )
    fig("zakura_relation_rows", "\n" + "\n".join(relation_rows))
    constant, binary_bit, product, layout_8, layout_16 = ZAKURA_TIME_FIT
    fig("zakura_fit_points", len(ZAKURA_TIME_POINTS))
    fig("zakura_fit_constant_ms", f"{constant:.0f}")
    fig("zakura_fit_binary_bit_ns", f"{binary_bit:.0f}")  # ms a million bits is ns a bit
    fig("zakura_fit_product_us", f"{product / 1000:.1f}")
    fig("zakura_fit_layout_us_fold8", f"{layout_8:.1f}")  # ms a thousand words is µs a word
    fig("zakura_fit_layout_us_fold16", f"{layout_16:.1f}")
    residuals = zakura_time_residuals()
    worst = max(abs(r) for rs in residuals.values() for r in rs)
    fig("zakura_fit_worst_pct", f"{worst * 100:.1f}")
    guard(
        "zakura_time_fit_within_tolerance",
        "The fit returns each measured time within 5%.",
        ZAKURA_TIME_TOLERANCE == 0.05 and worst < ZAKURA_TIME_TOLERANCE,
    )
    for statement in ("orchard-recovery", "sapling-recovery"):
        (residual,) = residuals[statement, 2]
        assert residual < 0, statement
        fig(f"zakura_fit_{statement.split('-')[0]}_low_pct", f"{-residual * 100:.1f}")
    guard(
        "zakura_fit_other_bits_negative",
        "With a term for the witness's bits outside the binary relation, that term's rate "
        "comes out negative.",
        ZAKURA_TIME_FIT_WITH_OTHER_BITS[-1] < 0,
    )
    counts_2, counts_auth = ZAKURA_RELATION[plain, 2], ZAKURA_RELATION[auth, 2]
    fig(
        "zakura_sapling_products_x",
        f"{ZAKURA_RELATION['sapling-recovery', 2]['products'] / counts_2['products']:.1f}",
    )
    fig(
        "zakura_auth_binary_bits",
        millions(counts_auth["binary_bits"] - counts_2["binary_bits"], 3),
    )
    fig("zakura_auth_products", counts_auth["products"] - counts_2["products"])
    guard(
        "zakura_join_split_counts_linear",
        "A join-split's products and its binary relation's bits at 7 notes are within 0.1% of "
        "the line through those at 2 and at 5 notes, for each of the two statements.",
        all(
            abs(zakura_join_split_counts(statement, 7)[k] / ZAKURA_RELATION[statement, 7][k] - 1)
            < 0.001
            for statement in (plain, auth)
            for k in ("binary_bits", "products")
        ),
    )
    # The census: the gadgets of the Pallas side, by the regions of the 2x2 IronwoodJoinSplit.
    census = ZAKURA_CENSUS[plain, 2]

    def each(region, by=None):
        row = census[region]
        by = row["regions"] if by is None else by
        return row["products"] / by, row["bits"] / by

    def total(*terms):
        return tuple(sum(n * cost[i] for n, cost in terms) for i in (0, 1))

    windows = ceil_div(BITS_PER_VALUE, HINOKI_WINDOW_BITS)
    chunks = census["Sinsemilla symbol"]["regions"]
    gadgets = {
        "fixed_base": total(
            (windows, each("select fixed-base window")),
            (windows - 2, each("incomplete fixed-base addition")),
            (1, each("complete point addition")),
        ),
        "variable_base": total((1, each("variable-base scalar mul")), (1, each("overflow check"))),
        # a hash's additions are one region, so they are shared over the statement's chunks
        "chunk": total((1, each("Sinsemilla symbol")), (1, each("Sinsemilla additions", chunks))),
        "poseidon": each("permute state"),
    }
    for name, (products, bits) in gadgets.items():
        fig(f"zakura_{name}_products", sig(products, 2) if products < 100 else fmt(round(products)))
        fig(f"zakura_{name}_bits", fmt(round(bits)))
    fig("zakura_windows", windows)
    fig("zakura_window_products", f"{each('select fixed-base window')[0]:.0f}")
    fig("zakura_incomplete_products", f"{each('incomplete fixed-base addition')[0]:.0f}")
    fig("zakura_complete_products", f"{each('complete point addition')[0]:.0f}")
    ratio = gadgets["variable_base"][0] / gadgets["fixed_base"][0]
    fig("zakura_fixed_base_fewer_x", f"{ratio:.1f}")
    guard(
        "zakura_fixed_base_under_a_third",
        "A fixed-base multiplication takes under a third of a variable-base multiplication's "
        "products.",
        ratio > 3,
    )
    for name in ("fixed_base", "variable_base"):
        fig(f"zakura_{name}_ms", f"{gadgets[name][0] * product / 1e6:.1f}")
    # The model's inventory of a join-split has the census's regions, at each size counted.
    kinds = {
        Op.FIXED_BASE: ("select fixed-base window", windows),
        Op.VARIABLE_BASE: ("variable-base scalar mul", 1),
        Op.CHUNK: ("Sinsemilla symbol", 1),
        Op.POSEIDON_PALLAS: ("permute state", 1),
    }
    guard(
        "zakura_inventory_is_the_census",
        "The model's inventory of an IronwoodJoinSplit has the census's regions at 2, 5, and 7 "
        "notes, with and without Bonsai Lite auth: its fixed-base windows, its variable-base "
        "multiplications, its Sinsemilla chunks, and its Poseidon permutations.",
        all(
            ZAKURA_CENSUS[statement, notes][region]["regions"]
            == each_one * ironwood_joinsplit_sized(notes)[op]
            for statement in (plain, auth)
            for notes in (2, 5, 7)
            for op, (region, each_one) in kinds.items()
        ),
    )
    covered = sum(
        n * gadgets[name][0]
        for name, n in (
            ("fixed_base", IRONWOOD_JOINSPLIT[Op.FIXED_BASE]),
            ("variable_base", IRONWOOD_JOINSPLIT[Op.VARIABLE_BASE]),
            ("chunk", IRONWOOD_JOINSPLIT[Op.CHUNK]),
            ("poseidon", IRONWOOD_JOINSPLIT[Op.POSEIDON_PALLAS]),
        )
    )
    fig("zakura_gadgets_share_pct", f"{100 * covered / ZAKURA_RELATION[plain, 2]['products']:.0f}")
    # SaplingRecovery's products are in its arithmetic over Jubjub's field, held on limbs.
    sapling = ZAKURA_CENSUS["sapling-recovery", 2]
    congruences, selections = sapling["foreign congruence"], sapling["select a point"]
    fig("zakura_sapling_congruences", fmt(congruences["regions"]))
    fig(
        "zakura_sapling_congruence_products",
        f"{congruences['products'] / congruences['regions']:.1f}",
    )
    fig("zakura_sapling_selections", fmt(selections["regions"]))
    fig(
        "zakura_sapling_selection_products",
        f"{selections['products'] / selections['regions']:.0f}",
    )
    fig(
        "zakura_sapling_jubjub_share_pct",
        f"{100 * (congruences['products'] + selections['products']) / ZAKURA_RELATION['sapling-recovery', 2]['products']:.1f}",
    )

    # The sizes between those that were timed, at the layouts that the count of sizes has.
    for short_name, statement in (("plain", plain), ("with", auth)):
        fold = ZAKURA_RELATION[statement, 2]["second_fold"]
        for notes in (3, 4, 6):
            sized = ZAKURA_SIZES[statement, *blake2s, ZAKURA_PROFILE[statement], notes]
            estimate = zakura_estimate_ms(
                zakura_join_split_counts(statement, notes), 1 << sized["packed_log"], fold
            )
            fig(
                f"zakura_estimate_{short_name}_{notes}",
                f"{estimate:.0f}\u00a0ms in {tex_pow2(sized['packed_log'])}",
            )


define_zakura_figures()

# ---- Filling the markers --------------------------------------------------------------
PROSE_FILES = (
    "pareto-template.html",
    "security-floors.md",
    "hash-based-soundness.md",
    "pasta-proof-size.md",
    "zk-fiat-shamir-with-aborts.md",
    "kishu-arithmetization.md",
    "kishu-made-of.md",
    "kishu-circuits.md",
    "hinoki-arithmetization.md",
    "hinoki-measurements.md",
    "tanuki.md",
    "hardware-wallets.md",
    "zoodles.md",
    "zoodles-epoch-set.md",
    "zoodles-messages.md",
    "recursion-soundness.md",
    "spend-authorization.md",
    "auth-preimage.md",
    "auth-leansphincs.md",
    "auth-capss.md",
    "auth-bonsai.md",
    "auth-bonsai-lite.md",
    "auth-blincs.md",
    "auth-slhdsa.md",
    "recovery-ironwood.md",
    "recovery-tachyon.md",
    "statement-ironwood-joinsplit.md",
    "statement-sprout-recovery.md",
    "statement-sapling-recovery.md",
    "statement-orchard-recovery.md",
    "../book/src/proof-systems.md",
)
# Tracked files that cite revisions and carry no figures.
REVISION_FILES = ("../book/src/proof-systems/regenerating.md",)
MARKER = re.compile(r"<!--fig:([\w.]+)-->(.*?)<!--/fig-->", re.S)


def check_revision_links():
    """Every full revision that the prose gives for Tachyon or Ragu, in a link or in words, is
    the one the model's facts are read from."""
    pinned = {"tachyon": TACHYON_REVISION, "ragu": RAGU_REVISION}
    cited = re.compile(r"tachyon-zcash/(tachyon|ragu)(?:/blob/| at )([0-9a-f]{40})")
    for name in PROSE_FILES + REVISION_FILES:
        for repository, revision in cited.findall((HERE / name).read_text(encoding="utf-8")):
            assert revision == pinned[repository], (
                f"{name} cites tachyon-zcash/{repository} at {revision[:8]}, "
                f"and the model reads it at {pinned[repository][:8]}"
            )


check_revision_links()


def check_zakura_citations():
    """What the prose cites of the Zakura repository is what the model reads: the revision in
    each link to one of its files, and in the regeneration chapter's section the revision, the
    number of patches, the number of profiles in the policy's map, and the benchmarks' rounds.
    The chapter describes the markers, so it cannot carry any, and its wording is matched."""
    link = re.compile(r"zakura-core/common/blob/([0-9a-f]{40})")
    for name in PROSE_FILES + REVISION_FILES:
        for revision in link.findall((HERE / name).read_text(encoding="utf-8")):
            assert revision == ZAKURA_REVISION, (
                f"{name} links zakura-core/common at {revision[:12]}, "
                f"and the model reads it at {ZAKURA_REVISION[:12]}"
            )
    chapter = (HERE / "../book/src/proof-systems/regenerating.md").read_text(encoding="utf-8")
    start = chapter.index("### The statements' sizes and times in the Zakura repository\n")
    section = " ".join(chapter[start : chapter.index("\n### ", start)].split())
    assert "`ZAKURA_REVISION` in the model" in section
    assert not re.findall(r"\b[0-9a-f]{40}\b", section)
    patches = len(list((HERE / "scripts" / "patches" / "zakura").glob("*.patch")))
    profiles = len({profile for _, profile in ZAKURA_POLICY_MAP})
    tables = (
        ZAKURA_BENCH,
        ZAKURA_IJS_WITH_BONSAI_LITE_BENCH,
        ZAKURA_LAYOUT_BENCH,
        ZAKURA_SYNTHESIS,
    )
    round_samples = {
        int(r["samples"]) / int(r["rounds"]) for table in tables for r in table.values()
    }
    assert len(round_samples) == 1, round_samples
    layout_rounds = {int(r["rounds"]) for r in ZAKURA_LAYOUT_BENCH.values()}
    assert len(layout_rounds) == 1, layout_rounds
    synthesis_rounds = {int(r["rounds"]) for r in ZAKURA_SYNTHESIS.values()}
    assert len(synthesis_rounds) == 1, synthesis_rounds
    for sentence in (
        f"with the {NUMBER_WORDS[patches]} patches of",
        f"each of {NUMBER_WORDS[profiles]} opening profiles",
        f"rounds of {round_samples.pop():g} measured proofs",
        f"The third table is of {NUMBER_WORDS[layout_rounds.pop()]} rounds.",
        f"The table of synthesis is of {NUMBER_WORDS[synthesis_rounds.pop()]} rounds.",
    ):
        assert sentence in section, f"the regeneration chapter's Zakura section lacks: {sentence}"


check_zakura_citations()


def check_bonsai_lite_citations():
    """Each link to Bonsai Lite's document is at the release that the model counts, or at the
    release of the earlier form, and the first of those is linked."""
    link = re.compile(r"valargroup/bonsai/blob/([^/)\s]+)/docs/lite\.md")
    cited = {
        release
        for name in PROSE_FILES
        for release in link.findall((HERE / name).read_text(encoding="utf-8"))
    }
    assert BONSAI_LITE_RELEASE in cited, cited
    assert cited <= {BONSAI_LITE_RELEASE, BONSAI_LITE_EARLIER_RELEASE}, cited


check_bonsai_lite_citations()
# A guard's sentence sits between `<!--guard:names:hash-->` and `<!--/guard-->`, the names
# comma-separated where one sentence carries several guards, the hash the first six hex digits
# of SHA-256 over the guards' texts, so that rewording a guard stales its sentence's marker.
GUARD_MARKER = re.compile(r"<!--guard:([\w,]+):([0-9a-f]*)-->(.*?)<!--/guard-->", re.S)
# The generated pages say which commit of this file their figures come from: the template
# carries `<!--model-commit-->` in its lede, which the outputs replace and the template keeps.
MODEL_COMMIT_MARKER = "<!--model-commit-->"
MODEL_COMMIT_URL = "https://github.com/zcash/pqzcash/commit/"


def model_commit_sentence():
    """The last commit that changed this file, linked, and whether the working copy differs."""
    this = pathlib.Path(__file__).name
    try:
        full, short = subprocess.run(
            ["git", "log", "-1", "--format=%H %h", "--", this],
            cwd=HERE,
            capture_output=True,
            text=True,
            check=True,
        ).stdout.split()
        modified = bool(
            subprocess.run(
                ["git", "status", "--porcelain", "--", this],
                cwd=HERE,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip()
        )
    except (subprocess.CalledProcessError, FileNotFoundError, ValueError):
        return ""
    state = " with uncommitted changes" if modified else ""
    return f' This is commit <a href="{MODEL_COMMIT_URL}{full}"><code>{short}</code></a> of the model{state}.'


def marker_in_math(text):
    """The first figure marker that sits inside a math span, with a little of its context, or
    None. A marker is an HTML comment, which a math renderer shows literally, so a figure that
    belongs in a formula carries the whole span as its value. The page's script and code spans
    are not prose and are left out."""
    prose = text.split("<script>")[0]
    prose = re.sub(r"```.*?```|`[^`\n]*`", "", prose, flags=re.S)
    whole = MARKER.sub("\x00", prose)  # a marker and its value, as one character
    for display in re.findall(r"\$\$.*?\$\$", whole, flags=re.S):
        if "\x00" in display:
            return display[:80]
    inline = re.sub(r"\$\$.*?\$\$", "", whole, flags=re.S).replace("\\$", "")
    for span in inline.split("$")[1::2]:
        if "\x00" in span:
            return span[:80].replace("\x00", "<!--fig-->")
    return None


def filled(text, used):
    def sub(m):
        name = m.group(1)
        if name not in FIGURES:
            raise SystemExit(f"no figure named {name}")
        used.add(name)
        return f"<!--fig:{name}-->{FIGURES[name]}<!--/fig-->"

    out = MARKER.sub(sub, text)
    if inside := marker_in_math(out):
        raise SystemExit(f"a figure marker inside a math span: ${inside}$")
    return out


def guard_hash(names):
    return hashlib.sha256("\n".join(GUARDS[n][0] for n in names).encode()).hexdigest()[:6]


def filled_guards(text, marked):
    def sub(m):
        names = m.group(1).split(",")
        for n in names:
            if n not in GUARDS:
                raise SystemExit(f"no guard named {n}")
            marked.add(n)
        return f"<!--guard:{m.group(1)}:{guard_hash(names)}-->{m.group(3)}<!--/guard-->"

    return GUARD_MARKER.sub(sub, text)


# `frontier` serves the printout below; the page computes its own frontiers over the selection.
data = dict(
    points=[
        {k: v.value if isinstance(v, enum.Enum) else v for k, v in p.items() if k != "frontier"}
        for p in points
    ],
    labels={f.value: label for f, label in LABEL.items()},
    merge_units={f.value: MERGE_UNIT.get(f, "gates") for f in LABEL},
    applications={
        app: {
            a.value: {hp.value: units for hp, units in by_policy.items()}
            for a, by_policy in by_arith.items()
        }
        for app, by_arith in APPLICATIONS.items()
    },
    piop={
        app: {
            a.value: {hp.value: work for hp, work in by_policy.items()}
            for a, by_policy in by_arith.items()
        }
        for app, by_arith in PIOP_WORK.items()
    },
    # What the decider of one proof with no proof-carrying data adds for the application,
    # for a configuration whose decider is otherwise the check of a commitment's opening.
    verify_piop={
        app: {
            a.value: {hp.value: work for hp, work in by_policy.items()}
            for a, by_policy in by_arith.verifier.items()
        }
        for app, by_arith in PIOP_WORK.items()
        if isinstance(by_arith, StatementWork)
    },
    alternatives={
        app: {
            a.value: {hp.value: sizings for hp, sizings in by_policy.items()}
            for a, by_policy in by_arith.items()
            if any(len(sizings) > 1 for sizings in by_policy.values())
        }
        for app, by_arith in ALTERNATIVES.items()
    },
    has_mults=APPLICATION_MULTS,
    own_last_steps=OWN_LAST_STEPS,
    leaf_handoff=sorted(LEAF_HANDOFF),
    wallet_handoff=sorted(WALLET_HANDOFF),
    change_level=CHANGE_LEVEL,
    time_basis={f.value: basis for f, basis in TIME_BASIS.items()},
    frontier_tolerance=FRONTIER_TOLERANCE,
    tachyon_header=TACHYON_HEADER,
    header_element_bytes=HEADER_ELEMENT_BYTES,
    pcd_headers=PCD_HEADERS,
    akita_table={
        f: dict(K=AKITA_K, **{v.value: ys for v, ys in t.items()}) for f, t in AKITA.items()
    },
    budget=budget,
    proxies=dict(
        prover="native 64-bit word multiplications for one step's commitments, dense polynomials assumed; see the page",
        per_coefficient={v.value: round(ajtai_per_coefficient(v)) for v in DIGITS}
        | {"pedersen_rank14": round(pedersen_per_coefficient(14))},
        accumulation="base-field atoms the merge circuit absorbs per fold: 2 per Pedersen commitment; for Akita 120 sum-check elements plus the compressed images at the variant's atom width",
        gates="gates synthesized across every circuit of one merge: measured for Pedersen-IPA, estimated for Akita",
        verify="the decider's verification in word-multiplication equivalents at 3e9 per second: modelled for Pedersen-IPA, measured for Akita and the hash-based verifiers, see the page",
        peak_memory="bytes a fuse holds at its peak: two accumulators, the fold's second-round sum-check table, and the mask under zero knowledge for the lattice configurations; two accumulators otherwise",
    ),
)
data["tx_checks"] = [dict(c, family=c["family"].value, policy=c["policy"].value) for c in tx_checks]
assert all(
    sum(p["family"] == c["family"] and p["label"] == c["label"] for p in points) == 1
    for c in tx_checks
)


# The page as the book's chapter embeds it. The standalone page above is one file, with its own
# fonts and light and dark themes, for the published artifact. The book gets the same page in
# four files beside the chapter (scripts/build-book.sh copies them): the HTML with the text, a
# stylesheet scoped to the page's wrapper and coloured from mdbook's theme variables, the script,
# and the data as a script that sets a global, so that mdbook's search index sees the text and
# not the data, and the built book works from a file: URL, where a fetch would be refused. The
# chapter includes the HTML with `{{#include}}`; it has no blank lines, so Markdown sees one
# HTML block.
BOOK_THEME_VARIABLES = (
    "--surface: var(--bg); --ink: var(--fg); --muted: var(--icons); --rule: var(--quote-border); "
    "--accent: var(--links); --accent-ink: var(--links); --mono: var(--mono-font);"
)
BOOK_DARK_THEMES = ".coal #pareto, .navy #pareto, .ayu #pareto"
BOOK_DROPPED_RULES = ("body", "h1", "h2", "h3", "h4", "h5", "p")  # the book's typography applies
BOOK_DROPPED_DECLARATIONS = (
    "font-family: var(--serif);",
    "font-family: var(--sans);",
    "font-size: 16px; line-height: 1.55;",  # .prose
)
# The tables take the book's header fill, and every row is filled: odd rows in the book's
# alternate-row colour, even rows in that colour deepened by a little of the text colour. So
# the table reads as a surface of its own rather than as stripes on the page. The page's own
# rule under each row replaces mdbook's grid of cell borders.
BOOK_EXTRA_CSS = """\
#pareto.wrap { padding: 0; }
#pareto a.header { color: inherit; }
#pareto th { color: var(--fg); }
#pareto table tbody tr { background: var(--table-alternate-bg); }
#pareto table tbody tr:nth-child(2n) { background: color-mix(in srgb, var(--table-alternate-bg), var(--fg) 6%); }
#pareto table th, #pareto table td { border: 0; border-bottom: 1px solid var(--rule); }
"""


def css_rules(text):
    """The stylesheet's top-level items: (prelude, body) for each block, or (comment, None)."""
    items, i = [], 0
    while i < len(text):
        while i < len(text) and text[i].isspace():
            i += 1
        if i == len(text):
            break
        if text.startswith("/*", i):
            j = text.index("*/", i) + 2
            items.append((text[i:j].strip(), None))
            i = j
            continue
        j = text.find("{", i)
        if j < 0:
            break
        depth, k = 1, j + 1
        while depth:
            if text[k] == "{":
                depth += 1
            elif text[k] == "}":
                depth -= 1
            k += 1
        items.append((text[i:j].strip(), text[j + 1 : k - 1]))
        i = k
    return items


def scope_css(text):
    """Every rule under the page's wrapper; the theme blocks and the dropped rules left out."""
    out = []
    for prelude, body in css_rules(text):
        if body is None:
            out.append(prelude)
            continue
        if prelude.startswith(":root") or prelude in BOOK_DROPPED_RULES:
            continue
        if prelude.startswith(("@media", "@container")):
            if "prefers-color-scheme" in prelude:
                continue
            out.append(f"{prelude} {{\n{scope_css(body)}\n}}")
            continue
        for d in BOOK_DROPPED_DECLARATIONS:
            body = body.replace(d, "")
        selectors = [s.strip() for s in prelude.split(",")]
        scoped = ", ".join(
            "#pareto" + s if s.startswith(".wrap") else f"#pareto {s}" for s in selectors
        )
        out.append(f"{scoped} {{{body}}}")
    return "\n".join(out)


def mdbook_id(heading):
    """The id mdbook gives a heading: lowercased, with letters, digits, '_' and '-' kept,
    whitespace turned into hyphens and everything else dropped."""
    return "".join(
        "-" if ch.isspace() else ch.lower() if ch.isalnum() or ch in "_-" else "" for ch in heading
    )


def write_book_files(page, data_json):
    style = page[page.index("<style>") + 7 : page.index("</style>")]
    body = page[page.index("</style>") + 8 : page.index('<script src="https://cdnjs')]
    plotly = page[page.index('<script src="https://cdnjs') : page.index("<script>\n")]
    script = page[page.index("<script>\n") + 9 : page.rindex("</script>")]
    palettes = re.findall(r"--c-[a-z0-9]+: #[0-9a-fA-F]+;", style)
    half = len(palettes) // 3  # the light palette, then the same dark one twice
    assert palettes[half : 2 * half] == palettes[2 * half :], "the two dark palettes differ"
    light, dark = " ".join(palettes[:half]), " ".join(palettes[half : 2 * half])
    # The plot and the controls keep the standalone page's dark theme, for contrast, whatever
    # the book's theme; the text around them follows the book.
    panel = next(
        body for prelude, body in css_rules(style) if prelude == ':root[data-theme="dark"]'
    )
    panel = " ".join(
        d.strip() + ";" for d in panel.split(";") if d.strip() and not d.strip().startswith("--bg:")
    )
    css = (
        f"#pareto {{ {BOOK_THEME_VARIABLES} {light} }}\n{BOOK_DARK_THEMES} {{ {dark} }}\n"
        f"#pareto .top {{ {panel} color: var(--ink); }}\n"
        + scope_css(style)
        + "\n"
        + BOOK_EXTRA_CSS
    )
    # mdbook wraps a Markdown heading's text in a link to its own anchor, which carries the
    # hover cue and the click-to-link; the page's headings are HTML, so they get the same.
    body = re.sub(
        r'<h([2-5]) id="([^"]+)">(.*?)</h\1>',
        r'<h\1 id="\2"><a class="header" href="#\2">\3</a></h\1>',
        body,
    )
    # References to a note's sections link to its chapter in the book; the standalone page shows
    # them as text. The ids are the ones mdbook gives the note's headings. The zero-knowledge
    # note is the default; `data-note` names another, by its key in NOTE_CHAPTERS, whose values
    # are the source file beside this one and the chapter's path from the page's directory.
    # `data-section` is a numbered section of the note, or a heading's id written with its `#`.
    NOTE_CHAPTERS = {
        "zk": ("zk-fiat-shamir-with-aborts.md", "kishu/zk-fiat-shamir-with-aborts.html"),
        "kishu-arithmetization": ("kishu-arithmetization.md", "kishu/arithmetization.html"),
        "kishu-made-of": ("kishu-made-of.md", "kishu/made-of.html"),
        "kishu-circuits": ("kishu-circuits.md", "kishu/circuits.html"),
        "hinoki-arithmetization": ("hinoki-arithmetization.md", "hinoki/arithmetization.html"),
        "hinoki-measurements": ("hinoki-measurements.md", "hinoki/measurements.html"),
        "tanuki": ("tanuki.md", "tanuki.html"),
        "hardware-wallets": (
            "hardware-wallets.md",
            "../zoodles/spend-authorization/hardware-wallets.html",
        ),
        "spend-authorization": ("spend-authorization.md", "../zoodles/spend-authorization.html"),
        "auth-slhdsa": ("auth-slhdsa.md", "../zoodles/spend-authorization/slh-dsa.html"),
        "kishu-soundness": ("kishu-soundness.md", "kishu/kishu-soundness.html"),
        "auth-bonsai": ("auth-bonsai.md", "../zoodles/spend-authorization/bonsai.html"),
        "auth-blincs": ("auth-blincs.md", "../zoodles/spend-authorization/blincs.html"),
        "security-floors": (
            "security-floors.md",
            "../security-analysis/lattice-security-floors.html",
        ),
        "hash-based-soundness": (
            "hash-based-soundness.md",
            "../security-analysis/hash-based-soundness.html",
        ),
    }
    note_ids = {
        name: {
            m.group(1): mdbook_id(f"{m.group(1)} {m.group(2)}")
            for m in re.finditer(
                r"^#{2,4} (\d+(?:\.\d+){0,2})\.? (.+)$",
                (HERE / source).read_text(),
                flags=re.M,
            )
        }
        for name, (source, _) in NOTE_CHAPTERS.items()
    }

    def note_link(m):
        name = m.group(1) or "zk"
        target = NOTE_CHAPTERS[name][1]
        if sec := m.group(2):
            target += sec if sec.startswith("#") else "#" + note_ids[name][sec]
        return f'<a href="{target}">{m.group(3)}</a>'

    body = re.sub(
        r'<span class="noteref"(?: data-note="([a-z-]+)")? data-section="([\w.#-]*)">(.*?)</span>',
        note_link,
        body,
    )
    lines = [ln for ln in body.split("\n") if ln.strip() and not ln.strip().startswith("<h1>")]
    html = (
        '<link rel="stylesheet" href="pareto.css">\n'
        + '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family='
        + DOUBLE_STRUCK_FONT.replace(" ", "+")
        + '&display=swap">\n'
        + "\n".join(lines)
        + "\n"
        + plotly.strip()
        + '\n<script src="pareto-data.js"></script>\n<script src="pareto.js"></script>\n'
    )
    assert "<h1" not in html and "\n\n" not in html
    assert script.count("const DATA = /*DATA*/;") == 1
    js = (
        "(function (DATA) {\n"
        "if (!DATA) { document.getElementById('selfcheck').textContent = 'The page\\'s data, pareto-data.js, did not load.'; return; }\n"
        + script.replace("const DATA = /*DATA*/;\n", "")
        + "})(window.PARETO_DATA);\n"
    )
    (HERE / "pareto-book.html").write_text(html)
    (HERE / "pareto.css").write_text(css)
    (HERE / "pareto.js").write_text(js)
    (HERE / "pareto-data.js").write_text("window.PARETO_DATA = " + data_json + ";\n")


# Fill the markers: pareto.html always from the model; the tracked files only with `--fill`,
# and otherwise the run fails on a stale value, as it does on a failed guard. `--figures`
# lists every figure and guard.
fill = "--fill" in sys.argv
if "--figures" in sys.argv:
    for name, value in FIGURES.items():
        print(f"{name} = {value}")
    for name, (text, _) in GUARDS.items():
        print(f"guard {name}: {text}")
    for app, configuration in KISHU_ZK_ALPHA.items():
        print(f"kishu zk optimum {app}: {configuration}")
    for floor, bases in DEVICE_VECTOR_CANDIDATES.items():
        for base, vector in bases.items():
            print(f"wallet vector at floor {floor}, base {base}: {vector}")
    for route, candidates in FIXED_BASE_WINDOW_CANDIDATES.items():
        for name, costs in candidates.items():
            for windows, cost in costs.items():
                print(f"{name} in {windows} windows, {route.value} route: {cost} doodads with zk")
    for field in AND_LOGIC_ARITHS:
        for windows, cost in and_logic_window_candidates(field).items():
            print(f"fixed_base_full in {windows} windows, {field.value}: {round(cost)}")
used, marked, stale, stale_guards, dangling, marker_led = set(), set(), [], [], [], []
for name in PROSE_FILES:
    path = HERE / name
    text = path.read_text()
    if name.endswith(".md"):
        # CommonMark starts an HTML block at a line beginning with `<!--`, even inside a
        # paragraph, which would render the rest of the paragraph literally.
        marker_led += [
            f"{name}:{n}"
            for n, line in enumerate(text.split("\n"), 1)
            if line.lstrip().startswith("<!--")
        ]
    new = filled_guards(filled(text, used), marked)
    stale += [
        (name, m.group(1), m.group(2), n.group(2))
        for m, n in zip(MARKER.finditer(text), MARKER.finditer(new))
        if m.group(2) != n.group(2)
    ]
    stale_guards += [
        (name, m.group(1), m.group(2), n.group(2))
        for m, n in zip(GUARD_MARKER.finditer(text), GUARD_MARKER.finditer(new))
        if m.group(2) != n.group(2)
    ]
    if text.count("<!--guard:") != text.count("<!--/guard-->"):
        dangling.append(name)
    if name == "pareto-template.html":
        data_json = json.dumps(data, separators=(",", ":"))
        stamped = new.replace(MODEL_COMMIT_MARKER, model_commit_sentence())
        (HERE / "pareto.html").write_text(stamped.replace("/*DATA*/", data_json))
        write_book_files(stamped, data_json)
    if fill and new != text:
        path.write_text(new)
for name, figure, old, new in stale:
    print(f"{name}: fig:{figure}: {old!r} -> {new!r}", file=sys.stderr)
for name, names, old, new in stale_guards:
    print(f"{name}: guard:{names}: {old!r} -> {new!r}; the guard now reads:", file=sys.stderr)
    for n in names.split(","):
        print(f"    {n}: {GUARDS[n][0]}", file=sys.stderr)
failed = [f"{name}: {text}" for name, (text, holds) in GUARDS.items() if not holds]
for text in failed:
    print(f"guard no longer holds: {text}", file=sys.stderr)
if unused := set(FIGURES) - used:
    print(f"figures not used in any file: {', '.join(sorted(unused))}", file=sys.stderr)
unmarked = sorted(set(GUARDS) - marked)
if unmarked:
    print(f"guards with no marked sentence in any file: {', '.join(unmarked)}", file=sys.stderr)
for name in dangling:
    print(f"{name}: unbalanced guard markers", file=sys.stderr)
for where in marker_led:
    print(
        f"{where}: a marker starts the line, which Markdown renders as an HTML block",
        file=sys.stderr,
    )
if (stale or stale_guards) and not fill:
    print(
        f"{len(stale)} stale figures and {len(stale_guards)} stale guard markers in the tracked files; run `python pareto-model.py --fill` to update them",
        file=sys.stderr,
    )
if failed or unmarked or dangling or marker_led or ((stale or stale_guards) and not fill):
    sys.exit(1)
pre = [p for p in points if not p["pq"]]
post = [p for p in points if p["pq"] and p["zk"] is not True and p["floor"] == 128]
post_zk = [p for p in points if p["pq"] and p["zk"] is not False and p["floor"] == 128]
print(
    f"{len(points)} points after pruning {pruned} dominated within their family: {len(pre)} Pedersen-IPA with {sum(p['frontier'] for p in pre)} on its frontier, "
    f"{len(post)} post-quantum with {sum(p['frontier'] for p in post)} on its frontier, "
    f"{len(post_zk)} post-quantum zero-knowledge with {sum(p['frontier'] for p in post_zk)}; wrote pareto.html"
)

for p in sorted(
    [p for p in points if p["frontier"] and p["floor"] != 147],
    key=lambda p: (p["pq"], p["hashes"].value, p["bytes"]),
):
    print(
        f"  {p['family'].value:10} {p['label']}: {p['bytes']:,} B, prover {p['prover']:.3g}, atoms {p['accumulation']}, gates {p['gates']:,}"
    )
