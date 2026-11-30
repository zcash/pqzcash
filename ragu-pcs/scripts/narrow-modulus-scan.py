#!/usr/bin/env python
"""Whether Akita's estimator certifies a commitment matrix at the 32-bit modulus for the bound
that Kishu's zero-knowledge mask puts on a step's masked response, by the mask's width.

The masked bound is the one the model uses (masked_log_beta_inf in pareto-model.py): the
extraction slack, the tail cut, the mask's width alpha, the challenge's weight, and the
step's norm at its digits' largest magnitude, 4 for tribits and 1 for bits. For each floor,
magnitude, and step length the script prints the widest alpha of its grid whose bound the
estimator certifies at the 32-bit modulus, with the cheapest matrix there, and the same for
the 64-bit modulus at the page's alpha for comparison. A matrix is a module rank and a ring
degree; its cost is rank + log2(degree) / 2 field multiplications a digit.

Usage, in a checkout of Akita with the estimator's examples built
(cargo build --release -p akita-sis-estimator --examples):
    python scripts/narrow-modulus-scan.py AKITA_CHECKOUT > estimates/narrow-modulus-scan.tsv
"""

import math
import subprocess
import sys

EXTRACTION_SLACK, MASK_TAIL, CHALLENGE_L1 = 160, 14, 20
QUANTUM_BITS_A_BLOCK = 0.265
ALPHAS = (48, 40, 32, 24, 16, 12, 8, 6, 4, 3)
DEGREES = (512, 1024, 2048)
MAX_RANK = 8


def block(estimator, family, degree, rank, width, bound):
    out = subprocess.run(
        [estimator, "--family", family, "--d", str(degree), "--rank", str(rank)]
        + ["--width", str(width), "--coeff-linf-bound", str(bound)],
        capture_output=True,
        text=True,
    )
    if out.returncode:
        return 0.0  # the estimator refuses a bound that is not below the modulus
    return float(out.stdout.strip().split("\n")[-1].split(",")[12])


def cheapest(estimator, family, floor, log_n, log_bound):
    """The cheapest (cost, rank, degree) certified at the floor, or None."""
    need, best = math.ceil(floor / QUANTUM_BITS_A_BLOCK), None
    for degree in DEGREES:
        for rank in range(1, MAX_RANK + 1):
            if (
                block(estimator, family, degree, rank, 2**log_n // degree, math.ceil(2**log_bound))
                >= need
            ):
                cost = rank + math.log2(degree) / 2
                if best is None or cost < best[0]:
                    best = (cost, rank, degree)
                break
    return best


def masked_log_bound(alpha, magnitude, log_n):
    return math.log2(EXTRACTION_SLACK * MASK_TAIL * alpha * CHALLENGE_L1 * magnitude) + log_n / 2


def main():
    estimator = sys.argv[1] + "/target/release/examples/sis_estimator_once"
    print("floor\tmagnitude\tlog_n\tfamily\talpha\tlog_bound\tcost\trank\tdegree")
    for floor in (128, 147):
        for magnitude in (4, 1):
            for log_n in (15, 20, 21, 22, 23):
                reference = masked_log_bound(ALPHAS[0], magnitude, log_n)
                found = cheapest(estimator, "q64", floor, log_n, reference)
                assert found, (floor, magnitude, log_n)
                cost, rank, degree = found
                print(
                    f"{floor}\t{magnitude}\t{log_n}\tq64\t{ALPHAS[0]}\t{reference:.2f}\t{cost}\t{rank}\t{degree}"
                )
                for alpha in ALPHAS:
                    bound = masked_log_bound(alpha, magnitude, log_n)
                    found = cheapest(estimator, "q32", floor, log_n, bound)
                    if found:
                        cost, rank, degree = found
                        print(
                            f"{floor}\t{magnitude}\t{log_n}\tq32\t{alpha}\t{bound:.2f}\t{cost}\t{rank}\t{degree}"
                        )
                        break
                else:
                    print(f"{floor}\t{magnitude}\t{log_n}\tq32\t-\t-\t-\t-\t-")


if __name__ == "__main__":
    main()
