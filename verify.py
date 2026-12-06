"""Check the published instance with Python 3.9+ and optionally a Z3 CLI."""
import argparse
import json
import subprocess
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 8759182157881


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checked_factors(factors, number, prime):
    bases = [q for q, e in factors]
    require(len(set(bases)) == len(bases), "duplicate prime")
    require(all(2 <= q <= number and e >= 1 for q, e in factors), "invalid factor")
    require(prod(q**e for q, e in factors) == number, "factor product")
    for q in bases:
        prime(q)


def smt_query(a, b, factors):
    # Boolean variables encode reachable residues, one row per prime power.
    # Work BACKWARDS from each residue using modular inverses. In contrast,
    # the ordinary checker below enumerates actual integer divisors.
    lines = ["(reset)", "(set-logic QF_UF)"]
    for r in range(a):
        lines.append(f"(define-fun s0_{r} () Bool {'true' if r == 1 else 'false'})")
    for i, (q, e) in enumerate(factors, 1):
        inverses = {pow(q, -j, a) for j in range(2*e + 1)}
        for r in range(a):
            prior = sorted({r * v % a for v in inverses})
            args = " ".join(f"s{i-1}_{j}" for j in prior)
            lines.append(f"(declare-const s{i}_{r} Bool)")
            lines.append(f"(assert (= s{i}_{r} (or {args})))")
    lines.extend([f"(assert s{len(factors)}_{-b % a})", "(check-sat)"])
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", help="path or command name of the Z3 executable")
    args = parser.parse_args()
    cert = json.loads((HERE / "certificate.json").read_text())

    @lru_cache(None)
    def prime(q):
        if q == 2:
            return
        require(q > 2, "invalid prime")
        witness, factors = cert["primes"][str(q)]
        checked_factors(factors, q-1, prime)
        require(pow(witness, q-1, q) == 1, "Lucas power")
        for r, _ in factors:
            require(gcd(pow(witness, (q-1)//r, q) - 1, q) == 1, "Lucas gcd")

    require(cert["p"] == P and P % 12 == 1, "Tier 3 residue")
    prime(P)
    c = (P + 3) // 4
    prime(c)
    require(c % 3 == 1, "Tier 3 divisor condition")
    require([a for a, fs in cert["rows"]] == list(range(3, 164, 4)), "shift coverage")
    total = 0
    queries = []
    expected = []
    for a, fs in cert["rows"]:
        x = (P*P + a) // 4
        b = P*P*x
        checked_factors(fs, x, prime)
        require(gcd(a, b) == 1 and x % P != 0, "coprimality")
        factors = fs + [[P, 2]]
        choices = [[q**i for i in range(2*e + 1)] for q, e in factors]
        hits = 0
        for powers in product(*choices):
            if (prod(powers) + b) % a == 0:
                hits += 1
        require((hits > 0) == (a == 163), f"divisor test at {a}")
        if a < 163:
            total += prod(map(len, choices))
            require(any((r*r-P) % a == 0 for r in range(a)), "square test")
        if args.z3:
            queries.extend(smt_query(a, b, factors))
            expected.append("sat" if a == 163 else "unsat")
    x, y, z = cert["solution"]
    require(4*x-P*P == 163 and 0 < x < y < z, "witness order")
    require(4*x*y*z == P*P*(x*y+x*z+y*z), "witness equality")
    print(f"Tier 3 verified. All {total} divisors for A <= 159 excluded. Minimum A = 163.")
    if args.z3:
        result = subprocess.run([args.z3, "-in"], input="\n".join(queries),
                                text=True, capture_output=True, check=True)
        require(result.stdout.split() == expected, "unexpected Z3 transcript")
        print("Z3 finite residue obligations: 40 unsat, 1 sat.")


if __name__ == "__main__":
    main()
