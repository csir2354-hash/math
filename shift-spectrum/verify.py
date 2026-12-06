"""Check the published instance with Python 3.9+ and optionally a Z3 CLI."""
import argparse
import json
import subprocess
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = {119: 164619285601, 123: 312433321201, 131: 65187072721,
            139: 1109576483401, 151: 2157052211161}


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


def check_witness(p, a, d):
    x = (p*p+a)//4
    b = p*p*x
    require(d > 0 and b*b % d == 0, "divisor witness")
    y, rem_y = divmod(b+d, a)
    z, rem_z = divmod(b+b*b//d, a)
    require(rem_y == rem_z == 0 and 0 < x < y < z, "three distinct denominators")
    require(4*x*y*z == p*p*(x*y+x*z+y*z), "cross multiplication")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", help="optional Z3 CLI command or executable path")
    args = parser.parse_args()
    cert = json.loads((HERE / "examples.json").read_text())

    @lru_cache(None)
    def prime(q):
        if q == 2:
            return
        require(q > 2, "invalid prime")
        witness, factors = cert["primes"][str(q)]
        checked_factors(factors, q-1, prime)
        require(pow(witness, q-1, q) == 1, "Lucas power")
        for r, _ in factors:
            require(gcd(pow(witness, (q-1)//r, q)-1, q) == 1, "Lucas order")

    cases = cert["examples"]
    require([r["A"] for r in cases] == list(EXPECTED), "case coverage")
    queries, expected = [], []
    for row in cases:
        p, stop = row["p"], row["A"]
        c = (p+3)//4
        require(EXPECTED[stop] == p and p % 12 == c % 3 == 1, "Tier 3")
        prime(p)
        prime(c)
        shifts = range(3, stop+1, 4)
        require(len(row["x_factorizations"]) == len(shifts), "shift coverage")
        excluded = 0
        for a, fs in zip(shifts, row["x_factorizations"]):
            x = (p*p+a)//4
            b = p*p*x
            checked_factors(fs, x, prime)
            require(gcd(b, a) == 1 and x % p != 0, "factor support")
            factors = fs + [[p, 2]]
            choices = [[q**i for i in range(2*e+1)] for q,e in factors]
            hit = any((b+prod(parts)) % a == 0 for parts in product(*choices))
            require(hit == (a == stop), f"unexpected residue result {p}, {a}")
            if not hit:
                excluded += prod(map(len, choices))
            if args.z3:
                queries.extend(smt_query(a, b, factors))
                expected.append("sat" if a == stop else "unsat")
        check_witness(p, stop, row["d"])
        print(f"p={p}: minimum {stop}; {excluded} smaller-shift divisors excluded")

    pairs = [(241, [61], [(7,482), (11,723)]),
             (313, [79], [(7,626), (231,150916706)]),
             (673, [13,13], [(11,6057), (231,1524106085)])]
    for p, fs, witnesses in pairs:
        require(p % 12 == 1 and prod(fs) == (p+3)//4, "small Tier 3 case")
        for q in [p]+fs:
            require(q % 3 == 1 and all(q%i for i in range(2,isqrt(q)+1)), "small prime")
        for a,d in witnesses:
            check_witness(p,a,d)
    print("All three pairwise examples passed.")
    if args.z3:
        queries.append((HERE / "identities.smt2").read_text())
        expected.extend(["unsat", "unsat"])
        result = subprocess.run([args.z3, "-in"], input="\n".join(queries),
                                text=True, capture_output=True, check=True)
        require(result.stdout.split() == expected, "unexpected Z3 transcript")
        print(f"Z3: {expected.count('unsat')-2} impossible shifts, {len(cases)} attainable minima, "
              "2 symbolic obligations passed.")


if __name__ == "__main__":
    main()



