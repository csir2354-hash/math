"""Verify a minimum two-prime cover of the attainable skipped shifts."""
from math import isqrt, prod
from verify import check_witness, require

listed = {3,27,35,55,63,75,91,99,115,119,123,131,135,139,143,147,151,155}
blocked = {a for a in listed if 3 * isqrt(a//3)**2 == a}
examples = [
    (41113, [19,541], {35:6885893031,91:2624859485,115:22899941,
     119:493356,131:694924364157,135:22474914806,151:22612150,155:1382635000221}),
    (63241, [97,163], {55:1348045156,63:126482,99:12646379228369,
     123:689695784753,139:5547816725,143:47423922628122}),
]
covered = set()
for p, fs, divisors in examples:
    require(p % 12 == 1 and (p+3)//4 == prod(fs), "Tier 3 factorization")
    for q in [p]+fs:
        require(q % 3 == 1 and all(q%i for i in range(2,isqrt(q)+1)), "prime")
    for a, d in divisors.items():
        check_witness(p,a,d)
        covered.add(a)
require(covered == listed-blocked and len(covered) == 14, "coverage")
require({35,63,135} <= covered and 35*63*135 == 3*315**2, "obstruction")
print("18 listed: 4 excluded by the single-shift theorem; 14 witnessed by 2 primes.")
print("No single Tier 3 prime can cover 35,63,135: product = 3 * 315^2.")
for a, q in [(7,7), (15,5)]:
    for r in range(a):
        if (a == 15 and r % 3 != 1) or pow(r,(q-1)//2,q) != q-1:
            continue
        x_mod = r*r*pow(4,-1,a) % a
        d_mod = r*x_mod*pow(2,-1,a) if a == 15 and r == 7 else 2*r
        require((d_mod+r*r*x_mod) % a == 0, "earlier shift witness")
print("All residue cases of the 7 and 15 witnesses passed.")

# If g divides x, every p^i (x/g)^j k below divides B^2=p^4 x^2.
from math import gcd
from itertools import product
from sys import argv
import subprocess

forced = [(7,7,2), (15,5,2), (11,11,3), (39,13,10), (23,23,6), (31,31,4)]
queries = []
for a,q,g in forced:
    allowed = [r for r in range(a) if gcd(r,a) == 1
               and (a % 3 != 0 or r % 3 == 1) and pow(r,(q-1)//2,q) == q-1]
    divisors = [k for k in range(1,g*g+1) if g*g % k == 0]
    # For each residue choose one witness, then ask Z3 for any allowed residue
    # on which the chosen expression violates the divisor congruence.
    queries += ["(reset)", "(set-logic QF_NIA)", "(declare-const r Int)"]
    queries.append("(assert (or "+" ".join(f"(= r {u})" for u in allowed)+"))")
    bad = []
    inv = pow(4*g,-1,a)
    for r in allowed:
        w = r*r*inv % a
        b = r*r*w*g
        ijk = next(((i,j,k) for i,j,k in product(range(5),range(3),divisors)
                    if (pow(r,i,a)*pow(w,j,a)*k + b) % a == 0), None)
        require(ijk is not None, f"uncovered residue {a}, {r}")
        i,j,k = ijk
        monomial = "(* "+" ".join([str(k)]+["r"]*i+[f"(* r r {inv})"]*j+["1"])+")"
        bad.append(f"(and (= r {r}) (distinct (mod (+ (* 4 {monomial}) (* r r r r)) {a}) 0))")
    queries.extend(["(assert (or "+" ".join(bad)+"))", "(check-sat)"])
    print(f"shift {a}: {len(allowed)} negative-character residues covered with g={g}")
if len(argv) == 3 and argv[1] == "--z3":
    res = subprocess.run([argv[2],"-in"],input="\n".join(queries),capture_output=True,
                         text=True,check=True)
    require(res.stdout.split()==["unsat"]*len(forced),"Z3 earlier-shift tables")
    print("Z3: all six earlier-shift tables passed.")
