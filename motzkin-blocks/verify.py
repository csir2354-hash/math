"""Exact regression checks and optional Z3 proof obligations for the note."""
from math import isqrt
from pathlib import Path
from subprocess import run
import argparse


def check(ok, message):
    if not ok:
        raise ValueError(message)


def motzkin(limit):
    values = [1, 1]
    for n in range(2, limit+1):
        v, r = divmod((2*n+1)*values[-1]+3*(n-1)*values[-2], n+2)
        check(r == 0, "Motzkin recurrence")
        values.append(v)
    return values


def central(limit):
    values = [1, 1]
    for n in range(2, limit+1):
        v, r = divmod((2*n-1)*values[-1]+3*(n-1)*values[-2], n)
        check(r == 0, "central trinomial recurrence")
        values.append(v)
    return values


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--z3", help="Z3 executable")
    args = parser.parse_args()
    limit = 5000
    m, t = motzkin(limit), central(limit)
    interior = edges = offsets = 0
    for p in range(3, 100, 2):
        if any(p%i == 0 for i in range(2, isqrt(p)+1)):
            continue
        k, shift = 1, p
        while shift <= limit:
            if p >= 5:
                for n in range(1, (limit+2)//shift+1):
                    j = n-1
                    adjacent = j*m[j-1] if j else 0
                    predicted = -adjacent - (t[j] if shift%3 == 2 else 0)
                    check((m[n*shift-2]-predicted)%p == 0, (p,k,n))
                    offsets += 1
            for s in range(1,k+1):
                if p == 3 and s > 1:
                    continue
                w = p**(s-1)
                d = shift//w
                mod = p**s
                if s <= 2:
                    check(t[w] % mod == 1, "unweighted specialization")
                for n in range(min(d-3,limit-shift)+1):
                    check((m[n+shift]-t[w]*m[n])%mod == 0,(p,k,s,n))
                    interior += 1
                n = d-2
                if shift+n <= limit:
                    unit = 1 if w == 1 else (2 if w%3 == 1 else -1)
                    diff = m[n+shift]-t[w]*m[n]
                    check(diff%mod == (-w*unit)%mod != 0,(p,k,s,"edge"))
                    edges += 1
            k,shift = k+1,shift*p
    print(f"PASS: {offsets} offset comparisons; {interior} prefix comparisons; {edges} first defects.")
    if args.z3:
        script = (Path(__file__).parent/"checks.smt2").read_text()
        # The path recurrence uniquely defines the first 29 integer values.
        # Search for a violation of the p=5,k=s=2 prefix or of its exact boundary.
        commands = ["(reset)", "(set-logic QF_LIA)"]
        for i in range(29):
            commands.append(f"(declare-const m{i} Int)")
        commands += ["(assert (= m0 1))", "(assert (= m1 1))"]
        for i in range(2,29):
            commands.append(f"(assert (= (* {i+2} m{i}) (+ (* {2*i+1} m{i-1}) (* {3*(i-1)} m{i-2}))))")
        tests = [f"(distinct (mod (- m{25+i} m{i}) 25) {e})" for i,e in enumerate([0,0,0,5])]
        commands += ["(assert (or "+" ".join(tests)+"))","(check-sat)"]
        result = run([args.z3,"-in"],input=script+"\n"+"\n".join(commands),
                     text=True,capture_output=True,check=True)
        check(result.stdout.split() == ["unsat"]*4, result.stdout)
        print("Z3: 4 unsat (support, boundary, derivative numerator, exact p=5 block).")


if __name__ == "__main__":
    main()
