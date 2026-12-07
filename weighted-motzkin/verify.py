"""Check the first disagreement using an independent walk recurrence."""
import argparse
from pathlib import Path
import subprocess


def predicted(p, s, d, a, b):
    if b % p == 0:
        return None
    if s == 1:
        return d-2, 0
    if p == 2:
        if a % 2 == 0:
            return 2*d-2, (0 if s == 2 else s-1)
        if s % 2:
            return 2*d-2, s-2
    elif s % 2 == 0 and p % 4 == 3 and (a*a-2*b) % p == 0:
        return 2*d-2, s-1
    return d-2, s-1


def walks(a, b, limit, modulus):
    # Nonnegative walks. An up-step has weight 1, a down-step b.
    # For unrestricted returns, condition on the first step and use
    # reflection about height zero: the two nonhorizontal terms agree.
    row = [1]
    m, t = [1], [1]
    for _ in range(limit):
        padded = [0, *row, 0, 0]
        row = [(padded[h]+a*padded[h+1]+b*padded[h+2]) % modulus
               for h in range(len(row)+1)]
        m.append(row[0])
        # First-return factorization: T(z)=1/(1-a*z-2*b*z^2*M(z)).
        n = len(m)-1
        t.append((a*t[-1]+2*b*sum(m[i]*t[n-2-i] for i in range(n-1))) % modulus)
    return m, t


def verify():
    counts = [0,0,0]
    for p in (2,3,5,7,11):
        powers = []
        k = 1
        while p**k <= 250:
            for s in range(1,k+1):
                powers.append((k,s))
            k += 1
        limit = max(p**k+2*p**(k-s+1)+8 for k,s in powers)
        modulus = p**max(s for _,s in powers)
        for a in range(-1,p+1):
            for b in range(-p,p+1):
                m,t = walks(a,b,limit,modulus)
                for k,s in powers:
                    w, shift, d = p**(s-1), p**k, p**(k-s+1)
                    mod = p**s
                    answer = predicted(p,s,d,a,b)
                    end = limit-shift if answer is None else answer[0]
                    first = next((i for i in range(end+1)
                                  if (m[shift+i]-t[w]*m[i])%mod), None)
                    if answer is None:
                        if first is not None: raise AssertionError((p,k,s,a,b,first))
                        if (t[w]-pow(a,w,mod)) % mod:
                            raise AssertionError(("global multiplier",p,k,s,a,b))
                        counts[0] += 1
                    else:
                        n,v = answer
                        if first != n or (m[shift+n]-t[w]*m[n]) % p**(v+1) == 0 or (m[shift+n]-t[w]*m[n]) % p**v:
                            raise AssertionError((p,k,s,a,b,first,answer))
                        counts[1 if n==d-2 else 2] += 1
    return counts


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--z3")
    args=parser.parse_args()
    print("Walk checks (global cases sampled, ordinary edges, delayed edges):", verify())
    if args.z3:
        out=subprocess.run([args.z3,str(Path(__file__).with_name("checks.smt2"))],
                           check=True,capture_output=True,text=True)
        if out.stdout.split()!=["unsat"]*5: raise RuntimeError(out.stdout)
        print("Z3: five symbolic obligations passed.")
