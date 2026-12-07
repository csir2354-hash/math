"""Reproduce the lift and verify it against exact differences and a bit-vector proof."""
import argparse
import subprocess
from pathlib import Path
from verify import ordered_partitions


def modes(bits):
    # Return (coefficient, base) after division by the critical power of 2.
    for u in range(1, (bits + 1) // 2 + 1):
        yield (1 << (2*u-2))*u, u**3 * (4*u*u-1)
    for j in range(3, bits+3, 2):
        yield (1 << (j-3))*j, j**3 * ((j*j-1)//8)


def normalized(order, bits, units_only):
    modulus = 1 << bits
    return sum(c * pow(b, order, modulus) for c,b in modes(bits)
               if not units_only or b % 2) % modulus


def lifts(bits):
    residue = 1
    for level in range(4, bits+1):
        if level > 4:
            step = 1 << (level-4)
            children = [r for r in (residue, residue+step)
                        if normalized(r, level, True) == 0]
            assert len(children) == 1
            residue, = children
        assert normalized(residue, level, True) == 0
        yield level, residue


def check():
    classes = dict(lifts(60))
    print("level and exceptional residue:", list(classes.items())[:13])
    row = ordered_partitions(440)[::2]
    checked = 0
    for order in range(1, 86):
        row = [b-a for a,b in zip(row,row[1:])]
        if order % 2 == 0:
            continue
        n = (3*order+1)//2
        scale = 1 << (3*order+2)
        q, rem = divmod(-row[n], scale)
        assert rem == 0
        assert q % (1<<60) == normalized(order, 60, False)
        for level in range(4,min(60,order+4)+1):
            assert (q % (1<<level) == 0) == (order % (1<<(level-3)) == classes[level])
            checked += 1
    print(f"43 exact critical differences and {checked} divisibility tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--z3", help="path to a Z3 executable")
    args = parser.parse_args()
    check()
    if args.z3:
        result = subprocess.run([args.z3,str(Path(__file__).with_name("critical.smt2"))],
                                check=True,capture_output=True,text=True)
        if result.stdout.split() != ["unsat"]*3:
            raise RuntimeError(result.stdout)
        print("Z3: base, inductive step and residue classification verified.")
