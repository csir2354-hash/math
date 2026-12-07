"""Check the all-orders 2-adic result against exact ordered-partition counts."""
from math import gcd

from verify import ordered_partitions


def v2(x):
    if x == 0:
        raise ValueError("a zero difference does not have a finite valuation")
    x = abs(x)
    return (x & -x).bit_length() - 1


def main():
    # The upper endpoint leaves two terms after every tested starting index.
    row = ordered_partitions(520)[::2]
    terms = tails = ties = 0
    for order in range(1, 65):
        row = [b - a for a, b in zip(row, row[1:])]
        suffix = 0
        for n in reversed(range(len(row))):
            suffix = gcd(suffix, row[n])
            early, late = 2*n+1, 3*order+2
            expected = min(early, late)
            actual = v2(row[n])
            if early == late:
                assert actual > expected
                ties += 1
            else:
                assert actual == expected
            terms += 1
            if n+1 < len(row):
                assert v2(suffix) == expected
                tails += 1
    print(f"Checked {terms} exact differences, {tails} suffix gcds, "
          f"and {ties} equal-exponent cases; orders 1 through 64.")


if __name__ == "__main__":
    main()
