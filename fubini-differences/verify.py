"""Independent arithmetic check using the first block of an ordered partition."""
from math import comb, gcd

MODULUS = 20736


def ordered_partitions(limit):
    values = [1]
    for size in range(1, limit + 1):
        # Pick the elements outside the first (nonempty) block.
        values.append(sum(comb(size, rest) * values[rest] for rest in range(size)))
    return values


def main():
    last = 160
    even = ordered_partitions(2 * (last + 1))[::2]
    differences = [right - left for left, right in zip(even, even[1:])]
    assert differences[:4] == [2, 72, 4608, 541152]
    assert gcd(*differences[2:]) == 288
    second = [b - a for a, b in zip(differences[4:], differences[5:])]
    assert gcd(second[0], second[1]) == MODULUS
    assert all(d % MODULUS == 12384 for d in differences[4:])
    assert all((even[n] - 6699 - 12384 * (n-4)) % MODULUS == 0
               for n in range(4, len(even)))
    assert even[3 + 72] % MODULUS != even[3] % MODULUS
    for h in range(1, 145):
        assert ((even[4+h] - even[4]) % MODULUS == 0) == (h % 72 == 0)
    print(f"Exact counts through F_{2*(last+1)} agree. "
          "Common divisor 288; constant difference 12384 modulo 20736.")


if __name__ == "__main__":
    main()
