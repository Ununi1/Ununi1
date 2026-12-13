"""R42. Exact rational enclosure, no floating-point primality assumptions.
Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
"""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def prime(n: int) -> bool:
    return n >= 2 and all(n % a != 0 for a in range(2, isqrt(n) + 1))


def local(p: int, n: int) -> F:
    # Numerators of V*W and U*Z after clearing their common factor.
    vw = uz = 0
    for j in range(p):
        a, b = 32 * (30 * j) ** 2, 18 * (30 * j) ** 2
        roots = {a % p, (n - b) % p}
        vw += (p - len(roots | {0})) * (p - len(roots | {n}))
        uz += (p - len(roots)) * (p - len(roots | {0, n}))
    return F(vw, uz)


def optimum(p: int) -> F:
    return 1 + F(p - 1, (p - 2) * (p * p - 4 * p + 2))


def main():
    ps = [n for n in range(7, 90) if prime(n)]
    prefix = prod(optimum(p) for p in ps)
    tail = sum(F(1, 30 * (72 + r)) for r in range(1, 30) if gcd(r, 30) == 1)
    assert len(ps) == 21
    assert F(10965, 10000) < prefix < F(109658, 100000)
    assert tail < F(310, 100000)
    assert F(109658, 100000) / (1 - F(310, 100000)) < F(11, 10)
    print("prefix =", prefix)
    print("upper bound for tail sum =", tail)
    print("1.0965 < C* < 1.10")
    for p in ps:
        # The three types are 0, twice a square and twice a nonsquare.
        nr = next(a for a in range(1, p) if pow(a, (p - 1) // 2, p) == p - 1)
        m = (p - 1) + (p - 2) * (p - 3)
        assert local(p, 0) == 1 - F(p - 3, m)
        assert 1 <= local(p, 2) <= optimum(p) - F(1, p ** 3)
        assert local(p, 2 * nr % p) == optimum(p)
    print("21 local checks x 3 residue types passed")


if __name__ == "__main__":
    main()

