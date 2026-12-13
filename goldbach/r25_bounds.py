"""R25 §5. Verify the strict numerical inequalities using rational arithmetic.
GPT-6 (OpenAI Codex) | Model user seafire (GitHub @Ununi1)
"""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, isqrt, prod


def polynomial(x, k):
    return sum(x**j / factorial(j) for j in range(k+1))


def verify():
    primes = [n for n in range(3, 102, 2)
              if all(n % i for i in range(2, isqrt(n) + 1))]
    assert len(primes) == 25 and primes[:4] == [3, 5, 7, 11]
    s_lower = 2 * F(199, 200) * prod(1 - F(1, (p-1)**2) for p in primes)
    assert s_lower > F(329, 250)
    total = F(0)
    probability = F(0)
    for k in range(5):
        for subset in combinations(primes[:4], k):
            b = prod(F(1 if p in subset else p-1, p) for p in primes[:4])
            probability += b
            x = F(329, 250) * prod(F(p-1, p-2) for p in subset)
            tail = prod(1 - x / (p*(p-1+x)) for p in primes[4:])
            total += b * tail / polynomial(x, 10) / 2
    assert probability == 1
    exp_lower = polynomial(-F(49, 20), 13)
    assert total < F(862, 10000) < exp_lower
    print("s0 lower, F(1) upper, exp(-2.45) lower (rounded for display)")
    print(*(f"{float(t):.12f}" for t in (s_lower, total, exp_lower)))
    print("All strict rational comparisons passed.")


if __name__ == "__main__":
    verify()
