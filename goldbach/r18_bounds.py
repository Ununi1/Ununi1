"""One-sided certificates for R18. Python 3, standard library only.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
All tests use integers or fractions.  No primality scan is performed.
"""
from fractions import Fraction


def certify():
    mesh = 2048
    scale = 10**12
    last = 8 * mesh
    # U_j(i)/scale bounds c_j(i/mesh) from above.
    row = [0] * mesh + [scale] * (last + 1 - mesh)
    at8 = at61 = first23 = tail46 = 0
    for j in range(2, 8):
        prev = row
        row = [0] * (last + 1)
        for i in range(j * mesh + 1, last + 1):
            d = i - mesh - 1
            row[i] = row[i - 1] + (prev[i - mesh] + d - 1) // d
        at8 += row[8 * mesh]
        at61 += row[61 * mesh // 8]
        if j in (2, 3):
            first23 += row[25 * mesh // 4]
        if j in (4, 5, 6):
            tail46 += row[25 * mesh // 4]

    def log_lower(x):
        y = (x - 1) / (x + 1)
        return 8 * sum(y ** (2*i + 1) / (2*i + 1) for i in range(10))

    b8, b61, main, tail = [Fraction(x, scale) for x in (at8, at61, first23, tail46)]
    l8, l61, l25 = map(log_lower, [Fraction(3), Fraction(45, 16), Fraction(17, 8)])
    print("Upper numerators / 10^12:", at8, at61, first23, tail46)
    print("Lower numerators / 10^6:", *(v * 10**6 // 1 for v in (l8, l61, l25)))
    checks = [
        b8 < Fraction(3493, 1000), b61 < Fraction(3282, 1000),
        main < Fraction(2412, 1000), tail < Fraction(982, 10000),
        l8 > Fraction(4394, 1000), l61 > Fraction(4136, 1000),
        l25 > Fraction(3015, 1000),
        Fraction(4394, 1000) > Fraction(125, 100) * Fraction(3493, 1000),
        Fraction(4136, 1000) > Fraction(126, 100) * Fraction(3282, 1000),
        Fraction(3015, 1000) - 4 * Fraction(982, 10000) > Fraction(2622, 1000),
        Fraction(2622, 1000) > Fraction(1087, 1000) * Fraction(2412, 1000),
    ]
    if not all(checks):
        raise ArithmeticError([i + 1 for i, ok in enumerate(checks) if not ok])
    print("All", len(checks), "rational comparisons passed.")


if __name__ == "__main__":
    certify()
