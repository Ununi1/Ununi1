"""One-sided Chen weight constants in R19, using rational arithmetic.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
Run with Python 3. No packages, files or network access are required.
"""
from fractions import Fraction as F


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def bounds(alpha, beta, mesh=4096, panels=512, scale=10**14):
    if not (F(1, 8) <= alpha < beta <= F(1, 4)
            and 5 * beta > 1 and alpha + 4 * beta > 1):
        raise ValueError("Outside the sieve hypotheses")
    last = ceil_fraction(mesh / beta)
    upper = [None, [0] * mesh + [scale] * (last - mesh + 1)]
    for k in range(2, 5):
        row = [0] * (last + 1)
        for i in range(k * mesh + 1, last + 1):
            d = i - mesh - 1
            row[i] = row[i - 1] + (upper[k-1][i-mesh] + d - 1) // d
        upper.append(row)

    # Positive series for 2 ln(x), x > 1.
    x = (F(1, 2)-alpha) * (F(1, 2)-beta) / (alpha * beta)
    ratio = (x-1) / (x+1)
    main = 4 * sum(ratio**(2*j+1) / (2*j+1) for j in range(12))
    penalty0 = 4 * F(upper[3][last] + upper[4][last], scale)

    # Both factors in the integrand decrease. Use the left endpoint.
    total = 0
    step = (beta - alpha) / panels
    for i in range(panels):
        t = alpha + i * step
        idx = ceil_fraction((1-t) * mesh / beta)
        total += ceil_fraction(2 * step * (upper[2][idx] + upper[3][idx])
                               / (t * (1-t)))
    penalty1 = F(total, scale)
    return main, penalty0, penalty1, main - penalty0 - penalty1


if __name__ == "__main__":
    for a, threshold in [(F(1, 6), F(7, 1000)), (F(21, 125), F(2, 1000))]:
        m, c0, c1, lower = bounds(a, F(47, 200))
        if not lower > threshold:
            raise ArithmeticError("Insufficient margin")
        q = 10**6
        print("alpha =", a, "beta = 47/200. Units: 1/1000000")
        print("main floor, cost ceilings, margin floor:",
              (m*q)//1, ceil_fraction(c0*q), ceil_fraction(c1*q), (lower*q)//1)
        print("Certified strict lower bound:", threshold)
