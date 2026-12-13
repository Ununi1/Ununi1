"""R20 integer enclosures for two sieve cutoffs.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
"""
from fractions import Fraction as F


def bounds():
    mesh, scale = 2048, 10**12
    last = mesh * 35 // 4
    lo = hi = [0]*mesh + [scale]*(last-mesh+1)
    blo = bhi = b35 = 0
    c3hi = None
    for k in range(2, 9):
        low = [0]*(last+1)
        high = [0]*(last+1)
        for i in range(k*mesh + 1, last+1):
            j = i - mesh
            low[i] = low[i-1] + lo[j-1] // j
            high[i] = high[i-1] + (hi[j]+j-2) // (j-1)
        lo, hi = low, high
        blo += low[8*mesh]
        bhi += high[8*mesh]
        b35 += low[last]
        if k == 3:
            c3hi = high[4*mesh]
            c35 = high[last//2]
    if not (3490*scale < 1000*blo <= 1000*bhi < 3493*scale
            and 1000*c3hi < 148*scale):
        raise ArithmeticError("Buchstab enclosure failed")
    lower_log = 8*sum(F(1, 2)**(2*j+1)/(2*j+1) for j in range(10))
    penalty = 4 * F('1.148') * F('3.493') - F('4.394')
    if not (lower_log > F('4.394') and penalty < F('11.646')
            and F('.96')*F('3.490')**2 - F('11.646') > F('.046')):
        raise ArithmeticError("R20 comparison failed")
    print("Denominator", scale, "b lower, b upper, c3 upper:", blo, bhi, c3hi)
    lower_log_35 = 8*sum(F(19, 35)**(2*j+1)/(2*j+1) for j in range(12))
    x = F('3.9118')
    if not (F(b35, scale) > x and 4*(1+F(c35, scale)) < F('4.957')
            and lower_log_35 > F('4.8655') and F('1.90')*x > F('4.957')
            and F('.95')*x*x-F('4.957')*x+F('4.8655') > F('.011')):
        raise ArithmeticError("R20 second cutoff failed")
    print("Second cutoff: b lower, c3 upper:", b35, c35)
    print("All rational bounds verified.")


if __name__ == "__main__":
    bounds()
