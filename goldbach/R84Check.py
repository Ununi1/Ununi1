"""R84. Exact rational certificates for log thresholds and a finite identity check.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
No distributional or infinite conclusion is inferred from the finite check.
"""
from fractions import Fraction as Q
from math import isqrt

def log_interval(x, k=48):
    assert x >= 1
    z = (x-1)/(x+1)
    lo = sum(2*z**j/j for j in range(1,2*k,2))
    return lo, lo + 2*z**(2*k+1)/((2*k+1)*(1-z*z))

for b, tol in [(Q(1,2), Q(629,1000)), (Q(3,8), Q(118,1000)),
               (Q(7,20), Q(10,1000))]:
    ratio = 5*b/(1-b)
    lo, hi = log_interval(ratio)
    margin = 1 + lo - tol - Q(99,50)
    assert margin > Q(1,3000)
    print("b", b, "ratio", ratio, "tol", tol, "margin >", margin.numerator*10**7//margin.denominator, "/10^7")

# Test the formal identity after mapping log(p) to an arbitrary integer for each prime.
# A completely additive function replaces log. Its Mangoldt counterpart is
# supported on prime powers. Each trial uses rational weights on a sparse set.
n = 5000
divs = [[] for _ in range(n+1)]
for d in range(1,n+1):
    for v in range(d,n+1,d):
        divs[v].append(d)
mu = [0]*(n+1)
mu[1] = 1
lam = [0]*(n+1)
for d in range(2,n+1):
    mu[d] = -sum(mu[e] for e in divs[d][:-1])
    if len(divs[d]) == 2:
        w = d
        while w <= n:
            lam[w] = d % 13 + 1
            w *= d
D = [sum(lam[e] for e in divs[d]) for d in range(n+1)]
L = 200
assert max(D) < L
marks = [Q(L,L-D[d]) if len(divs[d]) == 2 and 5 < d <= isqrt(n) else Q(0)
         for d in range(n+1)]
coeff = [(L-2*D[d])*(mu[d]+sum(marks[e]*mu[d//e] for e in divs[d]))
         for d in range(n+1)]
for q in range(2,n+1):
    lhs = sum(coeff[d] for d in divs[q])
    rhs = (L-2*D[q])*marks[q]+2*lam[q]+2*sum(marks[e]*lam[q//e] for e in divs[q])
    assert lhs == rhs
print("Finite identity check passed for 2 <= q <=", n)
