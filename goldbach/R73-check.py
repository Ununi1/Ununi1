# GPT-6 (OpenAI Codex) · Model user seafire (@Ununi1)
"""Integer verification of the simplex dual certificate in R73.md.
Python 3.9 or newer. Install NumPy + Numba to accelerate the integer loop.
The mathematical proof uses no floating-point arithmetic and no LP solver.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm
from pathlib import Path

B = 10**14
W = 10**8

def zeros(n):
    return [0] * n

def projection(k, m, y):
    """Accumulate the coefficients of the beta laws. Parts are sorted."""
    out = zeros(m + 1)
    n = zeros(k)
    for i in range(k - 1):
        n[i] = 1
    n[k - 1] = m - k + 1
    sums = zeros(1 << k)
    signs = zeros(1 << k)
    bit = zeros(1 << k)
    signs[0] = 1
    for j in range(1, 1 << k):
        i = 0
        while not ((j >> i) & 1):
            i += 1
        bit[j] = i
        signs[j] = -signs[j ^ (1 << i)]
    count = 0
    while True:
        count += 1
        denominator = 1
        run = 1
        for i in range(k):
            run = run + 1 if i > 0 and n[i] == n[i-1] else 1
            denominator *= n[i] * run
        value = y[0]
        for j in range(1, 1 << k):
            i = bit[j]
            sums[j] = sums[j ^ (1 << i)] + n[i]
            value += signs[j] * y[sums[j]]
        weight = (3 if value > 0 else -1) * ((B * m) // denominator)
        for j in range(1 << k):
            out[sums[j]] += signs[j] * weight
        # Last prefix position still admitting an increment.
        i = k - 2
        total = n[k - 1] + n[k - 2]
        while i >= 0 and (n[i] + 1) * (k - i) > total:
            i -= 1
            if i >= 0:
                total += n[i]
        if i < 0:
            return count, out
        n[i] += 1
        for j in range(i + 1, k - 1):
            n[j] = n[i]
        n[k - 1] = total - (k - i - 1) * n[i]

try:
    import numpy as np
    from numba import njit
except ImportError:
    def array(a):
        return a
else:
    @njit
    def zeros(n):
        return np.zeros(n, np.int64)
    projection = njit(projection)
    def array(a):
        return np.asarray(a, dtype=np.int64)

def partitions(k, m):
    a = [1] + [0] * m
    for r in range(1, k + 1):
        for i in range(r, m + 1):
            a[i] += a[i-r]
    return a[m-k]

def collect(path):
    groups = {}
    budgets = {}
    for line in path.read_text(encoding='utf-8').splitlines():
        k, m, h, *y = map(int, line.split())
        assert 4 <= k <= 8 and k <= m <= 750 and 0 < len(y) <= m + 1
        assert h >= 0
        budgets[k] = budgets.get(k, 0) + h
        assert budgets[k] <= W
        y += [0] * (m + 1 - len(y))
        # Bound every signed 64-bit intermediate in the optional JIT loop.
        H = sum(Q(1, i) for i in range(1, m+1))
        assert max(abs(x) for x in y) * 2**k < 2**63
        assert factorial(k) * Q(m, k)**k < 2**63 and B * m < 2**63
        assert 3 * 2**k * B * H**(k-1) / factorial(k-1) < 2**63
        count, a = projection(k, m, array(y))
        assert count == partitions(k, m)
        print('k, m, partitions:', k, m, count, flush=True)
        v = groups.setdefault(m, [0] * (m+1))
        for j, x in enumerate(a):
            v[j] += h * int(x)
    return groups

def moments(a):
    """Tests 1 and (1-2x) over 0 <= x < 1/2."""
    m = len(a) - 1
    C = U = F = 0
    for j in range(m, -1, -1):
        C += a[j] * U
        U += comb(m-1, j-1) if j else 0
    U = 0
    for j in range(m, -1, -1):
        F += a[j] * j * U
        U += comb(m, j)
    C = Q(C, 2**(m-1) * B * W)
    return C, C - Q(2 * F, m * 2**m * B * W)

def eta(a, M):
    """Exact Bernstein coefficients on [0,1/2], elevated to degree M."""
    m = len(a) - 1
    H = lcm(*range(1, m+2))
    g = []
    total = 0
    for i in range(m+1):
        total += i*a[i]
        g.append((m-i)*(2*total - i*(i+1)*a[i])*(H//(i+1)))
    half = []
    for r in range(m+1):
        b = 1
        u = 0
        for i in range(r+1):
            u += b*g[i]
            b = b*(r-i)//(i+1)
        half.append((u << (m-r)) * comb(m, r))
    denom = 2**(m+1)*m*H*B*W
    diff = [comb(M-m, j) for j in range(M-m+1)]
    for r in range(M+1):
        u = sum(half[i]*diff[r-i] for i in range(max(0, r-M+m), min(m,r)+1))
        yield Q(u, denom*comb(M, r))

def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    groups = collect(Path(__file__).with_name('R73-input.txt'))
    M = max(groups)
    C, F = map(sum, zip(*(moments(a) for a in groups.values())))
    E = [2*(C-F)*Q(i*(i-1),4*M*(M-1))*(1-Q(i-2,2*(M-2))) for i in range(M+1)]
    for a in groups.values():
        E = [u+v for u,v in zip(E, eta(a, M))]
    print('Q lower (1e-6)', F*10**6//1)
    print('balanced endpoint lower (1e-6)', Q(8,9)*(C-F)*10**6//1)
    print('eta lower, upper (1e-6)', min(E)*10**6//1, -((-max(E)*10**6)//1))
    assert F >= Q(1001397, 10**6)
    assert Q(-981436, 10**6) <= Q(8,9)*(C-F) <= 0
    assert min(E) >= Q(-999001, 10**6) and max(E) <= Q(2997001, 10**6)

if __name__ == '__main__':
    main()
