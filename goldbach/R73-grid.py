# GPT-6 (OpenAI Codex) · Model user seafire (@Ununi1)
"""Exact verifier for R73-grid.md, Python 3.9+, Numba optional for speed."""
from fractions import Fraction as Q
from math import comb, factorial as fac
from pathlib import Path

S = 10**11
W = 10**9
M = 320
K = 8

def zeros(n):
    return [0] * n

def cells(k, m, h, y):
    width = m + 1
    n = zeros(k)
    n[k-1] = m-h
    out = zeros((k+1)*width)
    sums = zeros(1<<k)
    parity = zeros(1<<k)
    card = zeros(1<<k)
    bit = zeros(1<<k)
    parity[0] = 1
    total = 0
    count = 0
    for j in range(1,1<<k):
        i = 0
        while ((j>>i)&1)==0:
            i += 1
        bit[j] = i
        parity[j] = -parity[j ^ (1<<i)]
        card[j] = card[j ^ (1<<i)] + 1
    while True:
        count += 1
        # Cells with a coordinate >= 1/2 carry zero weight.
        if n[k-1] < m//2:
            # Equalise the group which straddles rank h.
            a = n[h-1]
            denominator = 1
            e = 0
            r = h
            rep = 1
            for i in range(k):
                rep = rep+1 if i>0 and n[i]==n[i-1] else 1
                denominator *= rep
                if n[i] == a:
                    e += 1
                elif n[i] < a:
                    r -= 1
                    denominator *= n[i]+1
                else:
                    denominator *= n[i]
            # denominator / e**e is the product bound times the multiplicity.
            denominator *= (a*e+r)**e
            weight = (S*m*e**e)//denominator
            assert weight < 2**62
            total += weight
            assert total < (2**62)//(49*(1<<k))
            value = y[0]
            for j in range(1,1<<k):
                i = bit[j]
                sums[j] = sums[j ^ (1<<i)]+n[i]
                value += parity[j] * y[card[j]*width+sums[j]]
            weight *= (49 if value > 0 else -20)
            for j in range(1<<k):
                out[card[j]*width+sums[j]] += parity[j]*weight
        i = k-2
        tail = n[k-1]+n[k-2]
        while i>=0 and (n[i]+1)*(k-i)>tail:
            i -= 1
            if i>=0:
                tail += n[i]
        if i<0:
            return count,out,total
        n[i] += 1
        for j in range(i+1,k-1):
            n[j] = n[i]
        n[k-1] = tail-(k-i-1)*n[i]

try:
    import numpy as np
    from numba import njit
except ImportError:
    def array(a):
        return a
else:
    @njit
    def zeros(n):
        return np.zeros(n,np.int64)
    cells=njit(cells)
    def array(a):
        return np.asarray(a,dtype=np.int64)

def partitions(k,n):
    a=[1]+[0]*n
    for i in range(1,k+1):
        for j in range(i,n+1):
            a[j] += a[j-i]
    return a[n]

def read(path):
    budget={}
    groups={}
    for row in path.read_text(encoding='utf8').splitlines():
        k,m,b,*ys=map(int,row.split())
        assert 4<=k<=K and M%m==0 and m%2==0
        assert b>0
        budget[k]=budget.get(k,0)+b
        assert budget[k]<=W
        assert len(ys)==(k-1)*(1+(k-1)*(m//2))
        assert max(abs(a) for a in ys)*(1<<k)<2**62
        print('k m b',k,m,b,flush=True)
        for h in range(1,k):
            # AM-GM on the maximising product controls all JIT intermediates.
            for e in range(1,k+1):
                if e==k and (m-h)%k:
                    continue
                assert S*m*e**e < 2**63
                assert Q(m,k)**k*e**e*fac(e)*fac(k-e) < 2**63
            y=[0]*((m+1)*(k+1))
            y[0]=ys[0]
            ys=ys[1:]
            for j in range(1,k):
                y[j*(m+1):j*(m+1)+m//2]=ys[:m//2]
                ys=ys[m//2:]
            n,a,w=cells(k,m,h,array(y))
            assert n==partitions(k,m-h)
            v=groups.setdefault((k,m,h),[0]*len(y))
            for i,x in enumerate(a):
                v[i] += b*int(x)
        assert not ys
    return groups

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out

def spline(n,r,x,d):
    # Irwin-Hall density of n summands at x+d*u on segment r.
    return [sum((-1)**i*comb(n,i)*comb(n-1,j)*(x-i)**(n-1-j)*d**j
                for i in range(r+1))/Q(fac(n-1)) for j in range(n)]

def moments(r,v):
    return (sum(a/Q(j+1) for j,a in enumerate(v))/M,
            sum(a*(Q(r,j+1)+Q(1,j+2)) for j,a in enumerate(v))/M**2)

def verify(groups):
    A=Q(0)
    R=[[Q(0)]*(K-1) for _ in range(M//2)]
    for (k,m,h),v in groups.items():
        t=M//m
        A+=v[0]*spline(k,h,h,0)[0]
        # For S of size j, use the product of the two cube section densities.
        for j in range(1,k):
            for r in range(max(0,h-(k-j)), min(h,j)):
                for w in range(t):
                    x=Q(r)+Q(w,t)
                    p=conv(spline(j,r,x,Q(1,t)),spline(k-j,h-r-1,h-x,Q(-1,t)))
                    for l in range(m//2-r):
                        a=v[(m+1)*j+l]
                        if a:
                            row=R[(l+r)*t+w]
                            for i,u in enumerate(p):
                                row[i]+=m*a*u
    C=A
    U=Q(0)
    for r,row in enumerate(R):
        d,u=moments(r,row)
        C+=d
        U+=2*u
    Q0=C-U
    J=Q(0)
    bounds=[]
    for r,v in enumerate(R):
        v[0] -= 12*U*r/M
        v[1] -= 12*U/M
        # Power coefficients of J(t)-t**2*R(t)/2 in u=M*t-r.
        p=[J]+[Q(0)]*K
        for j,a in enumerate(v):
            p[j]   -= a*r*r/(2*M*M)
            p[j+1] += a*(Q(r,j+1)-r)/M**2
            p[j+2] += a*(Q(1,j+2)-Q(1,2))/M**2
        p=conv(p,[1-Q(r,M),Q(-1,M)])
        J+=moments(r,v)[1]
        # Compare the degree K+1 Bernstein coefficients of t*E(t) and t.
        for i in range(K+2):
            coeff=sum(p[j]*Q(comb(i,j),comb(K+1,j)) for j in range(i+1))
            t=(r+Q(i,K+1))/M
            if t==0:
                assert coeff==0
            else:
                bounds.append(coeff/t)
    assert J==0
    norm=20*S*W
    print('Q floor 1e-6',Q0*10**6//norm)
    print('balanced floor 1e-6',Q(8,9)*U*10**6//norm)
    print('E bounds 1e-6',min(bounds)*10**6//norm,-((-max(bounds)*10**6)//norm))
    assert Q0 >= Q(1005978,10**6)*norm
    assert Q(2447551,10**6)*norm <= Q(8,9)*U <= Q(2447552,10**6)*norm
    assert min(bounds)>=Q(-999001,10**6)*norm
    assert max(bounds)<=Q(2447556,10**6)*norm

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    verify(read(Path(__file__).with_name('R73-grid-input.txt')))
