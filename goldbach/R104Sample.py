# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Original two-sided offset method by seafire (@Ununi1).
"""R104 late-band cross-check. Plan is R104-plan.txt. No external packages."""
import math
from collections import Counter

def positions(n):
    return range((n+2)//3,2*n//3+1)

def sieve(maximum):
    f = list(range(maximum+1))
    for p in range(2,math.isqrt(maximum)+1):
        if f[p]==p:
            for v in range(p*p,maximum+1,p):
                if f[v]==v:
                    f[v]=p
    return f

def run(n,f):
    A = Counter()
    for u in positions(n):
        v = n-u
        if math.gcd(u,n)!=1:
            continue
        r,s = f[u],f[v]
        if min(r,s)**3<=n or (r==u and s==v):
            continue
        A["L"]+=1
        if r!=u:
            assert f[u//r]==u//r and r<=u//r
            A["B" if s==v else "C"]+=1
        if r*r==u or s*s==v:
            A["Sq"]+=1
            if (r<s and r*r==u) or (s<r and s*s==v):
                A["FirstSq"]+=1
    assert A["L"]==2*A["B"]+A["C"]
    assert A["FirstSq"]<=A["Sq"]<=2*math.isqrt(n)
    return A

def trial(m):
    d=2
    while d*d<=m:
        if m%d==0:
            return d
        d+=1
    return m

def independent(n):
    T = Counter()
    z=math.isqrt(n)
    for x in range(n//3,2*n//3+2):
        if not (n<=3*x<=2*n):
            continue
        y=n-x
        if math.gcd(x,y)!=1:
            continue
        a=x*y
        first=next((j for j in divisors if j>z or a%j==0),z+1)
        if first>z or first**3<=n:
            continue
        b,c=sorted((x,y),key=lambda w:w%first)
        assert b%first==0 and c%first!=0
        assert first<=b//first and trial(b//first)==b//first
        T["L"]+=1
        if b==x:
            if trial(y)==y:
                T["B"]+=1
        if trial(c)!=c:
            T["C"]+=1
        if first**2==b:
            T["FirstSq"]+=1
        if any(math.isqrt(v)**2==v for v in (x,y)):
            T["Sq"]+=1
    return T

cases = set(range(64,3001,2))
for h in [p**3 for p in (17,19,23,29,31,37,41,43,47,53,59,61,67,71)]+[p**2 for p in (97,211,307,503)]:
    cases.update(h+d for d in (-7,-5,-3,-1,1,3,5,7))
f = sieve(max(cases))
divisors=[d for d in range(2,math.isqrt(max(cases))+1) if trial(d)==d]
assert 91+121==212 and 91 in positions(212) and math.gcd(91,212)==1
assert trial(91*121)==7 and 7**3>212>=7**2 and 7**2 not in [91,121]
assert 121==11**2 and trial(121)==11
assert run(212,f)==independent(212)
print("sample 212 91 121",dict(run(212,f)))
total=Counter()
for n in sorted(cases):
    a,b=run(n,f),independent(n)
    assert a==b,(n,a,b)
    total.update(a)
print('n count',len(cases),'max',max(cases),'totals',dict(total))
print('All checks passed. Finite sample only.')
