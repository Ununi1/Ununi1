"""R95. Finite falsification for the original shifts of seafire (@Ununi1).
GPT-6 (OpenAI Codex). No claim of a Goldbach exception. Python 3 standard library.
"""
from math import gcd,isqrt
from itertools import combinations
if not __debug__:raise RuntimeError("enable assertions")
low,high=5000000,6000000
P=bytearray(b'\1')*(2*high//3+1)
P[0]=P[1]=0
for i in range(2,isqrt(len(P)-1)+1):
    if P[i]:P[i*i::i]=bytes((len(P)-1-i*i)//i+1)
K=[k for k in range(1,51) if P[k] and k**4<high and (2*k)**4>low]
def pf(x):
    for h in range(2,isqrt(x)+1):
        if x%h==0:return h,x//h
    return x,1
def both(x,n):
    return n<3*x<2*n and P[x] and P[n-x]
def pair(n,p,r,s):
    q=r*s
    assert n==p+q and n%2==0 and n<3*p<2*n
    assert P[p] and P[r] and P[s] and r<s and r**11>n**3
    d=s-r if (s-r)%3==0 else s+r
    steps=[k for k in K if k**4<=n<(2*k)**4]
    good=[]
    for k in steps:
        D=5*k*d
        if min(3*(q-D)-n,2*n-3*(q+D))<=0 or not(P[q-D] and P[q+D]):continue
        decomp=[pf(x) for x in (p-D,p+D)]
        if all(a<b and P[a] and P[b] and a**5>n**2 for a,b in decomp):good.append((k,D,decomp))
    for u,v in combinations(good,2):
        A=[p,q]+[x+sign*D for _,D,_ in (u,v) for x in (p,q) for sign in (-1,1)]
        if not all(gcd(x,y)==1 for x,y in combinations(A,2)):continue
        if not all(gcd(D,x)==1 for _,D,_ in (u,v) for x in A):continue
        S={c*k*t+e for c in (1,3,5,15) for k in steps for t in (s-r,s+r)
           for e in (0,2*k*k,-2*k*k) if c*k*t+e>0}
        tested={q+sign*D for D in S for sign in (-1,1) if n<3*(q+sign*D)<2*n}
        winners=[x for x in sorted(tested) if both(x,n)]
        return (n,p,r,s,u,v,len(S),len(tested),winners)
def scan(start,stop):
    # Group by the complement, preselecting those with two hit columns.
    for r in range(3,isqrt(2*stop//3)+1,2):
        if not P[r] or r**11<=start**3:continue
        for s in range(r+2,2*stop//(3*r)+1,2):
            q=r*s
            if q<=start//3 or not P[s]:continue
            d=s-r if (s-r)%3==0 else s+r
            D0=[5*k*d for k in K if k**4<stop and (2*k)**4>start and
                start<3*(q-5*k*d) and 3*(q+5*k*d)<2*stop and P[q-5*k*d] and P[q+5*k*d]]
            if len(D0)<2:continue
            for n in range(start,stop,2):
                if n**3>=r**11:break
                if n<3*q<2*n and P[n-q]:
                    v=pair(n,n-q,r,s)
                    if v and not v[-1]:return v
if __name__=='__main__':
    print('original two-column row',pair(5001170,2867503,1213,1759))
    v=scan(low,5100000) or scan(5100000,high)
    print('alternative steps',v)
    if v:
        n=v[0]
        print('other ordered central splits',sum(both(x,n) for x in range(n//3+1,(2*n+2)//3)))
