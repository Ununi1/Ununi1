"""Exact cycle model. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Needs R104Bounds.py and its dependencies. Use Python without -O."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod
if not __debug__: raise RuntimeError("execute without -O")
from R104Bounds import logq,gl,gh
a,b=logq(2)
c,d=logq(Q(601,399))
assert 0<c<d<1
assert (1+b)**2-(1-d)**2<Q('2.518215')<Q('2.521893')<8*gl**2
assert 4*a>8*gh**2
print("s3 bounds scaled by 1e9", ((1+a)**2-(1-c)**2)*10**9//1,
      -(-((1+b)**2-(1-d)**2)*10**9//1))
def parts(n,cap):
    if not n:
        yield ()
        return
    for j in range(min(n,cap),0,-1):
        for p in parts(n-j,j):
            yield (j,)+p
def audit(n):
    # Integer counts by conjugacy class. For small m use actual floor cuts.
    bound=min(3*n//5,n-2-399*n//1000)
    moments=Counter()
    one=two=f3=f2=0
    for p in parts(n,n):
        cnt=Counter(p)
        mul=factorial(n)//prod(j**k*factorial(k)for j,k in cnt.items())
        f=(-1)**len(p)*(1-sum(n<3*j and 1000*j<=399*n for j in p))
        assert abs(f)<=1
        def add(i,left,label,num):
            if i==len(keys):
                moments[label]+=mul*f*num
                return
            j=keys[i]
            for t in range(1+min(left//j,cnt[j])):
                add(i+1,left-j*t,label+(j,)*t,num*comb(cnt[j],t))
        keys=sorted(cnt)
        add(0,bound,(),1)
        if 3*p[-1]>n:
            one+=mul;f3+=mul*f
        if 2*p[-1]>n:
            two+=mul;f2+=mul*f
    assert all(x==0 for x in moments.values())
    # Recurrence by the length of the cycle containing element 1.
    from functools import cache
    @cache
    def rec(m,v):
        if not m:return (1,1,0)
        u=w=h=0
        for j in range(n//v+1,m+1):
            x,y,z=rec(m-j,v)
            cnt=factorial(m-1)//factorial(m-j)
            u+=cnt*x;w-=cnt*y;h-=cnt*(z+int(n<3*j and 1000*j<=399*n)*y)
        return u,w,h
    for v,t,e in [(3,one,f3),(2,two,f2)]:
        x,y,z=rec(n,v)
        assert (x,y-z)==(t,e)
    print(n,"mark cap",bound,"marked patterns",len(moments),"s3",Q(n*n*(one*one-f3*f3),factorial(n)**2))
for m in [10,13,16,18,20,21,23,25]:
    audit(m)
