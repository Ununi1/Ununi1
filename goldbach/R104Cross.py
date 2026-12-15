# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Original two-sided offset method by seafire (@Ununi1).
"""Additional check at midpoints, independent antiderivative for layer 2.
Not used to justify the interval calculation in R104Integral.py."""
from R104Integral import make_primitive,layer,calculate,S
from R87Bounds import Q,c3q,c4q,logq
import numpy as np
m=Q(25,128)
j=Q(57,64)
table=make_primitive()
arr=np.zeros((15,4),dtype=np.int64)

def D_lift(v,upper):
    assert v>=1
    x=min(v,5)
    # derivative of D(v+1) = A(v)/v
    return logq(x)[upper]+c4q(x+1)[upper]+(v-x)*(1+c3q(5)[upper])/5

def actual_switch_2(x):
    s=(1-x)/2
    a=s/6
    b=min(x,Q(25,96)-4*x/3)
    total=Q(0)
    if b<=a:return total
    for l,r,p,t in [(a,min(b,m-x),s,Q(-1,2)),(max(a,m-x),b,j-Q(5,2)*x,Q(-5,2))]:
        if l>=r:continue
        assert x+r<Q(57,224)
        true0=(D_lift(s/l-1,0)-D_lift(s/r-1,1))/s
        true1=(D_lift(p/l+t,1)-D_lift(p/r+t,0))/p
        total+=true0-true1
    return 2*total/x

g=1536
a=0
for i in range(g//22,25*g//128):
    x=Q(2*i+1,2*g)
    z=layer(g,np.array([i]),0,table,arr)
    assert z<=S*actual_switch_2(x)/g
    a+=z
assert a==calculate(g,1,table,0)[1]
print('Layer 2 midpoint bounds',a,'grid',g)

# Independent lower Darboux sums at selected, strictly ordered points.
# The last mark is integrated directly, with no derivative comparison.
from itertools import combinations
from random import Random
from collections import Counter
from math import factorial,prod
from R87Bounds import make_table,M
grid=make_table()

def point_lower(g,ids,kind):
    n=len(ids)
    N=g*(n+1)
    # Coordinate (i + theta_i)/g in each cell, with theta_i decreasing.
    X=[i*(n+1)+n-k for k,i in enumerate(ids)]
    P=sum(X)
    def mx(S):
        p=h=0
        for k,x in enumerate(X):
            if k not in S:
                h=max(h,p+2*x)
                p+=x
        return h
    old=0
    for d in (1,2,3):
        for I in combinations(range(n),d):
            w=sum(X[k] for k in I)
            T=min(32*(N+w),57*N-96*w)
            if 64*max(2*w,w+mx(I))<T:old=max(old,T)
    assert old>64*P
    R=32768
    k=np.arange(1,R,dtype=np.int64)
    b=k*X[-1]
    c=b+X[-1]
    low=np.full_like(k,R*old)
    for d in (1,2):
        for I in combinations(range(n),d):
            w=R*sum(X[j] for j in I)
            hi=w+c
            T=np.minimum(32*(N*R+w+b),57*N*R-96*hi)
            legal=T>64*np.maximum(2*hi,hi+R*mx(I))
            low=np.where(legal,np.maximum(low,T),low)
    u=(M*(old-64*P)*R+64*b-1)//(64*b)-M
    v=M*(low-64*P*R)//(64*c)-M
    u=np.clip(u,M,6*M)
    v=np.clip(v,M,6*M)
    if (n+1+kind)%2:delta=np.maximum(0,grid[v,2]-grid[u,3])
    else:delta=np.maximum(0,grid[u,0]-grid[v,1])
    # Grid endpoints bound the monotone clipped ratio functions.
    # Integral of dt/t^2 on cell k is R*N/(X[-1]*k*(k+1)).
    volume=Q((n+1)**n,prod(X)*prod(factorial(v) for v in Counter(ids).values()))
    return 2*volume*Q(R*N,X[-1])*sum((10**8*int(x))//(int(j)*(int(j)+1)) for x,j in zip(delta,k))/10**8

g=960
rng=Random(104)
for n in (2,3,4,5):
    for kind in (0,1):
        count=0
        for trial in range(50000):
            ids=sorted([rng.randrange(30,187) for _ in range(n)],reverse=True)
            if any((h+kind)%2==0 and 2*sum(i+1 for i in ids[:h])+6*(ids[h]+1)>=g+ids[0]
                   for h in range(n)):continue
            a=layer(g,np.array(ids),kind,table,arr)
            if a<=10:continue
            assert a<=point_lower(g,ids,kind),(n,kind,ids,a)
            count+=1
            if count==5:break
        assert count==5
        print('Layer',n+1,'sequence',kind,'Darboux tests',count)
