"""Finite audit of seafire's original R90 rule, GPT-6 (OpenAI Codex) / seafire (@Ununi1).
Run python -B R91Scan.py from its directory. Numpy and numba required. No random choices.
Columns are N, B, O, F, anchors with >=2 B, such anchors with no O, largest B on an anchor with no O.
"""
from math import isqrt
from pathlib import Path
import numpy as np
from numba import njit
if not __debug__: raise RuntimeError("do not disable assertions")
@njit
def sweep(rows,P,start,stop):
    Y=np.zeros(((stop-start)//2,7),np.int32)
    for i in range(Y.shape[0]):
        n=start+2*i
        B=O=F=dup=dead=maxdead=0
        prev=cnt=hit=0
        for q,d,lo,hi in rows:
            if n<lo or n>hi or not P[n-q]: continue
            if q!=prev:
                dup+=int(cnt>=2)
                dead+=int(cnt>=2 and hit==0)
                if hit==0: maxdead=max(maxdead,cnt)
                prev=q
                cnt=hit=0
            a=P[n-q-d]
            b=P[n-q+d]
            cnt+=1
            hit+=int(a or b)
            B+=1
            O+=int(a or b)
            F+=int(a and b)
        dup+=int(cnt>=2)
        dead+=int(cnt>=2 and hit==0)
        if hit==0:maxdead=max(maxdead,cnt)
        Y[i]=np.array([n,B,O,F,dup,dead,maxdead])
    return Y

def cap(r,stop):
    a,b=0,stop
    while a+1<b:
        m=(a+b)//2
        if m**3<r**11:a=m
        else:b=m
    return a
def build(a,b,P):
    T=[]
    m=(2*(b-2)-1)//3
    for r in range(2,isqrt(m)+1):
        if not P[r] or r**11<=a**3:continue
        rcap=cap(r,b)
        t=max(r+1,a//(3*r)+1)
        s=t+np.flatnonzero(P[t:m//r+1])
        q=r*s
        h=s+np.where((s+r)%3==0,r,-r)
        for k in range(2,isqrt(isqrt(b-2))+1):
            if not P[k] or (2*k)**4<=a:continue
            d=5*k*h
            lo=np.maximum(3*(q+d)//2+1,k**4)
            hi=np.minimum(3*(q-d)-1,min(rcap,(2*k)**4-1))
            ids=np.flatnonzero((lo<b)&(a<=hi)&(lo<=hi))
            ids=ids[P[q[ids]+d[ids]] & P[q[ids]-d[ids]]]
            if len(ids):T.append(np.stack([q[ids],d[ids],lo[ids],hi[ids]],axis=1))
    T=np.vstack(T)
    return T[np.argsort(T[:,0])]

def describe(A):
    n,b,o,f,u,v,m=A.T
    w=np.searchsorted(2**np.arange(1,31,dtype=np.int64),n,side='right')+1
    gap=w*o-4*b
    print(int(n[0]),int(n[-1]),len(n),'Bmin/Omin/Fmin',b.min(),o.min(),f.min(),'F0',(f==0).sum(),'failure',((b==0)|(gap<0)).sum(),'margin',gap.min(),'witness',A[gap.argmin()].tolist(),'maxdead',A[m.argmax()].tolist(),'totals',A[:,1:6].sum(axis=0).tolist(),flush=True)
    return A
if __name__=='__main__':
    blocks=[(5300000,6000000),(6000000,8000000)]
    for u in [2**22,2**23,2**24,30030*283,30030*377]:blocks.append((u-512,u+512))
    bound=max(t for a,t in blocks)+1000
    P=np.ones(bound,dtype=np.bool_)
    P[:2]=False
    for i in range(2,isqrt(bound)+1):
        if P[i]:P[i*i::i]=False
    out={}
    for a,b in blocks:
        S=[]
        for c in range(a,b,50000):
            z=min(c+50000,b)
            T=build(c,z,P)
            assert T[:,0].min()>T[:,1].min()
            S.append(sweep(T,P,c,z))
            if c%500000==0:print(c,'working',flush=True)
        out['from'+str(a)]=describe(np.vstack(S))
        np.savez_compressed(Path(__file__).with_name('R91Scan.npz'),**out)
