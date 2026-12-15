"""R91 finite challenges and independent audit. GPT-6 (OpenAI Codex), seafire (@Ununi1).
No reuse of prime mask, shifted tables or inequality transformations from R91Scan.
"""
from math import gcd,isqrt,prod
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("do not disable assertions")
def table(n):
    from array import array
    a=array('I',[0])*(n+1)
    for i in range(2,isqrt(n)+1):
        if a[i]==0:
            for j in range(i*i,n+1,i):
                if not a[j]:a[j]=i
    return a
def run(n,T,detail=False):
    def f(x):return T[x] or x
    def prime(x):return x>1 and not T[x]
    def decomp(x):
        out=[]
        while x!=1:
            z=f(x)
            out.append(z)
            x//=z
        return out
    H=isqrt(isqrt(n))
    ks=[k for k in range(1,H+1) if k*2>H and prime(k)]
    B=O=F=both=singles=double=common=G=A=0
    anchors=defaultdict(list)
    examples={}
    dist=Counter()
    byfac=Counter()
    for p in range(n//3+1,(2*n-1)//3+1):
        if not prime(p):continue
        q=n-p
        if prime(q):
            G+=1
            continue
        r=f(q)
        s=q//r
        if not (r<s and prime(s) and n**3<r**11):continue
        A+=1
        for k in ks:
            d=next(t for t in [s-r,s+r] if t%3==0)
            D=5*k*d
            m,w,x,y=p-D,p+D,q-D,q+D
            if not (n<3*min(m,x) and 3*max(w,y)<2*n and prime(x) and prime(y)):continue
            B+=1
            hit=prime(m) or prime(w)
            O+=int(hit)
            F+=int(prime(m) and prime(w))
            row=(p,r,s,k,D,x,y,m,decomp(m),w,decomp(w))
            anchors[p].append((hit,row))
            if hit:continue
            both+=1
            a,b=f(m),f(w)
            common+=int(gcd(m,w)>1)
            for t in (a,b):byfac[t]+=1
            dist[tuple(sorted([len(row[8]),len(row[10])]))]+=1
            examples.setdefault('basic',row)
            all6=[p,q,x,y,m,w]
            if all(gcd(i,j)==1 for i,j in combinations(all6,2)) and len(set(row[8]+row[10]))==len(row[8]+row[10]) and min(a,b)**5>n**2:
                examples.setdefault('rough',row)
    cnt=Counter((len(v),sum(int(hit)for hit,row in v))for v in anchors.values())
    dom=sum(c for (i,j),c in cnt.items() if i>=2)
    dead=sum(c for (i,j),c in cnt.items() if i>=2 and j==0)
    if dead:
        examples['reuse']=max((v for v in anchors.values() if not any(h for h,r in v)),key=len)
    maxdead=max([i for (i,j) in cnt if not j]+[0])
    res=[n,B,O,F,dom,dead,maxdead]
    print('N B O F dup dead maxdead',res,'A G double-composite shared-factor',A,G,both,common,flush=True)
    assert both==B-O and common==0
    if detail:
        print('omega',sorted(dist.items()),'frequent least factors',byfac.most_common(6))
        for key,val in examples.items():print(key,val)
    return res,examples
if __name__=='__main__':
    data={}
    if len(sys.argv)>1 and sys.argv[1]=='--scan':
        import numpy as np
        for arr in np.load(Path(__file__).with_name("R91Scan.npz")).values():
            n,b,o,f,_,_,m=arr.T
            w=np.array([int(x).bit_length() for x in n])
            for i in [0,len(n)-1,(w*o-4*b).argmin(),m.argmax(),o.argmin()]:
                data[int(n[i])]=arr[i].tolist()
    else:
        for n in [5081026,5237602,5300000,5300002,5300004,5300006,5300008,5300010,5300012,5300014,5300016,5300018]:data[n]=None
    T=table((2*max(data)-1)//3)
    found=set()
    for n,want in data.items():
        ans,ev=run(n,T,not want and (n<=5300000 or not {'rough','reuse'}<=found))
        found.update(ev)
        if want:assert ans==want
        if n in (5081026,5237602):assert ans[1:4]==([214,84,0] if n==5081026 else [191,77,0])
    print('examples',sorted(found),'verified',len(data))
