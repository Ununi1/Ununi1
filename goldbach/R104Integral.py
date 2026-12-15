# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Original two-sided offset method by seafire (@Ununi1).
"""R104. Bounds for the last Buchstab integral. GPT-6 for seafire.
Run with python -B -X utf8 R104Integral.py. Requires R87Bounds.py, numpy, numba.
"""
import numpy as np
from numba import njit
from R87Bounds import M,S,make_table

def make_primitive():
    # Trapezoidal sum at each grid point. Error <= h^2/8 away from the
    # exact integral; the only corner of D, 2, is itself a grid point.
    table=make_table()
    assert M==9000 and S==10**14
    out=np.zeros((6*M+1,8),dtype=np.int64)
    for r in (0,1):
        l=h=0
        for i in range(M,6*M+1):
            j=min(i,(5+r)*M)
            a,b=map(int,table[j,2*r:2*r+2])
            if i>M:
                l+=(a+a0)//(2*M)
                h+=(b+b0+2*M-1)//(2*M)
            out[i,r*4:r*4+4]=(l,h,a//M,(b+M-1)//M)
            a0,b0=a,b
    return out

@njit
def primitive(p,q,t,r,upper,table):
    # x = p/t + q/2 - 1. r=0 corresponds to A, r=1 to D.
    u=2*p+(q-2)*t
    v=2*t
    if u<=2*v and r==1:return 0
    assert u>=v
    j=u*M//v
    cap=(5+r)*M
    i=min(cap,j)
    k=r*4
    err=(S+8*M*M-1)//(8*M*M)
    if j>=cap:
        m=u*M-cap*v
        if upper:
            return table[cap,k+1]+((m//v)*table[cap,k+3])+((m%v)*table[cap,k+3]+v-1)//v+err
        return table[cap,k]+(m//v)*table[cap,k+2]+(m%v)*table[cap,k+2]//v-err
    m=u*M-j*v
    if upper:
        return table[i,k+1]+(table[i+r,k+3]*m+v-1)//v+err
    return table[i,k]+table[i+1-r,k+2]*m//v-err

@njit
def piece(a,b,R,p,q,r,table):
    # monotonicity guarantees a nonnegative pointwise improvement
    if b<=a:return 0
    assert 0<a<b and R>0 and p>0
    if p>18*a:return 0
    if r==0:
        a0=primitive(R,0,a,0,False,table)-primitive(R,0,b,0,True,table)
        a1=primitive(p,q,a,0,True,table)-primitive(p,q,b,0,False,table)
        return max(0,a0//R-(a1+p-1)//p)
    a0=primitive(R,0,a,1,True,table)-primitive(R,0,b,1,False,table)
    a1=primitive(p,q,a,1,False,table)-primitive(p,q,b,1,True,table)
    return max(0,a1//p-(a0+R-1)//R)

@njit
def segment(a,b,R,L,p,q,r,slack,table):
    if b<=a:return 0
    if r==0:return piece(a,b,R,p,q,0,table)
    c=min(b,L//3)
    z=piece(a,c,R,p,q,1,table)
    a=max(a,c)
    if a>=b:return z
    # When v_old may drop below 2, revert to pointwise endpoints.
    p-=slack
    if q==1:a=max(a,2*(R-p))
    else:b=min(b,2*(p-R)//3)
    if b>a:z+=piece(a,b,R,p,q,1,table)
    return z

@njit
def layer(g,ids,kind,table,arr):
    # ids are sorted non-increasingly. kind 0 switched, kind 1 original.
    n=len(ids)
    r=(n+1+kind)%2
    old=R=L=0
    den=1
    P=0
    ties=1
    # Upper bound for old level and for numerator of old argument.
    # Lower bound only needs first mark T_1.
    for i in range(n):
        if i>0 and ids[i]==ids[i-1]:ties+=1
        else:ties=1
        den*=ties*(ids[i]+1)
        P+=ids[i]
        for j in range(i+1):
            for k in range(j+1):
                w=ids[i]
                d=1
                if j<i:
                    w+=ids[j];d+=1
                    if k<j:
                        w+=ids[k];d+=1
                if j==i and k!=j:continue
                old=max(old,min(32*(g+w+d),57*g-96*w))
                R=max(R,min(32*(g+w),57*g-96*w))
    R-=64*P
    L=32*(g+ids[0])-64*(P+n)
    slack=R+64*(P+n)-old
    assert L>0 and R>0 and slack>=0
    bottom=(R+5+r)//(6+r)
    top=64*ids[n-1]
    if bottom>=top:return 0
    count=0
    for i in range(n):
        for j in range(i+1):
            w=ids[i]
            d=1
            if j!=i:w+=ids[j];d=2
            lo=32*(g+w)
            hi=57*g-96*(w+d)
            peak=(hi-lo)//2
            if lo*3+hi<=4*old:continue
            B=0;h=0
            for k in range(n):
                if k!=i and k!=j:
                    e=64*(ids[k]+1)
                    B=max(B,h+2*e)
                    h+=e
            lim=min(top,min((114*g-1)//7,64*g-2*B-1,(114*g-2*B-1)//5)-64*(w+d))
            if max(bottom,2*(old-lo))>=min(lim,2*(hi-old)//3):continue
            # Sort by the peak, ensuring disjoint intervals.
            m=count
            while m>0 and arr[m-1,0]>peak:
                for k in range(4):arr[m,k]=arr[m-1,k]
                m-=1
            arr[m,0]=peak;arr[m,1]=lo;arr[m,2]=hi;arr[m,3]=lim
            count+=1
    tot=0
    for i in range(count):
        peak=arr[i,0]
        lo=arr[i,1]
        hi=arr[i,2]
        a=max(bottom,2*(old-lo))
        b=min(arr[i,3],2*(hi-old)//3)
        if i>0:a=max(a,(3*arr[i-1,0]+peak)//4)
        if i+1<count:b=min(b,(3*peak+arr[i+1,0])//4)
        if a>=b:continue
        tot+=segment(a,min(b,peak),R,L,R+lo-old,1,r,slack,table)
        tot+=segment(max(a,peak),b,R,L,R+hi-old,-3,r,slack,table)
    assert tot<=(2**62)//(64*g)
    return (128*g*tot)//den

@njit
def calculate(g,n,table,kind):
    ids=np.zeros(n,dtype=np.int64)
    arr=np.zeros((15,4),dtype=np.int64)
    least=np.array((11,14,20,25,35),dtype=np.int64)
    if n==1:least[0]=22
    if n==2:least[0]=16;least[1]=24
    if n==3:least[0]=14;least[1]=19;least[2]=27
    if n==4:least[0]=14;least[1]=18;least[2]=23;least[3]=30
    if n==5:least[0]=13;least[1]=17;least[2]=22;least[3]=28;least[4]=37
    upper=25*g//128
    h=0
    ids[0]=g//least[0]
    sum1=sum2=count=0
    while h>=0:
        if (h==0 and ids[h]>=upper) or (h>0 and ids[h]>ids[h-1]):
            h-=1
            if h>=0:ids[h]+=1
            continue
        if (h+kind)%2==0:
            p=0
            for i in range(h):p+=ids[i]+1
            if 2*p+6*(ids[h]+1)>=g+ids[0]:
                ids[h]+=1;continue
        if h+1==n:
            v=layer(g,ids,kind,table,arr)
            assert 0<=v<10**14
            if 6*(ids[0]+1)<=g:sum1+=v
            sum2+=v
            count+=1
            assert 0<=sum2<10**15
            ids[h]+=1
        else:
            h+=1
            ids[h]=g//least[h]
    return sum1,sum2,count

grids=(120000,19200,6000,1400,960)
# Original x <= 1/6, original x <= 25/128, switched x <= 25/128.
certificate=(
    (762151946975,762151946975,698008914250),
    (2552400419982,2756841374150,2838637986325),
    (2508148545651,2687464928706,1966855065144),
    (268057285523,370376429743,762542025747),
    (96537799851,183348353774,165053952716),
)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    z=make_primitive()
    for j,g in enumerate(grids,2):
        _,s,c0=calculate(g,j-1,z,0)
        a,b,c1=calculate(g,j-1,z,1)
        row=(a,b,s)
        print('depth',j,'grid',g,'certified integer bounds',row,'prefix counts',c1,c0,flush=True)
        assert row==certificate[j-2]
    print('All five rows reproduced.')
