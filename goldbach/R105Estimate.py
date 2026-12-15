# GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
"""Rigorous rational bounds for the lower and upper initial screen estimates."""
from fractions import Fraction as Q
from math import factorial
from decimal import Decimal, localcontext
# The last ratio repeats forever. Ranks are 2k,2(k+1),...
plans={
 17:(4,2130,2607,3142,3733,4377,5160),
 18:(4,1978,2428,2938,3507,4132,4898),
 19:(5,2383,2886,3448,4067,4741,5550),
 20:(5,2205,2677,3212,3806,4457,5246),
 21:(6,2636,3164,3752,4398,5100,5933),
 22:(6,2431,2926,3483,4101,4778,5587),
 23:(6,2267,2731,3260,3850,4502,5289),
 24:(6,2133,2570,3071,3636,4264,5028)}
def upper_log(r):
    # log(r) via 2*atanh((r-1)/(r+1)); all terms positive
    x=(r-1)/(r+1)
    assert 0<x<1
    b=64
    y=2*sum(x**j/j for j in range(1,b,2))+2*x**(b+1)/((b+1)*(1-x*x))
    return Q((y*10**12).__ceil__(),10**12)
def cert(k,*raw):
    a,c,t=Q(1),Q(1),Q(0)
    inc=Q(0)
    qmax=Q(0)
    for j,v in enumerate(raw):
        r=Q(v,1000)
        m=k+j
        z=2*upper_log(r)
        term=r**2*z**(2*m+1)/factorial(2*m+1)
        rat=z*z/((2*m+2)*(2*m+3))
        qmax=max(qmax,rat)
        if j<len(raw)-1:
            c+=2*m*a
            inc+=2*a
            t+=term
        else:
            c+=a*(2*m*r/(r-1)+2*r/(r-1)**2)
            inc+=a*2*r/(r-1)
            t+=term/(1-rat)
        a/=r
    assert 0<t<1
    return c,t/(1-t),inc,qmax
def check():
    for u,params in plans.items():
        c,v,d,q=cert(*params)
        e=v*u*u/4
        hi=Q((e*10**9).__ceil__(),10**9)
        print(u,'cost',round(float(c),8),'upper * 1e9',int(hi*10**9),
              'increment',round(float(d),8),'tail ratio',round(float(q),8))
        assert c<u
        assert hi < (Q(1,8) if u<21 else Q(1,1000))
        assert d<4 and q<Q(1,10)
    # Independent Decimal evaluation of the original infinite expression through 120 terms
    with localcontext() as ctx:
        ctx.prec=50
        for u,params in plans.items():
            k,*raw=params
            t=Decimal(0)
            c=Decimal(1)
            a=Decimal(1)
            for j in range(120):
                r=Decimal(raw[min(j,len(raw)-1)])/1000
                c+=2*(k+j)*a
                a/=r
                m=2*(k+j)+1
                t+=(2*r.ln())**m*r*r/Decimal(factorial(m))
            ci,vi,_,_=cert(*params)
            def dd(x): return Decimal(x.numerator)/x.denominator
            assert abs(dd(ci)-c)<Decimal('1e-42')
            assert t*t.exp()<dd(vi)<t*t.exp()*Decimal('1.001')
            print(u,'decimal independent',round(t*t.exp()*u*u/4,12))
if __name__=='__main__': check()