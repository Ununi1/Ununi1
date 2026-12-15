# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Original two-sided offset method by seafire (@Ununi1).
"""R104. Rational constants for the reflected prime-products sieve.
GPT-6 (OpenAI Codex) for seafire. See R104-integral.md for all dependencies.
"""
from R87Bounds import c3q, logq, Q, S
from math import factorial

m=Q(25,128)
rho=Q(19,96)
j=Q(57,64)
h=(1+m)/2
assert rho< Q(1,5)
assert j-3*m/2==h
assert j-3*rho/2==3*rho
a=4*m-3*rho
assert a>0 and h<4*a and h-m-a==Q(55,256)
extra=2*(rho-m)**3/(rho**2*(h-m-a)**2)
assert extra==Q(64,3276075)
assert j/rho-Q(7,2)==1 and j/m-Q(7,2)==Q(53,50)

def exp_neg_gamma():
    # The trapezoid for 1/x on [n,b] overestimates its integral by <=1/(8n^2).
    n=10**4
    H=sum(Q(1,i) for i in range(1,n+1))
    L0,L1=logq(2)
    g0=H-4*(L1+logq(5)[1])-Q(1,2*n)
    g1=H-4*(L0+logq(5)[0])-Q(1,2*n)+Q(1,8*n*n)
    assert 0<g0<g1<1
    return (sum((-g1)**i/factorial(i) for i in range(20)),
            sum((-g0)**i/factorial(i) for i in range(21)))

def floorq(z,d):
    scale=10**d
    return Q((z*scale).__floor__(),scale)

def upq(z,d):
    return -floorq(-z,d)

gl,gh=exp_neg_gamma()
xl,xh=logq(2)
budget=7*gl**2,7*gh**2
U0=4-gl+(4-2/j)*c3q(Q(153,50))[1]
assert 8*gh**2<4*xl
assert 4*xl>7*gh**2
assert 2*xh+xh*xh<7*gl**2
print("e^(-gamma)",float(gl),float(gh),"target",float(budget[0]),float(budget[1]))
print("2 log(2) + log(2)^2 <=",upq(2*xh+xh*xh,9))
print("U0 <=",upq(U0,10),"extra >=",floorq(extra,10))

from R104Integral import certificate
a,b,c=(Q(sum(row[j] for row in certificate),S) for j in range(3))
assert gh-a<Q("0.499587")
assert gh-b<Q("0.493858")
assert gh-(a+b)/2<Q("0.4967225")
assert U0-c-extra<Q("3.375729")
assert 2*Q("3.375729")*xh<Q("4.679755")
assert 2*xh+xh*xh+Q("0.33990988")<7*gl*gl
assert 7*gh*gh<2*xl+xl*xl+Q("0.33990990")
assert 2*xh< Q("3.375729")*xl
print("G0, G1, GU",a,b,c)
print("lambda0, lambda1, lambdaMid (scaled 10^10, rounded up)",
      *(int(upq(x,10)*10**10) for x in (gh-a,gh-b,gh-(a+b)/2)))
print("U * 10^10 (rounded up)",int(upq(U0-c-extra,10)*10**10))
print("2U log(2) < 4.679755")
print("0.33990988 < 7 exp(-2 gamma) - 2 log(2) - log(2)^2 < 0.33990990")
print("Abstract delta=-1 model passed. Not an integer counterexample.")
