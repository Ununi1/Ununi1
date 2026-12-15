# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Original two-sided offset method by seafire (@Ununi1).
"""R104-block. Verify exponents and two independent rational bounds."""
from fractions import Fraction as Q

def ln_bounds(x):
    t=(x-1)/(x+1)
    assert 0<t<1
    a=sum(2*t**(2*k+1)/(2*k+1) for k in range(24))
    return a,a+2*t**49/(49*(1-t*t))

a,b,c,d=map(Q,('0.320','0.330','0.185','0.195'))
u,l,t,e=Q('.39'),Q(1,3),Q(7,32),Q(1,10000)
assert a+c>Q(1,2) and d<a
margins=(l-e-b,1-8*e-2*u-d,2-15*e-t-u-b-5*d,2-15*e-2*t*(u-c)-u-b-5*d)
assert min(margins)>0
print('Strict margins',*(str(x) for x in margins))

x0,x1=ln_bounds(b/a)
z0,z1=ln_bounds(Q(78,61))
h=2*(b*b-a*a)*(d-c)+(4*(d*d-c*c)+2*(d-c))*(b-a)
p=Q(4,3)*(d**3-c**3)+(d*d-c*c)-2*(d-c)
assert p<0
C0=h+p*x1
C1=h+p*x0
assert 0<C0<C1

def rect():
    # Local lower corner for the numerator and upper corner for the denominator.
    D=200000
    B=10**18
    assert (b-a)*D==(d-c)*D==2000
    low=high=0
    for i in range(int(a*D),int(b*D)):
        for j in range(int(c*D),int(d*D)):
            s=i+j
            low+=2*B*(2*s-D)*(D+s)//((i+1)*D)
            s+=2
            high+=-((-2*B*(2*s-D)*(D+s))//(i*D))
    return Q(low,B*D*D),Q(high,B*D*D)

def show(label,x,y):
    scale=10**15
    print(label,'*10^15 in',int(x*scale),int(y*scale)+1)

L,H=rect()
assert 0<L<=C0<C1<=H
show('Rectangles',L,H)
show('C',C0,C1)
show('Coefficient per sign',C0*z0/6,C1*z1/6)
assert Q('0.000001144921513')<C0*z0/6<C1*z1/6<Q('0.000001144921514')
print('Verified.')
