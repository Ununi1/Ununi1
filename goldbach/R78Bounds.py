# Model GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
# Exact rational enclosures for the single-mark sieve bounds.
# Python 3 standard library. No numerical libraries or external files.
from fractions import Fraction as Q

D = 24
def logbounds(y):
    assert y >= 1
    x = (y-1)/(y+1)
    lo = sum(2*x**i/i for i in range(1,2*D,2))
    return lo, lo + 2*x**(2*D+1)/(1-x*x)

def coeff(n):
    return 2*sum(Q(1,j) for j in range(1,n+1,2))/(n+1)

def c3hi(y):
    x = (y-3)/(y-1)
    assert 0 <= x <= Q(1,2)
    return sum(coeff(n)*x**(n+1) for n in range(1,D+1)) + 2*x**(D+2)/(1-x)

def c4hi():
    x=Q(1,3)
    mass=sum(coeff(n)*(1-Q(1,3**(j+1)))*x**(n+j+2)/(n+j+2)
             for n in range(1,D+1) for j in range(D+1))
    return mass + x*(2*2*x**(D+2)+2*x**(D+1))/(1-x)

# For convex A and concave log(v-1), integrate the chords over [9/2,5] against dv/v.
l,h = logbounds(Q(10,9))
a,b = 10*h-1,1-9*l
A = a*(1+c3hi(Q(9,2))) + b*(1+c3hi(Q(5)))
B = (10*l-1)*logbounds(Q(7,2))[0]+(1-9*h)*logbounds(Q(4))[0]
z=Q(1,5)
m=Q(25,128)
cap=Q(57,64)
def lower(z):
    return 4*logbounds(Q(103,50))[0]-2/cap*logbounds(z*(cap-5*m/2)/(m*(cap-5*z/2)))[1]-4*A

L=lower(z)
U=4*(1+Q(9,10000)-B)
C3=c3hi(Q(5))
C4=c4hi()
W=L-U*(C3+C4)
gap=W-U*logbounds(Q(554,446))[1]
gapBV=W-4*logbounds(Q(547,453))[1]
old=lower(Q(127,500))-U*c3hi(Q(500,127))
for name,value in [('A_upper',A),('B_lower',B),('L_lower',L),('U_upper',U),('C3_upper',C3),('C4_upper',C4),('W_lower',W),('Theta_lower',2*W/3),('gap_446_lower',gap),('gap_BV_453_lower',gapBV),('old_254_lower',old)]:
    print(name, f'{float(value):.12f}')
assert A<Q(14094,100000) and B>Q(13890,100000)
assert C3<Q(4061,10000) and C4<Q(149,10000)
assert L>Q(22074,10000) and U<Q(3448,1000)
assert Q(22074,10000)-Q(3448,1000)*Q(421,1000)>Q(755,1000)
assert gap>Q(7,1000) and gapBV>0
assert old>Q(26,100)

assert Q(755,1000)-Q(3448,1000)*logbounds(Q(554,446))[1]>Q(7,1000)
assert Q(3448,1000)*logbounds(Q(518,482))[1]<Q(26,100)
