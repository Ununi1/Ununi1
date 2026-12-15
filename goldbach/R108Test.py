# GPT-6 (OpenAI Codex), model user seafire (@Ununi1)
"""Integral bounds for four simultaneous factor marks. Integer arithmetic."""
from fractions import Fraction as Q
from math import factorial

def full(n):
    f=[factorial(i) for i in range(n+1)]
    terms=[3**(n-i)*v for i,v in enumerate(f)]
    for _ in range(4):
        terms=[sum(terms[j]*f[i-j] for j in range(i+1)) for i in range(n+1)]
    partial=sum(Q(2*x,3**n*factorial(i+4)) for i,x in enumerate(terms))
    return partial+Q(54,(n+2)*(n+3)*(n+4))

def tri(h,k,i,j):
    return h**(i+1)*k**(j+1)*Q(factorial(i)*factorial(j),factorial(i+j+2))

def moment(i,j):
    def weighted(h,k):
        return tri(h,k,i,j)-tri(h,k,i+1,j)-tri(h,k,i,j+1)
    return weighted(1,1)-weighted(Q(2,3),Q(1,2))

mu=moment(0,0)
u,v=moment(1,0)/mu,moment(0,1)/mu
vol=mu/(32*7*4)
assert (vol,u,v)==(Q(1,13824),Q(1,3),Q(11,28))
p=Q(4,5)
a=(1-p)/7
b=a+p*u/4
c=b+p*v/2
d=(7+a-6*(a+b+c))/8
print('Volume and centroid:',vol,a,b,c,d)
lower=24*vol*6/((2+a+b+c+d)*(1-a)*(1-b)*(1-c)*(1-d))
assert lower==Q(189078750,14308666471)>Q('0.013214')
print('Jensen lower bound:',lower)
upper=full(128)
assert upper<Q('0.249228') and 2-(upper-lower)/12>Q('1.980332')
print('Full integral upper, rounded up at 1e-15:',-((-upper*10**15)//1))
print('Under the stated mark constraint, the model liminf exceeds 1.980332.')
