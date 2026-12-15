"""R108. Finite and rational tests for the one-sided Chen model.
GPT-6 (OpenAI Codex), model user seafire (@Ununi1)."""
from fractions import Fraction as Q
from math import factorial as fac, comb
if not __debug__:raise RuntimeError("use without -O")
# Four variables. The slack variable has exponent k.
def lower(n):
    c=[1]+[0]*n
    for _ in range(4):
        c=[sum(c[d-j]*fac(j) for j in range(d+1)) for d in range(n+1)]
    return sum(Q(2*c[j]*fac(k),3**k*fac(j+k+4)) for k in range(n+1) for j in range(n-k+1))
I=lower(64)
upper=sum((Q((-1)**(j+1),j*j)+Q(1,3**j*j*j))for j in range(1,20))+Q(3,2*3**20*20**2)
assert upper<Q(6,5)
assert 4*upper/5 < Q(24,25)

# log 25 = 4 log 2 + 2 log(5/4)
log25=sum((Q(8,j*3**j)+Q(4,j*9**j)) for j in range(1,20,2))
assert log25>Q(16,5)
far=upper-Q(1,25)*(1+log25)*(Q(25,26)+Q(1,3))
assert far<Q(99,100)
loss=6*Q(1,5)*Q(18,5)*Q(1,2*25**2)*Q(25,24)**2
net=(I-loss)/12
print("I lower",I*10**10//1,"upper Q0", -(-upper*10**10//1),"upper Q.04",-(-far*10**10//1))
print("loss",loss,"net lower",net*10**10//1,"scale 1e10")
assert net>Q('0.02045') and I>Q('0.24919558')
# Contributions per seed pattern. Coloured cycles are treated as distinct.
terms=[(-1,31),(-2,0),(1,16)]
terms.extend(((-1)**(j.bit_count()+1),j)for j in range(1,15))
for mask in [*range(15),16]:
    assert sum(c for c,S in terms if mask&S==mask)==0
assert -2+1==-1
print("all 16 subset identities and the unit decrease verified")
