# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Original two-sided offset method by seafire (@Ununi1).
"""R104-large. Rational certificate for the positive three-prime term."""
from fractions import Fraction as Q

def log_bound(x,k=24):
    z=(x-1)/(x+1)
    assert 0<=z<=Q(1,3)
    lo=sum(2*z**(2*i+1)/(2*i+1) for i in range(k))
    return lo,lo+2*z**(2*k+1)/((2*k+1)*(1-z*z))

a,b=log_bound(Q(2))
U=Q("3.375729")
bound=U*(4*(b-Q(1,2))-a*a/4+b**3/24)
assert bound<Q("2.249423")
print("Upper bound times 10^12 (rounded up)",int(bound*10**12)+1)

n=10000
aux=0
for i in range(1,n+1):
    x=Q(1,3)+Q(i,6*n)
    lo,_=log_bound(2-2*x,8)
    aux+=int(10**14*lo/(x*(1-x)))
lo=Q(aux,6*n*10**14)
check=U*(4*(b-Q(1,2))-lo)
assert check<Q("2.248909")
print("Direct right endpoints, times 10^12 (rounded up)",int(check*10**12)+1)
assert 2*Q(1,3)+4*Q(1,9)-Q(3,4)==Q(13,36)
# Alternating logarithm through degree 12, geometric series through u^24.
lo=2*sum(Q((-1)**(i-1),i*(i+2*j+1)*3**(i+2*j+1))
         for i in range(1,13) for j in range(13))
best=U*(4*(b-Q(1,2))-lo)
assert best<Q("2.248872")
print("Alternating polynomial bound, times 10^12 (rounded up)",int(best*10**12)+1)
print("Verified.")
