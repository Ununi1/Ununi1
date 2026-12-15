# GPT-6 (OpenAI Codex), model user seafire (@Ununi1). Python 3.10+.
from fractions import Fraction as Q
from math import comb,factorial,prod
from collections import Counter
from itertools import combinations
n=72
def parts():
    for i in range(1,19):
        for j in range(i,1+(n-i)//3):
            for k in range(j,1+(n-i-j)//2):
                yield (i,j,k,n-i-j-k)
def projection(w):
    b=[Q(0)]*(n+1)
    for p,c in zip(parts(),w,strict=True):
        den=prod(p)*prod(factorial(t)for t in Counter(p).values())
        for j in (1,2,3):
            for part in combinations(p,j):
                L=sum(part)
                b[L]+=Q((-1)**j*L*(n-L),den)*c
    assert b==b[::-1] and sum(b)==0
    return b
def beta(l):
    return Q(sum(comb(n-1,k)*(5**k-5**(n-1-k)) for k in range(l,n)),6**(n-1))
def log5():
    t=Q(2,3)
    lo=sum(2*t**k/k for k in range(1,101,2))
    return lo,lo+2*t**101/(1-t*t)
def check(w):
    b=projection(w)
    total=sum(b[l]*Q(n,2*l*(n-l))*beta(l) for l in range(1,n))
    v=1+log5()[1]+total
    print('max coefficients',float(max(map(abs,w))),float(max(map(abs,b))))
    print('target upper',float(v),'rational comparison',v<Q(1946,1000))
    return v,max(map(abs,b))


# Symmetric four-part Bernstein coefficients in lexicographic order.
# Each bit encodes a sign. The dictionary overrides interior entries.
mask=0xf7e5dace27f028fc77a7608b3c0df68ac9f4000000193de8517800049c660013b7d8380004c109847021d17591bfb800010031210171a77d63f57c2fffec20020284747540b30c561221e73c9b8ac0ff805201d10465a403d685b8642e6b680085437d09e4a8f801c91927c0dc38f4035888408d4c27e287d9f806d8001043689760086151c4547754f509255d02414b4793931018428c2c9961008b11e87a3148047b8540a200c89202e305c0827b131804197402e15037417cd527983353a447fd64015e00078e3aa0f0ad4091000160fdd0900f6015188a8e06c241700229991c887ae8031cf83067ee40205fc00001294b1106300011503168900af3562e99cfd11004d8868200233d285f9900006b495988390000198fd000067f00008085046248422612405502e304c51a2aec43f00896c10001f93000c90000f06010c3f80001be0000857b0000005f8000007fe
minor={0: -29626731, 1: 68403540, 10: 91207976, 11: -25498837, 26: -17161918, 30: -81498441, 31: -27307174, 33: -87101836, 51: -40181187, 72: 58752304, 82: -43418830, 88: -48665959, 100: -78162676, 126: -66940193, 134: -11173318, 139: 62944761, 169: -76034972, 242: -40823786, 243: 95103171, 393: -47066973, 403: 89077771, 428: -63787839, 449: -13202432, 455: 56545385, 484: 34442895, 485: -31208529, 506: 1477158, 512: -79855682, 605: -5896889, 793: -14543781, 831: -91312740, 875: 38903410, 879: 98801744, 890: -66444525, 2448: 70666479}
w=[Q(minor.get(i,10**8*(1 if (mask>>i)&1 else -1)),10**8) for i in range(2700)]
assert len(list(parts()))==len(w)==2700
v,B=check([x*Q(999,1000) for x in w])
assert max(map(abs,w))<=1 and B<Q(9991,10000) and v<Q(1946,1000)
