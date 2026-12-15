# R87. Rational certificates for the five successive marks and the correction.
# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# All bounds point outwards.  Only display uses floating point.
from fractions import Fraction as Q
from math import factorial
from functools import cache

S = 10**14
D = 60
def floor(x):
    return x.numerator//x.denominator
def upper(x):
    return -floor(-x)

# Integer endpoints for S times the polynomial with a small nonnegative tail.
def coefficients(c):
    return tuple((floor(S*t),upper(S*t)) for t in reversed(c))
def bounds(C,x,y):
    lo = hi = 0
    for a,b in C:
        lo = a + lo*x//y
        hi = b + (hi*x+y-1)//y
    return lo,hi+1

# log y = x * P(x^2),  x = (y-1)/(y+1).
lc = coefficients([Q(2,2*j+1) for j in range(D)])
def logq(y):
    assert 1<=y<=5
    x=Q(y-1,y+1)
    a,b=bounds(lc,x.numerator**2,x.denominator**2)
    return Q(a,S)*x,Q(b,S)*x

# c3 = sum a_n x^(n+1), c4 = integral c3(t)/t dt.
a = [Q(0)] + [2*sum(Q(1,j) for j in range(1,n+1,2))/(n+1) for n in range(1,D+1)]
b = [1-Q(1,3**(j+1)) for j in range(D+1)]
c = [Q(0)]*(2*D+3)
for n in range(1,D+1):
    for j in range(D+1):
        c[n+j+2]+=a[n]*b[j]/(n+j+2)
assert 2*S*Q(2,3)**(2*D)/(1-Q(4,9)) < 1
assert 2*S*Q(1,2)**(D+2)/(1-Q(1,2)) < 1
assert 2*S*Q(1,2)*(2*Q(1,2)**(D+2)+Q(1,2)**(D+1))/(1-Q(1,2)) < 1
ac=coefficients([Q(0)]+a)
bc=coefficients(c)

def c3q(v):
    if v<=3:return 0,0
    assert v<=5
    x=Q(v-3,v-1)
    l,h=bounds(ac,x.numerator,x.denominator)
    return Q(l,S),Q(h,S)
def c4q(v):
    if v<=4:return 0,0
    assert v<=6
    x=Q(v-4,v-2)
    l,h=bounds(bc,x.numerator,x.denominator)
    return Q(l,S),Q(h,S)

# exp(-Euler gamma)
def gamma_exp():
    n=10**5
    h=Q(sum(S//j for j in range(1,n+1)),S)
    gl=h-5*(logq(2)[1]+logq(5)[1])-Q(1,n)
    gh=h-5*(logq(2)[0]+logq(5)[0])+Q(n,S)
    assert 0<gl<gh<1
    low=sum((-gh)**j/factorial(j) for j in range(20))
    high=sum((-gl)**j/factorial(j) for j in range(21))
    assert Q(56145,100000)<low<high<Q(56147,100000)
    return low,high

# Ratio functions s -> A(s)/s, B(s)/s.  Integer grid with outward rounding.
M=9000
@cache
def AB(v):
    assert M <= v <= 6*M
    t=Q(v,M)
    l3,h3=c3q(min(t,5))
    l4,h4=c4q(t)
    l,h=logq(max(1,t-1))
    return (floor(S*(1+l3)/min(t,5)),upper(S*(1+h3)/min(t,5)),
            floor(S*(l+l4)/t),upper(S*(h+h4)/t))

def savings(grid):
    assert grid%100==0
    GL=GU=0;count=0
    for i in range(6*grid//100,16*grid//100):
        for j in range(6*grid//100,i):
            # x=i/grid and y=j/grid vary in their cells.
            # v1=(1-x)/(2y)-1,  v2=min((1-x-y)/(2y), (57/64-5(x+y)/2)/y).
            v1=((grid-i)*M+2*j-1)//(2*j)-M
            v2=min((grid-i-j-2)*M//(2*(j+1)),
                  (57*grid-160*(i+j+2))*M//(64*(j+1)))
            if not 2*M<=v1<v2<=6*M:continue
            # Also check lower v1 and cap for the whole cell.
            if grid-i-1<=6*(j+1):continue
            if 7*32*(i+j+2)>=57*grid:continue
            a1,b1,c1,d1=AB(v1);a2,b2,c2,d2=AB(v2)
            count+=1
            den=(i+1)*(j+1)**2
            GU+=2*grid*max(0,a1-b2)//den
            GL+=2*grid*max(0,c2-d1)//den
    return count,Q(GL,S),Q(GU,S)
def c1(a,b,n=5000):
    assert Q(1,5)<b<Q(1,4) and 1-a<4*b
    if a==b:return 0
    area=0
    for i in range(n):
        x=a+(b-a)*Q(i,n)
        v=(1-x)/b
        val=(logq(v-1)[1]+c3q(v)[1])/(x*(1-x))
        area+=upper(S*val)
    return Q(area,n*S)*(b-a)

def base(t):
    m=Q(25,128);cap=Q(57,64);b=Q(57,224)
    assert Q(1,6)<=t<=Q(27,100)
    if t<=m:return 4*logq((1-t)/(2*t))[0]
    z=min(t,b)
    v=4*logq(Q(103,50))[0]-2/cap*logq(z*(cap-5*m/2)/(m*(cap-5*z/2)))[1]
    if t>b:v-=4*logq(t*(1-2*b)/(b*(1-2*t)))[1]
    return v

def lower(a,b,U,loss):
    main=(base(a)+base(b))/2-loss
    debit=c3q(1/b)[1]+c4q(1/b)[1]+(c1(a,b)/2 if a!=b else 0)
    return main-U*debit,debit

try:
    import numpy as np
    from numba import njit
except ImportError:
    np=None
    def njit(f):return f
def make_table():
    entries=[AB(max(M,i)) for i in range(6*M+1)]
    assert all(0<=v<=S for row in entries for v in row)
    return entries if np is None else np.array(entries,dtype=np.int64)
@njit
def cap(g,w):return min(32*(g+w),57*g-96*w)
@njit
def improved(g,w,y,p,top):
    t=cap(g,w)
    if t>top and 64*max(2*w,w+2*y,2*p-w-y)<t:return t
    return top
@njit
def gain4(g,AB):
    L=G=U=n1=n2=n3=0
    for i in range(g//12,25*g//128):
        for j in range(g//16,i):
            assert g-i-1>4*(j+1)
            low=g-i-1>6*(j+1)
            small=6*(i+1)<=g
            if not low and (g-i-1)<=2*(j+1)+6*(g//23):continue
            for k in range(g//23,j):
                cur=(g-i-1)>2*(j+1)+6*(k+1)
                if not low and not cur:continue
                p=i+j+k
                a=max(cap(g,i),cap(g,i+j),cap(g,i+k),cap(g,j+k),cap(g,p))-64*p
                for z in range(max(g//31,a//448),k):
                    v1=max((a*M+64*z-1)//(64*z)-M,M)
                    top=improved(g,i+z+2,j+1,p+z+4,0)
                    top=improved(g,j+z+2,i+1,p+z+4,top)
                    top=improved(g,k+z+2,i+1,p+z+4,top)
                    top=improved(g,j+k+z+3,i+1,p+z+4,top)
                    top=improved(g,i+k+z+3,j+1,p+z+4,top)
                    top=improved(g,i+j+z+3,k+1,p+z+4,top)
                    if top==0:continue
                    v2=min((top-64*(p+z+4))*M//(64*(z+1)),6*M)
                    if not v1<v2:continue
                    den=(i+1)*(j+1)*(k+1)*(z+1)**2
                    if cur:
                        U+=2*g*max(0,AB[v1][0]-AB[v2][1])//den
                        n3+=1
                    if low:
                        gain=2*g*max(0,AB[v2][2]-AB[v1][3])//den
                        L+=gain;n2+=1
                        if small:G+=gain;n1+=1
    return (n1,n2,n3),G,L,U

@njit
def gain3(grid,AB):
    L=G=U=n1=n2=n3=0
    for i in range(grid//14,25*grid//128):
        for j in range(grid//20,i):
            assert grid-i-1>4*(j+1)
            low=grid-i-1>6*(j+1)
            small=6*(i+1)<=grid
            a=max(32*(grid-i-2*j),min(32*(grid-i-j),57*grid-160*(i+j)))
            for k in range(max(grid//21,a//448),j):
                v1=max(M,(a*M+64*k-1)//(64*k)-M)
                top=0
                for w in (j+k+2,i+k+2,i+j+k+3):
                    T=min(32*(grid+w),57*grid-96*w)
                    if T>top and 64*max(2*w,2*(i+j+k+3)-w)<T:
                        top=T
                if not top:continue
                v2=min((top-64*(i+j+k+3))*M//(64*(k+1)),6*M)
                if not v1<v2:continue
                den=(i+1)*(j+1)*(k+1)**2
                U+=2*grid*max(0,AB[v2][2]-AB[v1][3])//den
                n3+=1
                if low:
                    gain=2*grid*max(0,AB[v1][0]-AB[v2][1])//den
                    L+=gain;n2+=1
                    if small:G+=gain;n1+=1
    return (n1,n2,n3),G,L,U

@njit
def pair(g,w,x,y,z):
    t=cap(g,w)
    if 64*max(2*w,w+2*x,w+x+2*y,w+x+y+2*z)<t:return t
    return 0
@njit
def gain5(g,AB):
    L=G=U=n1=n2=n3=0
    for i in range(g//12,25*g//128):
        small=6*(i+1)<=g
        for j in range(g//15,i):
            if g-i-1<=4*(j+1):continue
            ll=g-i-1>6*(j+1)
            for k in range(g//20,j):
                cur=(g-i-1)>2*(j+1)+6*(k+1)
                if not ll and not cur:continue
                p=i+j+k
                a0=max(cap(g,i),cap(g,i+j),cap(g,i+k),cap(g,j+k),cap(g,p))
                for z in range(g//25,k):
                    low=ll and g-i-1>2*(j+k+2)+6*(z+1)
                    if not low and not cur:continue
                    a=max(a0,cap(g,i+z),cap(g,j+z),cap(g,k+z),cap(g,j+k+z),cap(g,i+k+z),cap(g,i+j+z))-64*(p+z)
                    for z5 in range(max(g//37,a//448),z):
                        v1=max((a*M+64*z5-1)//(64*z5)-M,M)
                        w=i+z5+2
                        top=pair(g,w,j+1,k+1,z+1)
                        top=max(top,pair(g,j+z5+2,i+1,k+1,z+1))
                        top=max(top,pair(g,k+z5+2,i+1,j+1,z+1))
                        top=max(top,pair(g,z+z5+2,i+1,j+1,k+1))
                        top=improved(g,i+j+z5+3,k+1,p+z+z5+5,top)
                        top=improved(g,i+k+z5+3,j+1,p+z+z5+5,top)
                        top=improved(g,i+z+z5+3,j+1,p+z+z5+5,top)
                        top=improved(g,j+k+z5+3,i+1,p+z+z5+5,top)
                        top=improved(g,j+z+z5+3,i+1,p+z+z5+5,top)
                        top=improved(g,k+z+z5+3,i+1,p+z+z5+5,top)
                        if top==0:continue
                        v2=min((top-64*(p+z+z5+5))*M//(64*(z5+1)),6*M)
                        if not v1<v2:continue
                        den=(i+1)*(j+1)*(k+1)*(z+1)*(z5+1)**2
                        if cur:
                            U+=2*g*max(0,AB[v2][2]-AB[v1][3])//den
                            n3+=1
                        if low:
                            gain=2*g*max(0,AB[v1][0]-AB[v2][1])//den
                            L+=gain;n2+=1
                            if small:G+=gain;n1+=1
    return (n1,n2,n3),G,L,U


def extra_upper():
    # Right endpoint for log and the first denominator, left for the second.
    m=Q(25,128); r=Q(19,96); c=Q(57,64)
    h=(r-m)/1000
    value=0
    for i in range(1000):
        x=m+i*h; y=x+h
        value+=2*h*logq(c/y-Q(7,2))[0]/(y*(c-Q(5,2)*x))
    assert value>Q(19411,10**7)
    return Q(19411,10**7)

# Order: lower gain through t1=1/6, lower through t1=25/128, upper.
cert=[
    (746235446868,746235446868,687880780814),
    (2438165824853,2617426451530,2682120043343),
    (2022172714140,2120868805517,1451775474789),
    (64404275187,78414829994,242344148158)
]

rows=[
    # a, auxiliary b, lower, restricted exponent, restricted lower
    ('1/6','.233','.8724','.436','.00001'),
    ('.2','.204','.8392','.4385','.0012'),
    ('.23','.23','.6828','.45','.0027'),
    ('.24','.24','.5581','.459','.0009'),
    ('.25','.25','.3992','.4707','.0015'),
    ('.254','.254','.3261','.476','.0004'),
    ('.26','.26','.2023','.4852','.0016'),
    ('.267','.267','.0492','.4965','.0017'),
    ('.268','.268','.0266','.4981','.0008'),
    ('.269','.269','.0038','.4998','.0011'),
    ('.2691','.2691','.0015','.4999','.0002')
]
def verify():
    if not __debug__:raise RuntimeError('Run without -O')
    print('using', 'Python integers' if np is None else 'Numba int64', flush=True)
    # No overflow. See R87 for the count bound.
    for d,g in ((3,9000),(4,2400),(5,1200)):
        assert 2*g*S < 2**63
        assert 2*S*38**(d+1) < 2**63*5**d*factorial(d)
        assert (g//5+1)**(d+1) < 2**63
    table=make_table()
    n,x,y=savings(24000)
    assert (S*x,S*x,S*y)==cert[0]
    print('2',n,cert[0],flush=True)
    for d,g,f in ((3,9000,gain3),(4,2400,gain4),(5,1200,gain5)):
        n,x,y,z=f(g,table)
        print(d,n,(x,y,z),flush=True)
        assert (x,y,z)==cert[d-2]
    g,h=gamma_exp()
    x,y,z=(Q(sum(r[i] for r in cert),S) for i in range(3))
    U=4*(1+c3q(Q(153,50))[1])-g-z-extra_upper()
    ceiling=Q('3.389423')
    d1=Q('.508753'); d2=Q('.505833')
    assert U<ceiling and h-x<d1 and h-y<d2
    print('scaled upper bounds, denominator',S,tuple(upper(S*t) for t in (U,h-x,h-y)))
    for row in rows:
        a,b,bound,r,restricted=map(Q,row)
        assert Q(1,6)<=a<=b<=Q(27,100)
        if a!=b:
            assert b<Q(57,224)
            for t in (a,b,max(a,Q(25,128))):
                assert a<min((1-t)/2,Q(57,64)-Q(5,2)*t)<3*a
        assert Q(1,3)<r<Q(1,2)
        value,_=lower(a,b,ceiling,d1 if a<Q(25,128) else d2)
        tail=value-ceiling*logq((1-r)/r)[1]
        print(str(a),str(b),str(r),floor(value*S),floor(tail*S))
        assert value>bound and tail>restricted
    print('all strict comparisons verified')
if __name__=='__main__':
    verify()
