# R98. Directed rational bounds, GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Dependencies: R87Bounds.py. Run R92Joint.py first for the imported six-level inputs.
from R87Bounds import Q,S,base,logq,c1,c3q,c4q,floor,upper
from functools import cache
import sys
if not __debug__:raise RuntimeError("run without -O")

U=Q('3.380115')
loss0=Q('.5003935')
loss1=Q('.498088')
m=Q(25,128)
a=Q(1,6)
x0=Q('.216')
z=Q('.268')
j=Q(57,64)
cross=Q('.235')
crossS=Q(291,1280)
H=Q(121,32)
g=96000
def split(t,kind):
    if kind=='S':return min((H+t)/7,Q(4,5)-t)
    return min((H+t)/7,3*(1-t)/4)
def check():
    assert Q(39,160)==(3-2*j)/5
    for kind,k,y1 in [('S',crossS,Q('.24')),('M',cross,z)]:
        assert (H+k)/7==split(k,kind)==(Q(4,5)-k if kind=='S' else 3*(1-k)/4)
        assert (k*g).denominator==1
        # Each inequality is affine on each side of k. Test both endpoints.
        for t in (x0,k,y1):
            T=split(t,kind)
            for level in [Q('.545'),T]:
                assert Q('.545')<T<Q('.575')
                R=level-t
                v=2*level-1
                b=(2*j-2*level)/3
                y=Q(1,5) if kind=='S' else (1-t)/4
                d=1-level
                assert 0<v<b<R and Q(39,16)*level+Q(17,8)*b<2
                assert y<=R-v and 2*t<level and a<R<3*a
                assert (R+2*v)/3<=b and 4*v/3<b
                assert y<t<2*y and 2*y<d<3*y and 3*y+d>=1 and y+2*d>1 and 3*t<1
                assert d>Q(2,5) and 6*y>1
                assert 3*level/2<1
                if kind=='S':
                    assert R/2<y and Q('.45')-R/2>t and Q('.45')+2*t<1 and level+t<=Q('.8')
                else:
                    assert level/3<R and level/3<=y
                    assert Q('.455')-level/3>t and Q('.455')+2*t<1 and t+4*level/3<=1
            B=(j-T)/3
            assert 0<B<Q(1,6) and 2*B<T-t<4*B
        for t in (x0,Q(39,160)):
            assert (j-t)/6<Q(1,6)
            assert (j+t)/2>Q('.545')
    for t in (Q(1,4),z):
        assert t*(split(t,'M')-t)>Q('.075') and t**3*(1-3*t)>Q('.0037')
    print('budgets OK')
def primitive(x,y,k,r):
    # Upper bound for integral 2/(t*(k-r*t)) dt, x<=y.
    return (2/k)*logq(y*(k-r*x)/(x*(k-r*y)))[1]

def chain(kind,t):
    T=split(t,kind);R=T-t;B=(j-T)/3
    return R/B
@cache
def correction(kind):
    # Cumulative upper bound for the c3 part at every knot, denominator S*g.
    vals={int(x0*g):0}
    for i in range(int(g*x0),int(g*(Q('.24') if kind=='S' else z))):
        u,v=Q(i,g),Q(i+1,g)
        l,r=split(u,kind),split(v,kind)
        h=chain(kind,u)
        assert h>=chain(kind,v)
        extra=2*(j-min(l,r))*c3q(h)[1]/((r-v)*(j-v)*u)
        assert extra>=0
        vals[i+1]=vals[i]+upper(S*extra)
    return vals
@cache
def boundG(x,kind='M'):
    if x<=x0:return base(x)
    assert (x*g).denominator==1 and x<=z
    k=cross if kind=='M' else crossS
    w=min(x,k)
    main=base(x0)-primitive(x0,w,H/7,Q(6,7))
    if x>k:
        main-=primitive(k,x,Q(3,4),Q(7,4)) if kind=='M' else primitive(k,x,Q(4,5),2)
    main-=Q(correction(kind)[int(g*x)],S*g)
    if x>Q(1,4):
        assert kind=='M'
        main-=(4*x-1)**4/(192*Q('.0037')*Q('.075'))
    return main
def direct(x,kind='M'):
    assert x>=Q(1,5)
    return boundG(x,kind)-loss1-U*(c3q(1/x)[1]+c4q(1/x)[1])
def aux(x,b,kind='M'):
    assert a<=x<b<=Q('.244') and b>Q('.2') and 1-x<4*b
    debit=c3q(1/b)[1]+c4q(1/b)[1]+c1(x,b,12000)/2
    return (boundG(x,kind)+boundG(b,kind))/2-(loss0 if x<m else loss1)-U*debit
def fee(s,t):
    return U*logq(t*(1-s)/(s*(1-t)))[1]
def f(t):return 4*t*(1-t)
def weighted(n=24000):
    first,last=n//6,int(n*z)
    V={i:boundG(Q(i,n)) for i in range(first,last+1)}
    D={i:Q(floor(S*direct(Q(i,n))),S) for i in range(n//5,last+1)}
    for p in range(202,245,2):
        b=Q(p,1000)
        k=int(n*b)
        C=c3q(1/b)[1]+c4q(1/b)[1]
        total=0
        for i in range(k-1,first-1,-1):
            x=Q(i,n)
            if 1-x>=4*b:break
            w=(1-x)/b
            assert 3<w<5
            total+=upper(S*(logq(w-1)[1]+c3q(w)[1])/(x*(1-x)))
            v=(V[i]+V[k])/2-(loss0 if x<m else loss1)-U*(C+Q(total,2*n*S))
            D[i]=max(D.get(i,Q(0)),Q(floor(S*v),S))
    D[first]=max(D[first],Q(floor(S*aux(a,Q('.244'))),S))
    for i in range(last-1,first-1,-1):D[i]=max(D[i],D[i+1])
    for i in range(first+1,last+1):
        cost=fee(Q(i-1,n),Q(i,n))
        D[i]=max(D[i],D[i-1]-Q(upper(S*cost),S))
    low=f(a)*D[first]+sum((f(Q(i,n))-f(Q(i-1,n)))*D[i] for i in range(first+1,last+1))
    x=Q('.2808')
    R=D[last]-fee(z,x)
    assert R>0
    tail=f(x)*R-f(z)*D[last]+4*U*(x-z)
    total=low+tail
    print('weighted',n,floor(S*D[first]),floor(S*D[last]),floor(S*low),floor(S*tail),
          floor(S*total),floor(S*(total-Q(7,3))))
    assert total>Q('.66963551') and total-Q(7,3)>Q('-1.663698')
    return total
def rows():
    for b,kind in [(Q('.24'),'S'),(Q('.244'),'M')]:
        M=aux(a,b,kind)
        C=c3q(1/b)[1]+c4q(1/b)[1]+c1(a,b,12000)/2
        assert M>(Q('.90218') if kind=='M' else Q('.89857'))
        print('central',kind,floor(S*boundG(b,kind)),upper(S*C),floor(S*M))
    for t,k in [('.23','.45'),('.24','.46'),('.25','.47'),('.26','.48'),('.268','.49'),('.2791','.499'),('.28','.499'),('.2805','.4996'),('.2808','.49999')]:
        x,b=Q(t),Q(k)
        y=min(x,z)
        H1=direct(y)-fee(y,x)
        H2=H1-fee(b,Q(1,2))
        assert H2>0
        if x==Q('.2808'):assert H1>Q('.000545') and H2>Q('.000409')
        print('row',x,b,floor(S*H1),floor(S*H2))
    print('z',floor(S*boundG(z)),upper(S*c3q(1/z)[1]),upper(S*fee(z,Q('.2808'))))
if __name__=='__main__':
    check()
    rows()
    if '--short' not in sys.argv:weighted()
