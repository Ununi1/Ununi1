# R92. Directed bounds for the improved single-mark sieve.
# GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
# Requires R87Bounds.py, R87Tail.py. No floating point is used in assertions.
from R87Bounds import Q, S, base, logq, c3q, c4q, c1, floor, upper
from R87Tail import U, loss0, loss1, f, fee, m
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

a = Q(1,6)
start = Q(".224")
cross = Q(387,1600)
end = Q(".265")
y = Q(1,5)
h = Q(153,32)
l = Q(4,5)
z = Q(".262")

def level(x):return min((h+x)/9,l-x)

def boundG(x):
    # Upper sum of main costs in the new band and the fourth-order loss.
    assert a<=x<=end
    if x<=start:return base(x)
    p=min(x,cross)
    B=base(start)-18/h*logq(p*(h-8*start)/(start*(h-8*p)))[1]
    if x>cross:B-=2/l*logq(x*(l-2*cross)/(cross*(l-2*x)))[1]
    if x>Q(1,4):B-=(4*x-1)**4/(192*y**4*x*(l-2*x))
    return B

def bound(x,b):
    if x==b:
        assert Q(1,5)<=x<=end
        return boundG(x)-loss1-U*(c3q(1/x)[1]+c4q(1/x)[1])
    assert x<b<=Q(".24") and Q(1,5)<b<Q(1,4) and 1-x<4*b
    assert (1-x)/2<3*x and b<Q(57,224)
    return (boundG(x)+boundG(b))/2-(loss0 if x<m else loss1)-U*(
        c3q(1/b)[1]+c4q(1/b)[1]+c1(x,b)/2)

def check_parameters():
    assert start<cross<Q(1,4)<z<=end
    assert (h+cross)/9==l-cross
    # Quantities affine on both sides of cross, check the three endpoints.
    for x in (start,cross,end):
        T=level(x)
        R=T-x
        d=1-T
        c=(2-Q(7,32)-2*T)/3
        v=2*T-1
        assert T+x<=l
        assert Q(1,2)<T<Q(14,25)
        assert 0<v<c<R and v+R/3<=c
        assert Q(39,16)*T + Q(17,8)*c < 2
        assert T-c+v<Q(1,2)
        assert y<=R-v and 2*x<T and Q(1,6)<R<3*Q(1,6)
        assert R/2<y and Q(".45")-R/2>x
        assert 2*x+Q(".45")<1
        assert d>2*y and 3*y+d>1 and 2*d+y>1 and 3*x<1
        assert x<2*y and d<3*y and T+x+(T+x)/4<=1
        print("level",x,T)
    assert boundG(start)==base(start)

def rows():
    labels=[
      ("1/6",".87817",".4356",".00018"),
      (".23",".68603",".4496",".00039"),
      (".24",".57811",".4575",".00051"),
      (".25",".44932",".467",".00127"),
      (".254",".39077",".4713",".00124"),
      (".26",".29524",".4783",".00086"),
      (".262",".26126",".4808",".00082"),
      (".265",".20815",".4847",".00065"),
      (".275",".03688",".498",".00976"),
      (".276",".01990",".499",".00634"),
      (".277",".00296",".4999",".00160"),
      (".27715",".00042",".49999",".00028")]
    H=bound(z,z)
    for label in labels:
        x,v,r,w=map(Q,label)
        assert a<=x<r<Q(1,2)
        B=bound(x,Q(".24") if x==a else x) if x<=end else H-fee(z,x)
        tail=B-fee(r,Q(1,2))
        assert B>v and tail>w
        print('row',x,r,floor(S*B),floor(S*tail))
    assert boundG(z)>Q("1.12824989146")
    assert c3q(1/z)[1]<Q(".10655368762")
    assert H>Q(".26126137")
    assert fee(z,Q(".27715"))<Q(".260839")
    print("base",floor(S*boundG(z)),upper(S*c3q(1/z)[1]))
    print("quarter",floor(S*boundG(Q(".25"))))
    print("central",floor(S*boundG(a)), floor(S*boundG(Q(".24"))),
        upper(S*(c3q(Q(25,6))[1]+c4q(Q(25,6))[1]+c1(a,Q(".24"))/2)))

def weighted(g,z=z,xend=Q('.27715'),boundG=boundG):
    assert g%24000==0
    first,last=g//6,int(g*z)
    B={i:boundG(Q(i,g)) for i in range(first,last+1)}
    H={}
    for i in range(g//5,last+1):
        x=Q(i,g)
        H[i]=Q(floor(S*(B[i]-loss1-U*(c3q(1/x)[1]+c4q(1/x)[1]))),S)
    for p in (240,238,236,234,232,230,228,226,224,222,220,218,216,214,212,210,208,206,204,202):
        b=Q(p,1000)
        j=int(g*b)
        C=c3q(1/b)[1]+c4q(1/b)[1]
        total=0
        for i in range(j-1,first-1,-1):
            x=Q(i,g)
            if 1-x>=4*b:break
            assert a<=x<b<=Q(".24") and (1-x)/2<3*x
            w=(1-x)/b
            assert 3<w<5
            total+=upper(S*(logq(w-1)[1]+c3q(w)[1])/(x*(1-x)))
            v=(B[i]+B[j])/2-(loss0 if x<m else loss1)-U*(C+Q(total,2*g*S))
            H[i]=max(H.get(i,Q(0)),Q(floor(S*v),S))
    H[first]=max(H[first],Q(floor(S*bound(a,Q(".24"))),S))
    for i in range(last-1,first-1,-1):H[i]=max(H[i],H[i+1])
    for i in range(first+1,last+1):
        cost=fee(Q(i-1,g),Q(i,g))
        H[i]=max(H[i],H[i-1]-Q(upper(S*cost),S))
    low=f(a)*H[first]+sum((f(Q(i,g))-f(Q(i-1,g)))*H[i] for i in range(first+1,last+1))
    x=xend
    D=H[last]-fee(z,x)
    assert D>0
    tail=f(x)*D-f(z)*H[last]+4*U*(x-z)
    total=low+tail
    if z==Q(".262") and x==Q(".27715"):
        assert low>Q(".64613661") and tail>Q(".00367247")
    assert total>Q(".64980909")
    assert total-Q(7,3)>Q("-1.683525")
    print("weighted",g,floor(S*H[first]),floor(S*H[last]),floor(S*low),floor(S*tail),
          floor(S*total),floor(S*(total-Q(7,3))))
    return total,D

if __name__=="__main__":
    if "--full" in sys.argv:
        from R87Bounds import verify
        verify()
    check_parameters()
    rows()
    weighted(24000)
