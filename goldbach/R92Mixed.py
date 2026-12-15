# R92 mixed shifts. GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
# Directed rational estimates. Run the main R92Bounds.py --full first.
from R92Bounds import Q, S, U, floor, upper, c3q, loss1, logq, fee, boundG, weighted, h

if not __debug__:
    raise RuntimeError("Run without -O")

a=Q(".24")
b=Q(63,248)
l=Q(3,4)
z=Q(".268")
end=Q(".2785")

def cap(x):
    return min((h+x)/9,l*(1-x))

def stronger(x):
    if x<=a:return boundG(x)
    assert x<=z
    p=min(x,b)
    B=boundG(a)-18/h*logq(p*(h-8*a)/(a*(h-8*p)))[1]
    if x>b:B-=2/l*logq(x*(l-(1+l)*b)/(b*(l-(1+l)*x)))[1]
    if x>Q(1,4):B-=(4*x-1)**4/(192*Q(".0037")*Q(".075"))
    return B

def inputs():
    assert a<Q(1,4)<b<z<Q(5,18)<end
    assert cap(b)==(h+b)/9==l*(1-b)
    for t in (a,Q(1,4),b,z):
        T=cap(t)
        R=T-t
        v=2*T-1
        B=(2-Q(7,32)-2*T)/3
        y=(1-t)/4
        d=1-T
        assert Q(".545")<T<Q(".56")
        assert T/3<=y<=R-v and 3*y+d>=1
        assert Q(".455")+2*t<1 and Q(".455")-T/3>t
        assert T*4/3+t<=1 and T/3<R
        assert Q(1,6)<R<Q(1,2) and 2*t<T
        assert 0<v<B<R and v+R/3<=B
        assert Q(39,16)*T + Q(17,8)*B < 2 and T-B+v<Q(1,2)
        assert 2*y<d and d>Q(2,5) and y+2*d>1 and t<2*y and 3*t<1
        if t>=Q(1,4):
            assert t*R>Q(".075")
            assert t**3*(1-3*t)>Q(".0037")
        print("level",t,T,y)

def rows():
    H=stronger(z)-loss1-U*c3q(1/z)[1]
    print("base",floor(S*stronger(z)),upper(S*c3q(1/z)[1]),floor(S*H))
    print("cost",upper(S*fee(z,end)))
    assert stronger(z)>Q(".98744731519") and c3q(1/z)[1]<Q(".08890027117")
    assert H>Q(".18029369139")
    assert fee(z,end)<Q(".17923002621")
    targets=[
        (".45244",".04522"),(".39782",".01781"),(".31011",".03881"),(".23075",".02732"),
        (".18029",".04469"),(".14582",".03734"),(".06033",".00609"),
        (".01325",".00240"),(".00950",".00204"),(".00106",".00092")]
    for index,label in enumerate([
        (".25",".47"),(".254",".472"),(".26",".48"),(".265",".485"),
        (".268",".49"),(".27",".492"),(".275",".496"),
        ("5/18",".4992"),(".278",".49945"),(".2785",".49999")]):
        x,r=map(Q,label)
        assert Q(1,4)<=x<r<Q(1,2)
        B=stronger(x)-loss1-U*c3q(1/x)[1] if x<=z else H-fee(z,x)
        C=B-fee(r,Q(1,2))
        q,t=map(Q,targets[index])
        assert B>q and C>t
        print("row",x,r,floor(S*B),floor(S*C))

if __name__=="__main__":
    inputs()
    rows()
    v,D=weighted(24000,z,end,stronger)
    assert D>Q(".001")
    assert v>Q('.6507131') and v-Q(7,3)>Q('-1.682621')
