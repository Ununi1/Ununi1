# R98: joint lower bounds for one prime and one semiprime layer.
# GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
from R98Bounds import Q,S,logq,c3q,c4q,floor,upper,U,a,z,boundG,aux,fee,f,loss0,j,primitive
from functools import cache

if not __debug__:raise RuntimeError("run without -O")
end=Q('.332')
mid=Q(10,33)
low=Q('.244')
def level(t):return min(Q(6,11),1-3*t/2)
def budget():
    assert z<mid<end<Q(1,3) and 1-3*mid/2==Q(6,11)
    for t in (z,mid,end):
        T=level(t)
        d=1-T
        y=(2*d-t)/4
        R=T-t; v=2*T-1; b=(2*j-2*T)/3
        assert Q(1,2)<T and 3*T+t<2 and T*11<=6
        assert y<=R-v and y<t<=2*y<d<=3*y
        assert y+2*d>1 and d>Q(2,5) and 7*y>1 and 3*t<1
        assert R>Q(1,6) and R<3*Q(1,6) and R>T/3
        assert 2*R/3<b and 0<v<b and Q(39,16)*T+Q(17,8)*b<2
        assert (R+2*v)/3<b and 4*v/3<b
    print('large marker budgets OK')
def cube(t):
    v=2*level(t)-1
    return 32*v**3/((1-3*v)*(1+v)**3)
def simplex(t):
    return (4*t-1)**3/(24*t**3*(1-3*t))
def upperFee(l,r):
    assert z<=l<=r<=end
    e=min(cube(l),simplex(r))
    return (1+e)*(primitive(l,min(r,mid),Q(6,11),1) if l<mid else 0)+(1+e)*(
        primitive(max(l,mid),r,Q(1),Q(5,2)) if r>mid else 0)
@cache
def shape(b,n):
    assert low<=b<=end and 1-a<4*b
    acc=0
    for i in range(n):
        t=a+(b-a)*Q(i,n)
        u=(1-t)/b
        assert 2<u<5
        acc+=upper(S*(logq(u-1)[1]+c3q(u)[1])/(t*(1-t)))
    return c3q(1/b)[1]+c4q(1/b)[1]+(b-a)*Q(acc,2*S*n)
def main(n=2400):
    budget()
    eta0=Q(floor(S*aux(a,low)),S)
    total=f(low)*eta0
    primary=boundG(z)
    last=eta0
    print('initial',floor(S*eta0),floor(S*total))
    print('b*1000   B lower      V upper          eta lower    propagated eta lower      weighted cumulative')
    for i in range(245,333):
        l,r=Q(i-1,1000),Q(i,1000)
        if r<=z:Q0=boundG(r)
        else:
            primary-=upperFee(l,r)
            Q0=primary
        V=shape(r,n)
        eta=Q(floor(S*((boundG(a)+Q0)/2-loss0-U*V)),S)
        prop=last-Q(upper(S*fee(l,r)),2*S)
        last=max(prop,eta)
        total+=(f(r)-f(l))*(2*last-eta0)
        if i%5==0 or i in (268,303,332):
            print(i,floor(S*Q0),upper(S*V),floor(S*eta),floor(S*last),floor(S*total))
    print('uniform',n,floor(S*total),floor(S*(total-Q(7,3))))
    assert total>Q('.76595189') and last>Q('.54477986156')
    for s,b,h in [('1/3','.495','1.00165'),('.337','.499','1.000117'),('.3375','.4999','1.00472'),('.3378','.49999','1.0014')]:
        u=2*last-fee(end,Q(s))-fee(Q(b),Q(1,2))
        print('pair',s,b,floor(S*u))
        assert u>Q(h)
    r=Q('.344')
    L=2*last-eta0
    D=L-fee(end,r)
    assert D>Q('.00608')
    tail=f(r)*D-f(end)*L+4*U*(r-end)
    assert tail>Q('.00151760')
    total+=tail
    print('tail',floor(S*tail),floor(S*total),floor(S*(total-Q(7,3))))
    assert total>Q('.76746949') and total-Q(7,3)>Q('-1.565864')
    return total
if __name__=='__main__':main()
