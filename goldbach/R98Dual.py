# R98 dual lower bound. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
from R98Joint import Q,S,logq,c3q,c4q,floor,upper,U,a,z,boundG,fee,f,loss0,upperFee

if not __debug__:raise RuntimeError("run without -O")

A=910000
scale=10**6
alpha=Q(A,scale)
start,stop=216,324
def lam(i):
    if i<=start:return A//2
    if i<=244:return A//2-(i-start)*10000
    if i<stop:return A-4*i*(1000-i)
    return 0

def weight(i):
    k=lam(i-1)-lam(i)
    assert k>=0
    return Q(2*k,scale)

def shape(b,n):
    assert Q('.216')<=b<=Q('.324') and 1-a<4*b
    acc=0
    for i in range(n):
        t=a+(b-a)*Q(i,n)
        u=(1-t)/b
        assert 2<u<5
        acc+=upper(S*(logq(u-1)[1]+c3q(u)[1])/(t*(1-t)))
    return c3q(1/b)[1]+c4q(1/b)[1]+(b-a)*Q(acc,2*S*n)

def correction(g):
    assert g%3000==0
    k=g//1000
    m=[lam(j//k) for j in range(g)]
    acc=dense=boxes=positive=0
    top=g**4*scale
    for i in range(g//6,g//4):
        for j in range(max(i+1,k*start),(g-i)//3):
            p=A-m[i]-m[j]
            for l in range(j+1,min(k*stop,1+(g-i-j-4)//2)):
                t=g-i-j-l
                assert i+1<=j and j+1<=l and l+1<=t-3
                n=m[l]+m[t-1]
                boxes+=1
                val=min(p,n)
                assert val>=0
                if val>0:positive+=1
                acc+=val
                dense+=val*max(256*scale,top//((i+1)*(j+1)*(l+1)*t))
    crude=Q(256*acc,scale*g**3)
    res=Q(dense,scale**2*g**3)
    print('four',g,boxes,positive,acc,dense,floor(S*crude),floor(S*res),floor(S*U*res))
    return res

def main(n=2400):
    primary=boundG(z)
    subtotal=Q(0)
    assert f(Q('.35'))==alpha
    assert sum(weight(i) for i in range(start,stop+1))==alpha
    print('b*1000   weight       eta lower       subtotal lower')
    for i in range(start,stop+1):
        l,r=Q(i-1,1000),Q(i,1000)
        assert Q(lam(i-1),scale)>=alpha-f(max(a,l))
        if r<=z:Q0=boundG(r)
        else:
            primary-=upperFee(l,r)
            Q0=primary
        if not weight(i):continue
        V=shape(r,n)
        eta=Q(floor(S*((boundG(a)+Q0)/2-loss0-U*V)),S)
        subtotal+=eta*weight(i)
        if i%5==0 or i in (start,stop,245):print(i,weight(i),floor(S*eta),floor(S*subtotal))
    x=Q(stop,1000)
    y=Q('.35')
    tail=alpha*fee(x,y)-4*U*(y-x)
    print('cost',n,floor(S*subtotal),upper(S*tail),floor(S*(subtotal-tail)))
    assert subtotal>Q('.76665582369') and tail<Q('.00653518255')
    for g in [3000,6000]:
        gain=U*correction(g)
        total=subtotal-tail+gain
        print('dual',floor(S*total),floor(S*(total-Q(7,3))))
        if g==3000:
            assert total>Q('.77619287')
        else:
            assert gain>Q('.01625268848')
            assert total>Q('.77637332') and total-Q(7,3)>Q('-1.556961')
if __name__=='__main__':main()
