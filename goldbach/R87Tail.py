# R87 tail. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Run python -B R87Bounds.py first to verify the inputs U and loss.
# All comparisons in this file use integer or rational arithmetic.
from R87Bounds import Q, S, floor, upper, base, logq, c3q, c4q, lower, rows

if not __debug__:
    raise RuntimeError("Run without -O")
U = Q("3.389423")
loss0, loss1 = Q(".508753"), Q(".505833")
a = Q(201,800)
h = Q(".37696659")
m = Q(25,128)
z = Q(".27274")

def fee(x,y):
    assert 0 < x <= y <= Q(1,2)
    return U * logq(y*(1-x)/(x*(1-y)))[1]

def f(x):
    return 4*x*(1-x)

def threshold():
    assert m < Q(1,4) < a < Q(57,224)
    assert base(a) > Q("1.3662690172")
    assert c3q(1/a)[1] < Q(".14264062727")
    assert c4q(1/a)[1] == 0
    assert Q("1.3662690172")-loss1-U*Q(".14264062727") > h
    assert lower(a,a,U,loss1)[0] > h
    tests = [
        (".26",   ".22109", ".484",    ".0040"),
        (".267",  ".09883", ".493",    ".0039"),
        (".269",  ".06427", ".4955",   ".0032"),
        (".27",   ".04706", ".4966",   ".0009"),
        (".272",  ".01274", ".4991",   ".00054"),
        ("3/11",  ".00030", ".49999",  ".00017"),
        (".27274",".00009", ".499995", ".00002")
    ]
    for row in tests:
        x,H,b,K = map(Q,row)
        assert a < x < b < Q(1,2)
        v = h-fee(a,x)
        w = v-fee(b,Q(1,2))
        assert v>H and w>K
        print(x,b,floor(S*v),floor(S*w))
    assert logq(Q(599,536))[1] < Q(".111128")
    assert h-U*Q(".111128") > Q(".00030")

def old_bounds():
    old, total = Q(0), Q(0)
    for row in rows:
        x,_,bound,_,_=map(Q,row)
        total += (f(x)-f(old))*bound
        old=x
    assert total > Q(".62786731")
    print("R87 table lower",total)

def tail(grid):
    assert grid%24000==0
    first, last = grid//6, grid*201//800
    assert Q(first,grid)==Q(1,6) and Q(last,grid)==a
    B={i:base(Q(i,grid)) for i in range(first,last+1)}
    lowerH={}
    # Unweighted estimates for 1/5 <= x <= a.
    for i in range(grid//5,last+1):
        x=Q(i,grid)
        lowerH[i]=Q(floor(S*(B[i]-loss1-U*(c3q(1/x)[1]+c4q(1/x)[1]))),S)
    # On each of the following ranges try a constant auxiliary endpoint b=j/grid.
    for x0,b in ((Q(1,6),Q(".233")), (Q(".18"),Q(".220")),
                 (Q(".19"),Q(".210")), (Q(".20"),Q(".204"))):
        start,j=int(grid*x0), int(grid*b)
        assert Q(start,grid)==x0 and Q(j,grid)==b
        assert Q(1,5)<b<Q(1,4) and 1-x0<4*b
        assert Q(57,64)-Q(5,2)*b>b and (1-x0)/2<3*x0
        c=c3q(1/b)[1]+c4q(1/b)[1]
        integrand_sum=0
        for i in range(j-1,start-1,-1):
            x=Q(i,grid)
            y=(1-x)/b
            assert 3<y<5
            integrand_sum += upper(S*(logq(y-1)[1]+c3q(y)[1])/(x*(1-x)))
            debit=c+Q(integrand_sum,2*grid*S)
            value=(B[i]+B[j])/2-(loss0 if x<m else loss1)-U*debit
            lowerH[i]=max(lowerH.get(i,Q(0)),Q(floor(S*value),S))
    # At the first node use the 5000-panel estimate as well.
    exact,_=lower(Q(1,6),Q(".233"),U,loss0)
    lowerH[first]=max(lowerH[first],Q(floor(S*exact),S))
    # Prefixes are nested; only take a maximum, never add two estimates for one knot.
    for i in range(last-1,first-1,-1):
        lowerH[i]=max(lowerH[i],lowerH[i+1])
    for i in range(first+1,last+1):
        cost=fee(Q(i-1,grid),Q(i,grid))
        lowerH[i]=max(lowerH[i],lowerH[i-1]-Q(upper(S*cost),S))
    assert lowerH[last]>=h
    low=f(Q(1,6))*lowerH[first]
    for i in range(first+1,last+1):
        low += (f(Q(i,grid))-f(Q(i-1,grid)))*lowerH[i]
    # Integrate the propagated bound exactly on [a,z].
    endval = h-fee(a,z)
    high = f(z)*endval-f(a)*h+4*U*(z-a)
    total=low+high
    print("grid",grid,"scaled lower",floor(S*low),floor(S*high),floor(S*total),
          "scaled lower - 7/3",floor(S*(total-Q(7,3))))
    return total

if __name__=="__main__":
    import sys
    if "--full" in sys.argv:
        from R87Bounds import verify
        verify()
    threshold()
    old_bounds()
    value=tail(24000)
    assert value > Q(".6422369")
    assert value-Q(7,3) > Q("-1.691097")
    print("R87 tail: strict bounds verified")
