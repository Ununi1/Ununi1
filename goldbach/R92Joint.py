# R92 integration certificate. GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
from R87Bounds import Q,S,M,make_table,cap,njit

@njit
def est(p,j,a,old,top,highnew,inside,b):
    # a = upper limit at lower corner for previous T.
    # old = upper bound throughout cell for previous T.
    # top = legal new T lower bound, highnew for the upper corner.
    u=max(M,(((a-64*p)*M+64*j-1)//(64*j)-M))
    if u>=6*M:return 0,0
    v=(highnew*M)//(64*(j+1))
    shift=((top-old)*M)//(64*(j+1))
    r=min(6*M,max(v,u+shift))
    d=min(6*M,max(v,u+shift if inside else v))
    LOW=0;UP=0
    if u<r:UP=max(0,b[u][0]-b[r][1])
    if u<d:LOW=max(0,b[d][2]-b[u][3])
    return UP,LOW

@njit
def gain3(g,b):
    A=B=C=0
    for i in range(g//14,25*g//128):
        a=cap(g,i)
        old=min(32*(g+i+1),57*g-96*i)
        small=6*(i+1)<=g
        for j in range(g//20,i+1):
            run2=2 if j==i else 1
            ties2=run2
            if g-i-1<=4*(j+1):continue
            ao2=g-i-1>6*(j+1)
            a2=max(a,cap(g,(i+j)))
            old2=max(old,min(32*(g+(i+j+2)),57*g-96*(i+j)))
            p=(i+j)
            for k in range(max(g//21, (a2-64*p)//448),j+1):
                run3=run2+1 if k==j else 1
                ties3=ties2*run3
                top=highnew=0
                w=(i+k+2)
                t=cap(g,w)
                if t>64*max(2*w,w+2*(j+1)):
                    top=max(top,min(32*(g+w-2),57*g-96*w))
                    highnew=max(highnew,t)
                w=(j+k+2)
                t=cap(g,w)
                if t>64*max(2*w,w+2*(i+1)):
                    top=max(top,min(32*(g+w-2),57*g-96*w))
                    highnew=max(highnew,t)
                w=(i+j+k+3)
                t=cap(g,w)
                if t>64*(2*w):
                    top=max(top,min(32*(g+w-3),57*g-96*w))
                    highnew=max(highnew,t)
                if highnew==0:continue
                highnew-=64*(p+k+3)
                inside=g-i-1>2*(j+1)+6*(k+1)
                upper,lower=est(p,k,a2,old2,top,highnew,inside,b)
                den=(i+1)*(j+1)*(k+1)*(k+1)*ties3
                if ao2:
                    gain=2*g*upper//den
                    A+=gain
                    if small:B+=gain
                C+=2*g*lower//den
    return B,A,C

@njit
def gain4(g,b):
    A=B=C=0
    for i in range(g//12,25*g//128):
        a=cap(g,i)
        old=min(32*(g+i+1),57*g-96*i)
        small=6*(i+1)<=g
        for j in range(g//16,i+1):
            run2=2 if j==i else 1
            ties2=run2
            if g-i-1<=4*(j+1):continue
            ao2=g-i-1>6*(j+1)
            a2=max(a,cap(g,(i+j)))
            old2=max(old,min(32*(g+(i+j+2)),57*g-96*(i+j)))
            for k in range(g//23,j+1):
                run3=run2+1 if k==j else 1
                ties3=ties2*run3
                bo3=g-i-1>2*(j+1)+6*(k+1)
                if not ao2 and not bo3:continue
                a3=max(a2,cap(g,(i+k)),cap(g,(j+k)),cap(g,(i+j+k)))
                old3=max(old2,min(32*(g+(i+k+2)),57*g-96*(i+k)),min(32*(g+(j+k+2)),57*g-96*(j+k)),min(32*(g+(i+j+k+3)),57*g-96*(i+j+k)))
                p=(i+j+k)
                for x in range(max(g//31, (a3-64*p)//448),k+1):
                    run4=run3+1 if x==k else 1
                    ties4=ties3*run4
                    top=highnew=0
                    w=(i+x+2)
                    t=cap(g,w)
                    if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(k+1)):
                        top=max(top,min(32*(g+w-2),57*g-96*w))
                        highnew=max(highnew,t)
                    w=(j+x+2)
                    t=cap(g,w)
                    if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(k+1)):
                        top=max(top,min(32*(g+w-2),57*g-96*w))
                        highnew=max(highnew,t)
                    w=(k+x+2)
                    t=cap(g,w)
                    if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1)):
                        top=max(top,min(32*(g+w-2),57*g-96*w))
                        highnew=max(highnew,t)
                    w=(i+j+x+3)
                    t=cap(g,w)
                    if t>64*max(2*w,w+2*(k+1)):
                        top=max(top,min(32*(g+w-3),57*g-96*w))
                        highnew=max(highnew,t)
                    w=(i+k+x+3)
                    t=cap(g,w)
                    if t>64*max(2*w,w+2*(j+1)):
                        top=max(top,min(32*(g+w-3),57*g-96*w))
                        highnew=max(highnew,t)
                    w=(j+k+x+3)
                    t=cap(g,w)
                    if t>64*max(2*w,w+2*(i+1)):
                        top=max(top,min(32*(g+w-3),57*g-96*w))
                        highnew=max(highnew,t)
                    if highnew==0:continue
                    highnew-=64*(p+x+4)
                    inside=g-i-1>2*(j+k+2)+6*(x+1)
                    upper,lower=est(p,x,a3,old3,top,highnew,inside,b)
                    den=(i+1)*(j+1)*(k+1)*(x+1)*(x+1)*ties4
                    if ao2:
                        gain=2*g*lower//den
                        A+=gain
                        if small:B+=gain
                    if bo3:
                        C+=2*g*upper//den
    return B,A,C

@njit
def gain5(g,b):
    A=B=C=0
    for i in range(g//12,25*g//128):
        a=cap(g,i)
        old=min(32*(g+i+1),57*g-96*i)
        small=6*(i+1)<=g
        for j in range(g//15,i+1):
            run2=2 if j==i else 1
            ties2=run2
            if g-i-1<=4*(j+1):continue
            ao2=g-i-1>6*(j+1)
            a2=max(a,cap(g,(i+j)))
            old2=max(old,min(32*(g+(i+j+2)),57*g-96*(i+j)))
            for k in range(g//20,j+1):
                run3=run2+1 if k==j else 1
                ties3=ties2*run3
                bo3=g-i-1>2*(j+1)+6*(k+1)
                if not ao2 and not bo3:continue
                a3=max(a2,cap(g,(i+k)),cap(g,(j+k)),cap(g,(i+j+k)))
                old3=max(old2,min(32*(g+(i+k+2)),57*g-96*(i+k)),min(32*(g+(j+k+2)),57*g-96*(j+k)),min(32*(g+(i+j+k+3)),57*g-96*(i+j+k)))
                for x in range(g//25,k+1):
                    run4=run3+1 if x==k else 1
                    ties4=ties3*run4
                    ao4=ao2 and g-i-1>2*(j+k+2)+6*(x+1)
                    if not ao4 and not bo3:continue
                    a4=max(a3,cap(g,(i+x)),cap(g,(j+x)),cap(g,(k+x)),cap(g,(i+j+x)),cap(g,(i+k+x)),cap(g,(j+k+x)))
                    old4=max(old3,min(32*(g+(i+x+2)),57*g-96*(i+x)),min(32*(g+(j+x+2)),57*g-96*(j+x)),min(32*(g+(k+x+2)),57*g-96*(k+x)),min(32*(g+(i+j+x+3)),57*g-96*(i+j+x)),min(32*(g+(i+k+x+3)),57*g-96*(i+k+x)),min(32*(g+(j+k+x+3)),57*g-96*(j+k+x)))
                    p=(i+j+k+x)
                    for y in range(max(g//37, (a4-64*p)//448),x+1):
                        run5=run4+1 if y==x else 1
                        ties5=ties4*run5
                        top=highnew=0
                        w=(i+y+2)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(k+1),w+(j+k+2)+2*(x+1)):
                            top=max(top,min(32*(g+w-2),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(j+y+2)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(k+1),w+(i+k+2)+2*(x+1)):
                            top=max(top,min(32*(g+w-2),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(k+y+2)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(x+1)):
                            top=max(top,min(32*(g+w-2),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(x+y+2)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(k+1)):
                            top=max(top,min(32*(g+w-2),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(i+j+y+3)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(k+1),w+(k+1)+2*(x+1)):
                            top=max(top,min(32*(g+w-3),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(i+k+y+3)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(x+1)):
                            top=max(top,min(32*(g+w-3),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(i+x+y+3)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(k+1)):
                            top=max(top,min(32*(g+w-3),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(j+k+y+3)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(x+1)):
                            top=max(top,min(32*(g+w-3),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(j+x+y+3)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(k+1)):
                            top=max(top,min(32*(g+w-3),57*g-96*w))
                            highnew=max(highnew,t)
                        w=(k+x+y+3)
                        t=cap(g,w)
                        if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1)):
                            top=max(top,min(32*(g+w-3),57*g-96*w))
                            highnew=max(highnew,t)
                        if highnew==0:continue
                        highnew-=64*(p+y+5)
                        inside=g-i-1>2*(j+k+x+3)+6*(y+1)
                        upper,lower=est(p,y,a4,old4,top,highnew,inside,b)
                        den=(i+1)*(j+1)*(k+1)*(x+1)*(y+1)*(y+1)*ties5
                        if ao4:
                            gain=2*g*upper//den
                            A+=gain
                            if small:B+=gain
                        if bo3:
                            C+=2*g*lower//den
    return B,A,C

@njit
def gain6(g,b):
    A=B=C=0
    for i in range(g//10,25*g//128):
        a=cap(g,i)
        old=min(32*(g+i+1),57*g-96*i)
        small=6*(i+1)<=g
        for j in range(g//14,i+1):
            run2=2 if j==i else 1
            ties2=run2
            if g-i-1<=4*(j+1):continue
            ao2=g-i-1>6*(j+1)
            a2=max(a,cap(g,(i+j)))
            old2=max(old,min(32*(g+(i+j+2)),57*g-96*(i+j)))
            for k in range(g//19,j+1):
                run3=run2+1 if k==j else 1
                ties3=ties2*run3
                bo3=g-i-1>2*(j+1)+6*(k+1)
                if not ao2 and not bo3:continue
                a3=max(a2,cap(g,(i+k)),cap(g,(j+k)),cap(g,(i+j+k)))
                old3=max(old2,min(32*(g+(i+k+2)),57*g-96*(i+k)),min(32*(g+(j+k+2)),57*g-96*(j+k)),min(32*(g+(i+j+k+3)),57*g-96*(i+j+k)))
                for x in range(g//24,k+1):
                    run4=run3+1 if x==k else 1
                    ties4=ties3*run4
                    ao4=ao2 and g-i-1>2*(j+k+2)+6*(x+1)
                    if not ao4 and not bo3:continue
                    a4=max(a3,cap(g,(i+x)),cap(g,(j+x)),cap(g,(k+x)),cap(g,(i+j+x)),cap(g,(i+k+x)),cap(g,(j+k+x)))
                    old4=max(old3,min(32*(g+(i+x+2)),57*g-96*(i+x)),min(32*(g+(j+x+2)),57*g-96*(j+x)),min(32*(g+(k+x+2)),57*g-96*(k+x)),min(32*(g+(i+j+x+3)),57*g-96*(i+j+x)),min(32*(g+(i+k+x+3)),57*g-96*(i+k+x)),min(32*(g+(j+k+x+3)),57*g-96*(j+k+x)))
                    for y in range(g//30,x+1):
                        run5=run4+1 if y==x else 1
                        ties5=ties4*run5
                        bo5=bo3 and g-i-1>2*(j+k+x+3)+6*(y+1)
                        if not ao4 and not bo5:continue
                        a5=max(a4,cap(g,(i+y)),cap(g,(j+y)),cap(g,(k+y)),cap(g,(x+y)),cap(g,(i+j+y)),cap(g,(i+k+y)),cap(g,(i+x+y)),cap(g,(j+k+y)),cap(g,(j+x+y)),cap(g,(k+x+y)))
                        old5=max(old4,min(32*(g+(i+y+2)),57*g-96*(i+y)),min(32*(g+(j+y+2)),57*g-96*(j+y)),min(32*(g+(k+y+2)),57*g-96*(k+y)),min(32*(g+(x+y+2)),57*g-96*(x+y)),min(32*(g+(i+j+y+3)),57*g-96*(i+j+y)),min(32*(g+(i+k+y+3)),57*g-96*(i+k+y)),min(32*(g+(i+x+y+3)),57*g-96*(i+x+y)),min(32*(g+(j+k+y+3)),57*g-96*(j+k+y)),min(32*(g+(j+x+y+3)),57*g-96*(j+x+y)),min(32*(g+(k+x+y+3)),57*g-96*(k+x+y)))
                        p=(i+j+k+x+y)
                        for z in range(max(g//37, (a5-64*p)//448),y+1):
                            run6=run5+1 if z==y else 1
                            ties6=ties5*run6
                            top=highnew=0
                            w=(i+z+2)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(k+1),w+(j+k+2)+2*(x+1),w+(j+k+x+3)+2*(y+1)):
                                top=max(top,min(32*(g+w-2),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(j+z+2)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(k+1),w+(i+k+2)+2*(x+1),w+(i+k+x+3)+2*(y+1)):
                                top=max(top,min(32*(g+w-2),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(k+z+2)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(x+1),w+(i+j+x+3)+2*(y+1)):
                                top=max(top,min(32*(g+w-2),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(x+z+2)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(k+1),w+(i+j+k+3)+2*(y+1)):
                                top=max(top,min(32*(g+w-2),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(y+z+2)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(k+1),w+(i+j+k+3)+2*(x+1)):
                                top=max(top,min(32*(g+w-2),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(i+j+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(k+1),w+(k+1)+2*(x+1),w+(k+x+2)+2*(y+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(i+k+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(x+1),w+(j+x+2)+2*(y+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(i+x+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(k+1),w+(j+k+2)+2*(y+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(i+y+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(j+1),w+(j+1)+2*(k+1),w+(j+k+2)+2*(x+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(j+k+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(x+1),w+(i+x+2)+2*(y+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(j+x+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(k+1),w+(i+k+2)+2*(y+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(j+y+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(k+1),w+(i+k+2)+2*(x+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(k+x+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(y+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(k+y+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(x+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            w=(x+y+z+3)
                            t=cap(g,w)
                            if t>64*max(2*w,w+2*(i+1),w+(i+1)+2*(j+1),w+(i+j+2)+2*(k+1)):
                                top=max(top,min(32*(g+w-3),57*g-96*w))
                                highnew=max(highnew,t)
                            if highnew==0:continue
                            highnew-=64*(p+z+6)
                            inside=g-i-1>2*(j+k+x+y+4)+6*(z+1)
                            upper,lower=est(p,z,a5,old5,top,highnew,inside,b)
                            den=(i+1)*(j+1)*(k+1)*(x+1)*(y+1)*(z+1)*(z+1)*ties6
                            if ao4:
                                gain=2*g*lower//den
                                A+=gain
                                if small:B+=gain
                            if bo5:
                                C+=2*g*upper//den
    return B,A,C

from R87Bounds import gamma_exp, c3q, c4q, logq, extra_upper, lower, floor, upper, c1
from R92Bounds import loss0,loss1,U,f,m
from R92Mixed import stronger,z
a=Q(1,6)
b=Q('.24')

def final(gains):
    low,high=gamma_exp()
    d0,d1,du=(Q(sum(row[i] for row in gains),S) for i in range(3))
    c0=Q(upper(S*(high-d0)),S)
    c1v=Q(upper(S*(high-d1)),S)
    J=Q(upper(S*(4*(1+c3q(Q(153,50))[1])-low-du-extra_upper())),S)
    print('upper',upper(S*c0),upper(S*c1v),upper(S*J))
    c0=Q(upper(10**6*c0),10**6)
    c1v=Q(upper(10**6*c1v),10**6)
    J=Q(upper(10**6*J),10**6)
    print('truncated',c0,c1v,J)
    assert c0<loss0 and c1v<loss1 and J<U
    debit=c3q(1/b)[1]+c4q(1/b)[1]+c1(a,b)/2
    C=(stronger(a)+stronger(b))/2-(c0+c1v)/2-J*debit
    fifth,_=lower(Q(1,5),Q('.204'),J,c1v)
    print('central',floor(S*C),floor(S*fifth),floor(S*2*fifth/3))
    def cut(x):return stronger(x)-c1v-J*c3q(1/x)[1]
    H=cut(z)
    assert c0==Q(".502699") and c1v==Q(".498088") and J==Q("3.380115")
    assert C>Q(".89011") and fifth>Q(".85080") and 2*fifth/3>Q(".56720")
    for label,r,low,wlow in [
        (".25",".49999",".46155",".46142"),
        (".26",".49999",".31891",".31877"),
        (".268",".49999",".18886",".18873"),
        ("5/18",".49999",".02228",".02215"),
        (".2785",".49999",".01012",".00999"),
        (".279",".49999",".00172",".00158"),
        (".2791",".499999",".000041",".000028")]:
        t,r,low,wlow=map(Q,(label,r,low,wlow))
        v=cut(t) if t<=z else H-J*logq(t*(1-z)/(z*(1-t)))[1]
        w=v-J*logq((1-r)/r)[1]
        print("row",t,r,floor(S*v),floor(S*w))
        assert v>low and w>wlow
    total,R=weighted(24000,(c0+c1v)/2,c1v,J,C)
    assert total>Q(".65996167") and R>Q("-1.673372")

def weighted(g,d0,d1,J,C0):
    def fee(s,t):return J*logq(t*(1-s)/(s*(1-t)))[1]
    assert g%24000==0
    first,last=g//6,int(g*z)
    B={i:stronger(Q(i,g)) for i in range(first,last+1)}
    H={}
    for i in range(g//5,last+1):
        x=Q(i,g)
        H[i]=Q(floor(S*(B[i]-d1-J*(c3q(1/x)[1]+c4q(1/x)[1]))),S)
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
            v=(B[i]+B[j])/2-(d0 if x<m else d1)-J*(C+Q(total,2*g*S))
            H[i]=max(H.get(i,Q(0)),Q(floor(S*v),S))
    H[first]=max(H[first],Q(floor(S*C0),S))
    for i in range(last-1,first-1,-1):H[i]=max(H[i],H[i+1])
    for i in range(first+1,last+1):
        cost=fee(Q(i-1,g),Q(i,g))
        H[i]=max(H[i],H[i-1]-Q(upper(S*cost),S))
    low=f(a)*H[first]+sum((f(Q(i,g))-f(Q(i-1,g)))*H[i] for i in range(first+1,last+1))
    x=Q(".2791")
    D=H[last]-fee(z,x)
    assert D>0
    tail=f(x)*D-f(z)*H[last]+4*J*(x-z)
    total=low+tail
    R=total-Q(7,3)
    print("weighted",g,floor(S*H[first]),floor(S*H[last]),floor(S*low),floor(S*tail),
          floor(S*total),floor(S*R))
    return total,R

cert=[
    (746235446868,746235446868,687880780814),
    (2528795134771,2729883930662,2803519928333),
    (2336091542532,2494997828548,1841473526372),
    (231225378251,309497902316,596434232882),
    (34006463508,56866647633,65628503942)]

def verify():
    from R87Bounds import savings
    from math import factorial
    table=make_table()
    _,x,y=savings(24000)
    assert (S*x,S*x,S*y)==cert[0]
    print(2,24000,cert[0],flush=True)
    for n,g,fn in [(3,12000,gain3),(4,3000,gain4),(5,1320,gain5),(6,744,gain6)]:
        assert g%6==0 and 2*g*S < 2**63
        assert 2*S*38**(n+1) < 2**63*5**n*factorial(n)
        assert (g//5+1)**(n+1)*factorial(n) < 2**63
        row=fn(g,table)
        print(n,g,row,flush=True)
        assert row==cert[n-2]

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    verify()
    final(cert)
