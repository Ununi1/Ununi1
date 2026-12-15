# R106. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
# Directed integer bounds. Dependency R87Bounds.py.
from R87Bounds import Q,S,M,make_table,njit

if not __debug__: raise RuntimeError("run without -O")

K=448

@njit
def t1(g,i,j,ext):
    # ext=0 lower and ext=1 upper. On the right branch t=.216 is included.
    if 1000*i < 216*g:
        return 399*g-672*(i+1-ext)
    return min(242*g+64*(i+ext),336*(g-i-1+ext),399*g-1344*(j+1-ext))

@njit
def lo(g,i,w,n):
    return min(224*(g+w),399*g-672*(w+n),336*(g-i-1))

@njit
def hi(g,i,w,n):
    return min(224*(g+w+n),399*g-672*w,336*(g-i))

@njit
def term(g,p,r,m,old,top,inside,b,isupper,den):
    # Scaled by K*g for levels. p=sum of preceding left indices, m their number.
    if top<=old: return 0
    h=max(M,((old-K*p)*M+K*r-1)//(K*r)-M)
    if h>=6*M: return 0
    v=(top-K*(p+m+r+1))*M//(K*(r+1))
    delta=(top-old)*M//(K*(r+1))
    if isupper or inside: v=max(v,h+delta)
    v=min(v,6*M)
    if h>=v: return 0
    if isupper: d=max(0,b[h][0]-b[v][1])
    else: d=max(0,b[v][2]-b[h][3])
    return 2*g*d//den

@njit
def gain(g,d,b):
    tot=n=weighted=0
    for i in range((25*g+127)//128,244*g//1000):
        if 1000*i<216*g<1000*(i+1):continue
        last=tot
        for j in range(g//18,g//7):
            a=t1(g,i,j,0);h=t1(g,i,j,1)
            if K*(i+1+3*(j+1))>=a:continue
            for k in range(g//30,j+1):
                ties3=1+(k==j)
                z=lo(g,i,j+k,2)
                if d==3:
                    den=(i+1)*(j+1)*(k+1)**2*ties3
                    cnt=term(g,i+j,k,2,h,z,True,b,True,den)
                    if cnt>0:
                        n+=1;tot+=cnt
                    continue
                upper=max(h,hi(g,i,j+k,2))
                lower=max(a,z)
                p=i+j+k
                for l in range(g//45,k+1):
                    if K*(p+3+3*(l+1))>=448*3*g//5:break
                    ties4=ties3*(1+(l==k)+(l==j))
                    top=lo(g,i,j+k+l,3)
                    for w,y in ((j+l,k),(k+l,j)):
                        a4=lo(g,i,w,2)
                        if K*(i+1+w+2+2*(y+1))<a4:top=max(top,a4)
                    if d==4:
                        den=(i+1)*(j+1)*(k+1)*(l+1)**2*ties4
                        cnt=term(g,p,l,3,upper,top,K*(p+3+3*(l+1))<lower,b,False,den)
                        if cnt>0:
                            n+=1;tot+=cnt
                        continue
                    if K*(p+3+3*(l+1))>=max(top,lower):continue
                    h4=max(upper,hi(g,i,j+k+l,3),hi(g,i,j+l,2),hi(g,i,k+l,2))
                    if h4>=336*(g-i-1):continue
                    for m in range(g//55,l+1):
                        t5=ties4*(1+(m==l)+(m==k)+(m==j))
                        top5=0
                        for w,y,r in ((j+m,k,l),(k+m,j,l),(l+m,j,k)):
                            a5=lo(g,i,w,2)
                            if K*(i+1+w+2+max(2*(y+1),y+1+2*(r+1)))<a5:top5=max(top5,a5)
                        for w,y in ((j+k+m,l),(j+l+m,k),(k+l+m,j)):
                            a5=lo(g,i,w,3)
                            if K*(i+1+w+3+2*(y+1))<a5:top5=max(top5,a5)
                        if top5<=h4:continue
                        den=(i+1)*(j+1)*(k+1)*(l+1)*(m+1)**2*t5
                        cnt=term(g,p+l,m,4,h4,top5,True,b,True,den)
                        if cnt>0:
                            n+=1;tot+=cnt
        ii=(1000*(i+1)-1)//g
        w=455-10*max(0,ii-216)
        weighted+=(tot-last)//1000*w
    return n,tot,weighted

def main():
    from math import factorial
    from R87Bounds import logq
    b=make_table()
    total=weight=0
    assert S==10**14 and M==9000
    rows=[(12000,94015823,1470333594786,616239689990),
          (3000,87456504,267621870084,112128733860),
          (1250,38897038,176434889431,79135103820)]
    for d,(g,num,raw,dual) in enumerate(rows,3):
        assert 2*g*S<2**63 and (g//4+1)*(g//7+1)**d*factorial(d-1)<2**63
        assert Q(120*3**d*S,factorial(d))<2**63
        assert g//55>g//60 and Q(g//55,g)>Q(1,60)
        assert g*216%1000==g*244%1000==0
        n,x,w=gain(g,d,b)
        print('layer',d,'grid',g,'positive boxes',n,'integer lower bound',x,'weighted',w,flush=True)
        assert (n,x,w)==(num,raw,dual)
        total+=int(x)
        weight+=int(w)
    print('gain',total,'wt',weight)
    U=Q('3.380115')
    base=(Q('3.66516292749')+Q('1.63860462259'))/2-Q('.5003935')-U*Q('.36960316559')
    joint=Q('1.08955972312')+Q(total,S)
    central=base+Q(total,2*S)
    weighted=Q('.77637332')+Q(weight,S)
    tail=U*(logq(Q(167,166))[1]+logq(Q(101,99))[1])
    assert central>Q('.91176') and joint>Q('1.10870362')
    assert weighted>Q('.78444835') and weighted-Q(7,3)>Q('-1.548885')
    assert tail<Q('.08790972312') and joint-tail>Q('1.02079389')
    print('scaled by',S)
    print('central',central*S//1,'joint',joint*S//1,'joint less tail',(joint-tail)*S//1)
    print('weighted',weighted*S//1,'remainder',(weighted-Q(7,3))*S//1)
if __name__=='__main__':
    main()