# R106 labelled model. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
from R87Bounds import Q, S, upper, floor, logq
if not __debug__:raise RuntimeError("run without -O")

def verify(n):
    d=Q(3,n)
    lo=hi=0
    for i in range(n):
        x=3+i*d
        lo+=floor(S*d*logq(x-2)[0]/(x+d-1))
        hi+=upper(S*d*logq(x+d-2)[1]/(x-1))
    print('n',n,'scaled by',S,'c3(6)',lo,hi)
    assert Q('.682')<Q(lo,S)<=Q(hi,S)<Q('.685')
    h=2*logq(2)[0]+Q(8,3)*Q(lo,S)
    j=2*logq(2)[1]+Q(8,3)*Q(hi,S)
    assert Q(10,3)*logq(Q(13,5))[1]<Q('3.19')<h<=j<Q('3.22')<Q(10,3)
    print('rough mass',floor(S*h),upper(S*j))
    assert 2*logq(2)[1]<Q('1.387')<Q('1.98')
    assert Q(8,3)*logq(4)[1]<Q(50,13)
    assert 2+Q(8,3)*logq(3)[1]<5
    assert logq(Q(37,13))[0]>1 and logq(Q(8,5))[1]<Q(1,2)
    print('all comparisons verified')
if __name__=='__main__':
    for n in (2000,5000):verify(n)
