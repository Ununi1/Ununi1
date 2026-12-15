# GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
"""Directed rational checks for the fixed constants in R105-odd.md."""
from fractions import Fraction as Q
from math import factorial
def log_bounds(z):
    x=(Q(z)-1)/(Q(z)+1)
    assert 0<=x<Q(7,10)
    s=2*sum(x**j/j for j in range(1,82,2))
    return s,s+2*x**83/(83*(1-x*x))
def certificate():
    l2,u2=log_bounds(2)
    l5,u5=log_bounds(5)
    assert Q(693,1000)<l2<=u2<Q(694,1000)
    assert Q(1609,1000)<l5<=u5<Q(1610,1000)
    # H_m-log m-1/m < gamma < H_m-log m, with m = 2^14
    m=2**14
    H=sum((Q(1,j) for j in range(1,m+1)),Q(0))
    lg=H-14*u2-Q(1,m)
    ug=H-14*l2
    assert log_bounds(Q(1000,316))[1]<2*lg<=2*ug<log_bounds(Q(1000,315))[0]
    b,c=Q(693,1000),Q(694,1000)
    lo,hi=Q(315,1000),Q(316,1000)
    loss=2*8**2*Q(9,8*factorial(8))
    assert loss<Q(4,1000)
    m620=7*lo-2*c-c*c
    m621=(1+b)**2-8*hi-Q(4,1000)
    m627=1+Q(1609,1000)-Q(99,50)
    assert min(m620,m621)>Q(33,100)
    assert m627>Q(62,100)
    print('620 strict limiting lower bound',m620)
    print('621 strict limiting lower bound',m621)
    print('627 strict limiting lower bound',m627)
    assert 3**8 < 19**3 and 19<3**3
    r=Q(8,3)
    assert 10*r*r-72*r+120<0
    print('PASS directed rational comparisons')
if __name__=='__main__':certificate()