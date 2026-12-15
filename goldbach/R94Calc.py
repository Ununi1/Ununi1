"""R94 weighted Chen constants. All assertions use rational interval bounds.
GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Run: python -B R94Calc.py. No external libraries.
"""
from fractions import Fraction as Q


def log_bounds(x):
    # arctanh series. 1 <= x <= 5 in all calls.
    assert 1 <= x <= 5
    y = (x - 1)/(x + 1)
    power, s = y, Q(0)
    for i in range(20):
        s += power*2/(2*i+1)
        power *= y*y
    return s, s + power*2/41/(1-y*y)


def c3_upper(u):
    # c_3(u) for 3 <= u <= 5. Truncate the positive power series.
    assert 3 <= u <= 5
    x = (u - 3)/(u - 1)
    pol, h = Q(0), Q(0)
    for n in range(1, 16):
        if n % 2:
            h += Q(1, n)
        pol += 2*h*x**(n+1)/(n+1)
    return pol + 2*x**17/(1-x)


def upper_sum(lo, hi, b, fourth=False):
    # Decreasing integrand on [lo, hi] subset (0, 1/2).
    # Round each term upwards before summing.
    B, den = 10000, 10**10
    assert hi < Q(1, 2)
    assert (lo*B).denominator == (hi*B).denominator == 1
    total = 0
    for j in range(int(lo*B), int(hi*B)):
        t = Q(j, B)
        f = (c3_upper((1-t)/b) if fourth else log_bounds((1-t-b)/b)[1])/(t*(1-t))
        total += -((-den*f)//1)
    return Q(total, B*den)


def check(a,b,beta,target):
    theta = Q(4999,10000)
    assert 2*a < theta <= 4*a and 4*b + a > 1
    assert b < Q(303,1000) and b >= Q(235,1000)
    assert a < b < Q(1,3) < beta < Q(1,2)
    assert a+b >= Q(4,10)
    F = 2/theta*log_bounds(theta/a-1)[0]
    U = log_bounds(b*(theta-a)/(a*(theta-b)))[1]/theta
    C = upper_sum(a,b,b)
    E = c3_upper(1/b)
    if 3*b + a < 1:
        assert 4*b < 1
        C += upper_sum(a, b, b, True)
        E += upper_sum(b, 1-3*b, b, True)/4
    G = log_bounds((1-beta)/beta)[1]
    margin = F - U - (C + 2*E + 2*G)/theta
    print("a b beta",a,b,beta)
    scale = 10**8
    print("F lower, U C E G upper, units 10^-8:",
          (F*scale)//1, *[-((-scale*z)//1) for z in (U,C,E,G)])
    print("margin lower, units 10^-8:",(margin*scale)//1, "target",target)
    assert margin > target


if __name__ == "__main__":
    check(Q(3,20),Q(71,250),Q(999,2000),Q(1,100))
    check(Q(1,8),Q(3,10),Q(49,100),Q(3,100))
    check(Q(167,1000),Q(235,1000),Q(4999,10000),Q(1,500))
