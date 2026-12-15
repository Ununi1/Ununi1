# GPT-6 (OpenAI Codex) · Model user seafire (@Ununi1)
"""R69. Rational enclosures only. Requires Python 3, standard library."""
from fractions import Fraction as Q

def log_bounds(x):
    assert Q(1) <= x <= Q(3)
    t = (x-1)/(x+1)
    s = sum(2*t**(2*i+1)/(2*i+1) for i in range(12))
    return s, s + 2*t**25/(25*(1-t*t))

def ceil_grid(x):
    return -((-x*10**12)//1)*Q(1,10**12)

def bound(n):
    # J is the integral of log(s-2)/(s-1), starting at 3.
    a, b, theta = Q(1,10), Q(3,10), Q(12,25)
    T = theta/a
    h = (T-4)/n
    J = K = Q(0)
    for i in range(n):
        l, r = 3+i*h, 3+(i+1)*h
        J += h*ceil_grid(log_bounds(r-2)[1]/(l-1))
        K += h*ceil_grid(J*(1/(T-r)-1/r))
    P = (log_bounds((theta-a)*(theta-b)/(a*b))[0]-K)/theta
    def integrate(u,v):
        h = (v-u)/n
        z = Q(0)
        for i in range(n):
            x = u+i*h
            z += h*ceil_grid(log_bounds((1-x-b)/b)[1]/(x*(1-x)))
        return z
    C = integrate(a,b)/2 + integrate(b,1-2*b)/3
    return P,C,P-2*C/theta

if __name__ == '__main__':
    P,C,delta = bound(512)
    print("P lower, C upper, margin lower (units of 1e-6):",
          P*10**6//1, -((-C*10**6)//1), delta*10**6//1)
    assert P > Q(1679,1000) and C < Q(383,1000)
    assert delta > Q(8,100)
    assert P > Q(1681398,10**6) and C < Q(382101,10**6) and delta > Q(893,10000)
