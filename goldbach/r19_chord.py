"""Rational checks for the chord bounds in R19-chord.md. Python 3.9+.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
"""
from fractions import Fraction as Q

EPS = Q(3, 10**14)


def log_lower(r):
    """Truncate log(r) = 2 atanh((r-1)/(r+1))."""
    assert Q(1) <= r <= 3
    v = (r - 1) / (r + 1)
    assert 2 * v**41 / (41 * (1 - v*v)) < EPS
    return 2 * sum(v**(2*j+1) / (2*j+1) for j in range(20))


def log_upper(r):
    return log_lower(r) + EPS


def W_upper(u):
    y = (u - 3) / (u - 1)
    assert 0 <= y < 1

    def J(j):
        return log_upper(1 / (1-y)) - sum(y**i / i for i in range(1, j+1))

    return 2 * (J(1) + J(3)/3 + J(5)/(5*(1-y*y)))


def F_upper(u):
    assert Q('3.25') < u < Q('3.55')
    return log_upper(u-1) + W_upper(u)


def verify():
    b = Q(47, 200)
    u = 1 / b
    assert W_upper(u) < Q('0.208802')
    assert (u-4)**3 / 36 < Q('0.000463')
    assert W_upper(u) + (u-4)**3 / 36 < Q('0.20927')
    for a, row in [
        (Q(21, 125), '1.60263 .218572 .201008 .985661 .827196 .38172 .00211'),
        (Q(1, 6), '1.62658 .223783 .205366 .988860 .827196 .39117 .00716'),
    ]:
        lower, left, right, fa, fb, both, gap = map(Q, row.split())
        assert 2 * log_lower((Q(1, 2)-a)*(Q(1, 2)-b)/(a*b)) > lower
        r, s = b*(1-a)/(a*(1-b)), (1-a)/(1-b)
        assert (b*log_upper(r) - log_lower(s))/(b-a) < left
        assert (log_upper(s) - a*log_lower(r))/(b-a) < right
        assert F_upper((1-a)/b) < fa
        assert F_upper((1-b)/b) < fb
        assert left*fa + right*fb < both
        assert lower - 4*Q('0.20927') - 2*both == gap
        print('alpha', a, 'certified main-term gap >', gap)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    verify()
