"""R101 local criterion, finite checks for moduli 5 and 7.
GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
The original two-sided offset method is due to seafire.
Run with Python 3 and assertions enabled.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def five():
    signs = (-1, 1)
    for n, u in product(range(5), repeat=2):
        allowed = not (u and n in ((2*u) % 5, (-2*u) % 5))
        any_pair = strong_opposite = False
        for x, e, f in product(range(5), signs, signs):
            y = n - x
            weak = (x, y, x-e*u, y+e*u, y-f*u, x+f*u, x-2*e*u, y-2*f*u)
            if all(a % 5 for a in weak):
                any_pair = True
                if (e, f) == (1, -1) and (y+2*e*u) % 5 and (x+2*f*u) % 5:
                    strong_opposite = True
        assert any_pair == allowed == strong_opposite
    print("mod 5, all 25 cases agree")

def seven():
    q = [sorted({r*s % 7 for r in range(1, 6) for s in range(1, 7)
                if (r*s+r+s-t) % 7 == 0}) for t in range(7)]
    assert q == [[1, 3, 4], [2, 4, 6], [1, 4], [1, 2, 3],
                 [5, 6], [2, 5], [2, 3, 4, 5, 6]]
    print("mod 7, Q", q)
    bad = []
    for n in range(7):
        row = []
        for x in range(1, 7):
            if x == n:
                continue
            excluded = {n, 4*x % 7, 4*(n+x) % 7}
            for t in range(7):
                if set(q[t]) <= excluded:
                    row.append((x, (x-t) % 7))
        bad.append(sorted(row))
        print("n", n, "bad (X,U)", sorted(row))
        for u in range(7):
            assert sum(a == u for _, a in row) <= 2
    assert bad == [[], [(3, 5)], [(1, 3), (3, 5), (3, 6)], [],
                   [(2, 0), (2, 2), (5, 3)], [(4, 6), (6, 1)],
                   [(2, 0), (3, 6), (4, 0), (4, 6)]]

    # A separate check in unscaled row coordinates, with 5k normalized to 1.
    for n, u, a, b in product(range(7), range(7), (-1, 1), (-1, 1)):
        common = set(range(7))
        for e, sign in ((1, a), (-1, b)):
            possible = set()
            for r, s in product(range(1, 7), repeat=2):
                q0 = r*s
                d = s+sign*r+u
                x = q0+e*d
                z = q0-e*d
                if all(w % 7 for w in (r+e, q0, n-q0, x, n-x, z, n-z)):
                    possible.add((x if e == 1 else n-x) % 7)
            common.intersection_update(possible)
        assert common
    print("mod 7, both slopes invertible for all 196 parameter choices")

if __name__ == "__main__":
    five()
    seven()
