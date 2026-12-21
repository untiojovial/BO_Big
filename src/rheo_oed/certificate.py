"""Exact rational certificates (fractions.Fraction only, no floating point).

* two_materials: two discrete materials with identical readings -> lower bound.
* certify_upper: an affine rule c + g.y whose worst-case error is proved with
  Bernstein coefficients on [a,b] -> upper bound.
"""
from __future__ import annotations

from fractions import Fraction as F
from math import comb


def readings(material, W):
    out = []
    for w in W:
        out.append(sum(m * w * w / (r * r + w * w) for r, m in material.items()))
        out.append(sum(m * w * r / (r * r + w * w) for r, m in material.items()))
    return out


def two_materials(W, rates):
    """rates: 2n+1 increasing rationals in [a,b]. Returns (A, B) with equal readings.

    A keeps mass at rate 0 (solid), B does not (liquid); both have total mass 1.
    """
    W = [F(w) for w in W]
    x = [F(0)] + [F(r) for r in rates]
    assert len(x) == 2 * len(W) + 2 and all(p < q for p, q in zip(x, x[1:]))
    w = []
    for i, xi in enumerate(x):
        v = F(1)
        for f in W:
            v *= xi * xi + f * f
        for k, xk in enumerate(x):
            if k != i:
                v /= xi - xk
        w.append(v)
    s = sum(v for v in w if v > 0)
    if w[0] < 0:
        s = -s
    w = [v / s for v in w]
    A = {xi: v for xi, v in zip(x, w) if v > 0}
    B = {xi: -v for xi, v in zip(x, w) if v < 0}
    return A, B


def _mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            r[i + j] += u * v
    return r


def _positive(poly, a, b, depth=40):
    """Prove poly >= 0 on [a,b] by Bernstein coefficients with bisection."""
    n = len(poly) - 1
    # coefficients of poly(a + (b-a) t)
    t = [F(0)] * (n + 1)
    for k, c in enumerate(poly):
        for i in range(k + 1):
            t[i] += c * comb(k, i) * F(a) ** (k - i) * (F(b) - F(a)) ** i
    bern = [sum(F(comb(i, k), comb(n, k)) * t[k] for k in range(i + 1)) for i in range(n + 1)]
    stack = [(bern, 0)]
    while stack:
        c, d = stack.pop()
        if min(c) >= 0:
            continue
        if c[0] < 0 or c[-1] < 0 or d == depth:
            return False
        left, right, cur = [c[0]], [c[-1]], c
        while len(cur) > 1:
            cur = [(u + v) / 2 for u, v in zip(cur, cur[1:])]
            left.append(cur[0]); right.append(cur[-1])
        stack += [(left, d + 1), (right[::-1], d + 1)]
    return True


def certify_upper(W, a, b, eps, c, g, t):
    """True iff |1_{0} - c - g.K| <= t on {0} U [a,b] is proved; then
    Delta_eps(W) <= 2 (t + eps |g|_1), returned as a Fraction (else None).
    g is ordered (g'_1, g''_1, g'_2, ...)."""
    W, a, b, eps, c, t = [F(w) for w in W], F(a), F(b), F(eps), F(c), F(t)
    g = [F(v) for v in g]
    if abs(1 - c - sum(g[::2])) > t:                       # rate 0: K' = 1, K'' = 0
        return None
    q = [F(1)]
    for w in W:
        q = _mul(q, [w * w, F(0), F(1)])
    num = [c * v for v in q]
    for j, w in enumerate(W):
        p = [g[2 * j] * w * w, g[2 * j + 1] * w]
        for k, u in enumerate(W):
            if k != j:
                p = _mul(p, [u * u, F(0), F(1)])
        for i, v in enumerate(p):
            num[i] += v
    for sign in (1, -1):                                   # t q +- num >= 0 on [a,b]
        if not _positive([t * u + sign * v for u, v in zip(q, num)], a, b):
            return None
    return 2 * (t + eps * sum(abs(v) for v in g))
