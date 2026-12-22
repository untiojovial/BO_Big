"""Fundamental limit: with every frequency above w_min the ambiguity is of order eps^gamma."""
from __future__ import annotations

from mpmath import mp, mpf, mpc


def _corners(a, b, wmin):
    return mp.sqrt(1 + (mpf(wmin) / a) ** 2), mp.sqrt(1 + (mpf(wmin) / b) ** 2) if b != mp.inf else mpf(1)


def exponent(a, b, wmin):
    """gamma: harmonic measure, seen from 0, of the band {i w : |w| >= wmin} in C minus [-b,-a]."""
    ta = a / mp.hypot(a, wmin)
    tb = mpf(1) if b == mp.inf else b / mp.hypot(b, wmin)
    m = (1 + ta) * (1 - tb) / ((1 + tb) * (1 - ta))
    return mp.ellipf(mp.asin(mp.sqrt(ta * (1 + tb) / (tb * (1 + ta)))), m) / mp.ellipk(m)


def exponent_inf(a, wmin):
    """Limit b = infinity; a lower bound of gamma for every b."""
    return 2 / mp.pi * mp.acos(mp.tan(mp.atan(mpf(wmin) / a) / 2))


def frequencies_per_log(a, b, wmin):
    """M such that about M log(1/eps) frequencies are as good as the whole band."""
    ta, tb = a / mp.hypot(a, wmin), b / mp.hypot(b, wmin)
    m = (1 + ta) * (1 - tb) / ((1 + tb) * (1 - ta))
    return mp.ellipk(1 - m) / (2 * mp.pi * mp.ellipk(m))


def optimal_design(a, b, wmin, n):
    """The n frequencies of the fundamental limit, with q = exp(-n/M) and the value Theta(0) of the rule at the zero rate.

    With p = tan(arctan(r/wmin)/2) and t = (h-p)/(1-hp) the band [a,b] is |t| <= c. The Blaschke product with the 2n
    zeros c cd((2j-1)K/2n), modulus c^2, is at most 2q there, and the frequencies are the poles of the rule built on it.
    """
    a, b, wmin = mpf(a), mpf(b), mpf(wmin)
    pa, pb = (mp.atanh(mp.tan(mp.atan(x / wmin) / 2)) for x in (a, b))
    h, c = mp.tanh((pa + pb) / 2), mp.tanh((pb - pa) / 2)
    K = mp.ellipk(c**4)
    t = [c * mp.ellipfun("cd", (2 * j - 1) * K / (2 * n), m=c**4) for j in range(1, 2 * n + 1)]
    p = [(h - x) / (1 - h * x) for x in t]
    phase = lambda y: y + mp.fsum(y + 2 * mp.atan2(s * s * mp.sin(y), 1 - s * s * mp.cos(y)) for s in p)
    W = []
    for k in range(n, 0, -1):
        lo, hi = mpf(0), mp.pi
        for _ in range(mp.prec + 5):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if phase(mid) < 2 * mp.pi * k else (lo, mid)
        W.append(wmin / mp.sin(lo / 2))
    return W, mp.exp(-n / frequencies_per_log(a, b, wmin)), mp.fprod(p)


def _inverse_blaschke(z, W, a, b):
    s = lambda z: mp.sqrt((z + a) / (z + b))
    t = mpc(1)
    for w in W:
        p = s(mpc(0, w))
        t *= (s(z) + p) * (s(z) + mp.conj(p)) / ((s(z) - p) * (s(z) - mp.conj(p)))
    return t


def difference_curve(z, W, a, b):
    """int z/(z+r) d(mu-nu)(r) for the extremal pair of the calibrated design W, in closed form."""
    e0, e = _inverse_blaschke(mpf(0), W, a, b).real, _inverse_blaschke(z, W, a, b)
    return 2 * mp.tanh(mp.log(e0) / 2) * mp.sqrt(a * b) / (mp.sqrt(z + a) * mp.sqrt(z + b) * (e - 1 / e) / 2)
