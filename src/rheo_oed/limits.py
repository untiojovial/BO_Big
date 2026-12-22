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


def equilibrium_frequencies(a, b, wmin, n):
    """w = wmin / sin(phi) at the quantiles (j - 1/2)/n of the equilibrium measure of the band."""
    al, be = _corners(mpf(a), mpf(b), wmin)
    rho = lambda p: 1 / mp.sqrt((be - mp.cos(p)) * (al - mp.cos(p)))
    cut = [mpf(10) ** -k for k in range(4, -1, -1)]
    mass = lambda p: mp.quad(rho, [p] + [c for c in cut if c > p] + [mp.pi / 2, mp.pi - p])
    total = mass(mpf(0))
    out = []
    for j in range(n):
        t = (j + mpf(1) / 2) / n
        p = mp.findroot(lambda p: mass(p) / total - t, (mpf(10) ** -9, mp.pi / 2), solver="anderson", tol=mpf(10) ** -18)
        out.append(wmin / mp.sin(p))
    return out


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
