"""Closed-form small-noise law: value, frequencies and replicate allocation (Theorem B)."""
from __future__ import annotations

from mpmath import mp, mpf, mpc

from .extremal import _s, green


def spacing(n):
    """Universal pattern 1 - cos(j pi/n), j = 0..n-1 (extrema of T_n without the last one)."""
    return [2 * mp.sin(j * mp.pi / (2 * n)) ** 2 for j in range(n)]


def allocation(n):
    """Optimal fraction of replicates per frequency: 1/n, then (2/n) cos^2(j pi/2n)."""
    return [mpf(1) / n] + [mpf(2) / n * mp.cos(j * mp.pi / (2 * n)) ** 2 for j in range(1, n)]


def constants(n, w0, a, b, ref=None):
    """(d_n, A, B): Delta_eps(W) ~ d_n + A sum(delta) + B eps sum_j 1/prod|delta_j-delta_k|.

    n counts the frequencies that cluster at w0; ref is the optional normalising
    frequency of the uncalibrated setting (fixed, away from w0).
    """
    w0, a, b = mpf(w0), mpf(a), mpf(b)
    h = green(w0, a, b)
    H = n * h + (green(mp.inf, a, b) / 2 if ref is not None else 0)
    dC = -(a * b * b / mp.sqrt(b * b + w0 * w0) + b * a * a / mp.sqrt(a * a + w0 * w0)) / ((b - a) * w0**2)
    dh = dC / mp.sinh(h)                                    # h'(w0) < 0
    d = mp.sech(H) ** 2
    A = -2 * d * mp.tanh(H) * dh
    s = _s(mpc(0, -w0), a, b)
    ds = -(b - a) / (2 * s * (mpc(0, -w0) - b) ** 2)
    G = (d / 2) / (mpc(0, w0) * ds) * (2 * s * s.real / mpc(0, s.imag)) ** n / (mpc(0, -1) * ds) ** (n - 1)
    if ref is not None:
        ref = mpf(ref)
        G *= (s + 1) / (s - 1) * ref**2 / (ref**2 - w0**2)
    return d, A, 2 * (abs(G.real) + abs(G.imag))


def scale(n, w0, a, b, eps, ref=None):
    _, A, B = constants(n, w0, a, b, ref)
    return (mpf(2) ** (n - 1) * B * mpf(eps) / A) ** (mpf(1) / n)


def optimal_frequencies(n, w0, a, b, eps, ref=None):
    """w_j = w0 + s (1 - cos((j-1) pi/n)), s = (2^(n-1) B eps/A)^(1/n)."""
    s = scale(n, w0, a, b, eps, ref)
    return [mpf(w0) + s * t for t in spacing(n)]


def optimal_value(n, w0, a, b, eps, ref=None):
    """d_n + n A^(1-1/n) (2^(n-1) B eps)^(1/n)."""
    d, A, _ = constants(n, w0, a, b, ref)
    return d + n * A * scale(n, w0, a, b, eps, ref)


def richardson_nodes(n, s):
    """1 + s (1 - cos(j pi/n)): the nodes of Krebsbach, Trauzettel and Calzona (2022), optimal by Theorem 14."""
    return [1 + mpf(s) * t for t in spacing(n)]


def amplification(x):
    """Sum of the absolute Lagrange coefficients of the extrapolation from the nodes x to 0."""
    return mp.fsum(abs(mp.fprod(xk / (xk - xj) for k, xk in enumerate(x) if k != j)) for j, xj in enumerate(x))
