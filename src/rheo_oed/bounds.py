"""Two-sided bounds on Delta_eps(W) for any noise level (semi-infinite LP + exchange)."""
from __future__ import annotations

import numpy as np
from scipy.optimize import linprog


def kernel(W, r):
    """Rows r, columns (K'_1..K'_n, K''_1..K''_n)."""
    W, r = np.asarray(W, float), np.asarray(r, float)[:, None]
    d = r**2 + W**2
    return np.hstack([W**2 / d, W * r / d])


def grid(a, b, N):
    cheb = a + (b - a) * (1 - np.cos(np.linspace(0, np.pi, N))) / 2
    g = np.unique(np.clip(np.r_[cheb, np.geomspace(a, b, N)], a, b))
    return np.r_[0.0, g]


def _dual_lp(W, r, eps):
    k = kernel(W, r)
    f, o, m = (r == 0) * 1.0, np.ones((len(r), 1)), k.shape[1]
    A = np.vstack([np.hstack([-o, -o, -k, k]), np.hstack([-o, o, k, -k])])
    s = linprog(np.r_[1, 0, np.broadcast_to(eps, 2 * m)], A_ub=A, b_ub=np.r_[-f, f],
                bounds=[(0, None), (None, None)] + [(0, None)] * (2 * m), method="highs")
    if s.status != 0:
        raise RuntimeError(s.message)
    return 2 * s.fun, s.x[1], s.x[2:2 + m] - s.x[2 + m:]


def ambiguity(W, a, b, eps, N=150, tol=1e-7, rounds=12, full=False):
    """Return (lower, upper) with lower <= Delta_eps(W) <= upper (float arithmetic).

    lower: any grid restricts the admissible materials, so the LP value is a lower bound.
    upper: any affine estimator c + g.y is feasible for the dual; its sup-error is
           evaluated on a fine grid and refined at each local maximum.
    """
    r = grid(a, b, N)
    fine = grid(a, b, 6000)
    kf, best = kernel(W, fine), None
    for _ in range(rounds):
        low, c, g = _dual_lp(W, r, eps)
        res = np.abs((fine == 0) - c - kf @ g)
        i = np.flatnonzero((res[1:-1] >= res[:-2]) & (res[1:-1] >= res[2:])) + 1
        i = i[i > 1]
        x, y0, y1, y2 = fine[i], res[i - 1], res[i], res[i + 1]
        curv = np.maximum(2 * y1 - y0 - y2, 0)              # generous local interpolation error
        up = 2 * (max(res.max(), (y1 + curv).max(initial=0)) + np.sum(eps * np.abs(g)))
        if best is None or up < best[1]:
            best = (low, up, c, g)
        best = (max(best[0], low),) + best[1:]
        if best[1] - best[0] < tol:
            break
        r = np.unique(np.r_[r, x])
    return best if full else best[:2]


def value(W, a, b, eps, N=120):
    """Fast LP value on a fixed grid (used inside the outer search)."""
    return _dual_lp(np.sort(W), grid(a, b, N), eps)[0]
