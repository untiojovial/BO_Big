"""The same design law for relaxation G(t) = int exp(-r t) dmu(r), read at times t <= tmax.

Target: G(T) for a later time T, or the permanent part G(inf) (T = mp.inf, which needs a > 0).
"""
from __future__ import annotations

from mpmath import mp, mpf


def _basis(times, confluent):
    if not confluent:
        return [(lambda r, t=t: mp.exp(-r * t), lambda r, t=t: -t * mp.exp(-r * t)) for t in times]
    t0, n = times[0], len(times)
    return [(lambda r, j=j: r**j * mp.exp(-r * t0) / mp.factorial(j),
             lambda r, j=j: ((j * r ** (j - 1) if j else 0) - t0 * r**j) * mp.exp(-r * t0) / mp.factorial(j))
            for j in range(n)]


def best_rule(times, a, b, T=mp.inf, confluent=False):
    """Noise-free optimum by exchange: (ambiguity, coefficients, extremal rates).

    confluent=True: all readings merged at times[0] (value and derivatives).
    """
    a, b, n = mpf(a), mpf(b), len(times)
    basis = _basis(times, confluent)
    f = (lambda r: mpf(r == 0)) if T == mp.inf else (lambda r: mp.exp(-r * T))
    df = (lambda r: mpf(0)) if T == mp.inf else (lambda r: -T * mp.exp(-r * T))
    fixed = [mpf(0)] if T == mp.inf else []
    k = n + 2 - len(fixed)
    grid = [a + (b - a) * (mpf(i) / 500) ** 3 for i in range(501)]
    x = [a + (b - a) * (mpf(i) / (k - 1)) ** 2 for i in range(k)]
    for _ in range(80):
        M, y = mp.matrix(n + 2), mp.matrix(n + 2, 1)
        for i, r in enumerate(fixed + x):
            M[i, 0], M[i, n + 1], y[i] = 1, (-1) ** i, f(r)
            for j, (u, _) in enumerate(basis):
                M[i, j + 1] = u(r)
        c = mp.lu_solve(M, y)
        de = lambda r: df(r) - mp.fsum(c[j + 1] * du(r) for j, (_, du) in enumerate(basis))
        v = [de(r) for r in grid]
        new = [a] + [mp.findroot(de, (p, q), solver="anderson", tol=mpf(10) ** (-2 * mp.dps + 20), verify=False)
                     for p, q, s, t in zip(grid, grid[1:], v, v[1:]) if s * t < 0]
        new = new + [b] if len(new) < k else new
        if len(new) != k:
            raise ArithmeticError("unexpected number of extremal rates")
        step, x = max(abs(p - q) for p, q in zip(new, x)), new
        if step < mpf(10) ** (-mp.dps // 2):
            break
    return 2 * abs(c[n + 1]), [c[j + 1] for j in range(n)], fixed + x


def extremal_weights(times, x, readings, confluent=False):
    """Signed measure on x: zero mass, total variation 2 (signs +-+...), prescribed readings."""
    basis, N = _basis(times, confluent), len(x)
    M, y = mp.matrix(N), mp.matrix(N, 1)
    for i, r in enumerate(x):
        M[0, i], M[N - 1, i] = 1, (-1) ** i
        for j, (u, _) in enumerate(basis):
            M[j + 1, i] = u(r)
    for j, v in enumerate(readings):
        y[j + 1] = v
    y[N - 1] = 2
    return list(mp.lu_solve(M, y))


def ambiguity(times, a, b, eps, T=mp.inf):
    """Delta_0 + 2 eps |g|_1 (an upper bound always; exact for small eps)."""
    d, g, _ = best_rule(times, a, b, T)
    return d + 2 * mpf(eps) * mp.fsum(abs(v) for v in g)


def law(n, tmax, a, b, T=mp.inf):
    """(d, m, kappa) of the universal law: excess n |kappa m| s with s = 2 (eps/|m|)^(1/n)."""
    d, g, x = best_rule([mpf(tmax)] * n, a, b, T, confluent=True)
    sigma = extremal_weights([mpf(tmax)] * n, x, [0] * n, confluent=True)
    m = mp.fsum(w * r**n * mp.exp(-r * tmax) for w, r in zip(sigma, x)) / mp.factorial(n)
    return d, m, g[-1]


def optimal_times(n, tmax, a, b, eps, T=mp.inf):
    """tmax - 4 (eps/|m|)^(1/n) sin^2((j-1) pi/2n)."""
    _, m, _ = law(n, tmax, a, b, T)
    s = 2 * (mpf(eps) / abs(m)) ** (mpf(1) / n)
    return [mpf(tmax) - 2 * s * mp.sin(j * mp.pi / (2 * n)) ** 2 for j in range(n)], s
