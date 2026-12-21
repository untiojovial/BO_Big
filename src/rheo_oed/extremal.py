"""Exact extremal problem behind the ambiguity of the equilibrium modulus.

The material is a probability measure mu on S = {0} U [a,b] (relaxation rates).
One frequency w yields  K'(r) = w^2/(r^2+w^2)  and  K''(r) = w r/(r^2+w^2).
Everything here is explicit (no optimisation) and evaluated in mpmath.

Two settings:
* calibrated:   G(0) = mu(S) = 1 is known.
* uncalibrated: G(0) is unknown; theta is measured in units of G'(w_ref).
                Dividing by K'_ref turns the problem into the calibrated one with
                the poles +-i w_ref replaced by a single pole at infinity.
"""
from __future__ import annotations

from mpmath import mp, mpf, mpc


def green(w, a, b):
    """h(w): Green's function of C \\ [a,b] between 0 and the pole i w (w may be mp.inf)."""
    a, b, w = mpf(a), mpf(b), mpf(w)
    if mp.isinf(w):
        return mp.acosh((a + b) / (b - a))
    return mp.acosh((a * mp.sqrt(b * b + w * w) + b * mp.sqrt(a * a + w * w)) / ((b - a) * w))


def _s(r, a, b):
    """Conformal map C\\[a,b] -> right half-plane, s^2 = (r-a)/(r-b)."""
    s = mp.sqrt((mpc(r) - a) / (mpc(r) - b))
    return s if s.real > 0 else -s


class Extremal:
    """Noise-free extremal pair, dual certificate and exact small-noise formula."""

    def __init__(self, W, a, b, ref=None):
        self.a, self.b = mpf(a), mpf(b)
        self.W = [mpf(w) for w in W]                       # frequencies acting as poles
        self.ref = None if ref is None else mpf(ref)
        a, b = self.a, self.b
        self.H = mp.fsum(green(w, a, b) for w in self.W)
        if self.ref is not None:
            self.H += green(mp.inf, a, b) / 2
        self.delta0 = mp.sech(self.H) ** 2                  # Theorem A / A'
        self.E = self.delta0 / 2
        self.s = [_s(mpc(0, -w), a, b) for w in self.W]
        self.poles = [p for s in self.s for p in (s, mp.conj(s))]
        if self.ref is not None:
            self.poles.append(mpc(1))                       # s(infinity) = 1
        self._nodes()
        self._weights()
        self._coefficients()

    # T = (B+1/B)/2 with B(s) = prod (s+p)/(s-p); on s = i t it equals +-cos(phase)
    def T(self, r):
        s = _s(r, self.a, self.b) if r != self.b else None
        if s is None:
            return mpf(1)
        B = mp.fprod((s + p) / (s - p) for p in self.poles)
        return ((B + 1 / B) / 2).real

    def _nodes(self):
        N = len(self.poles)
        phase = lambda t: 2 * mp.fsum(mp.atan2(p.real, t + p.imag) for p in self.poles)
        nodes = [self.b]
        for k in range(1, N):
            f = lambda x: phase(mp.tan(x)) - mp.pi * k
            x = mp.findroot(f, (mpf(10) ** (-mp.dps // 2), mp.pi / 2 - mpf(10) ** (-mp.dps // 2)),
                            solver="anderson", tol=mpf(10) ** (-mp.dps + 8), maxsteps=500)
            t2 = mp.tan(x) ** 2
            nodes.append((self.a + self.b * t2) / (1 + t2))
        nodes.append(self.a)
        self.nodes = [mpf(0)] + sorted(nodes)

    def _weights(self):
        q = lambda r: mp.fprod(r * r + w * w for w in self.W)
        x = self.nodes
        w = [q(xi) / mp.fprod(xi - xk for k, xk in enumerate(x) if k != i) for i, xi in enumerate(x)]
        c = 2 / mp.fsum(abs(v) for v in w) * mp.sign(w[0])
        self.sigma = [c * v for v in w]                     # sigma = mu - nu, |sigma| = 2
        self.sign = [int(mp.sign(v)) for v in self.sigma]

    def kernels(self, r):
        """Row (K'_1, K''_1, ..., K'_n, K''_n [, K''_ref]) at rate r, in the working units."""
        u = mpf(1) if self.ref is None else (r * r + self.ref**2) / self.ref**2
        row = []
        for w in self.W:
            d = r * r + w * w
            row += [u * w * w / d, u * w * r / d]
        if self.ref is not None:
            row.append(r / self.ref)
        return row

    def _coefficients(self):
        """Dual certificate (c, g): 1_{0} - c - g.K = E*sign on the nodes, |.| <= E on S."""
        a, b = self.a, self.b
        g, res = [], []
        for j, (w, s) in enumerate(zip(self.W, self.s)):
            B = 2 * s
            for k, p in enumerate(self.poles):
                if k != 2 * j:
                    B *= (s + p) / (s - p)
            r = mpc(0, -w)
            ds = -(b - a) / (2 * s * (r - b) ** 2)
            gam = self.E * B / ds / mpc(0, w)
            if self.ref is not None:                        # undo the factor (r^2+ref^2)/ref^2
                gam /= (self.ref**2 - w * w) / self.ref**2
                gam *= self._orient
            g += [gam.real, -gam.imag]
            res.append(gam)
        if self.ref is not None:                            # coefficient of r/ref from two nodes
            x1, x2 = self.nodes[0], self.nodes[1]
            part = lambda x: mp.fsum(gi * ki for gi, ki in zip(g, self.kernels(x)))
            f1 = 1 - self.E * self.sign[0] - part(x1)       # = c + g_ref*0
            f2 = 0 - self.E * self.sign[1] - part(x2)
            g.append((f2 - f1) * self.ref / x2)
        self.g, self.gamma = g, res
        self.c = 1 - self.E * self.sign[0] - mp.fsum(gi * ki for gi, ki in zip(g, self.kernels(mpf(0))))
        self.g_norm = mp.fsum(abs(v) for v in g)

    @property
    def _orient(self):
        return mpf(-1)      # B(s(0)) < 0 because the pole s=1 lies beyond s(0) = sqrt(a/b) < 1

    def dual_residual(self):
        """Largest violation of the equioscillation identities (should be ~ 10^-dps)."""
        return max(abs((x == 0) - self.c - mp.fsum(g * k for g, k in zip(self.g, self.kernels(x)))
                       - self.E * s) for x, s in zip(self.nodes, self.sign))

    def primal_gap(self):
        """theta(sigma) - Delta_0: independent check of the closed form."""
        return self.sigma[0] - self.delta0

    def moment_residual(self):
        rows = [self.kernels(x) for x in self.nodes]
        m = [abs(mp.fsum(s * r[k] for s, r in zip(self.sigma, rows))) for k in range(len(rows[0]))]
        return max(m + [abs(mp.fsum(self.sigma))])

    def eps_star(self):
        """Largest eps for which Delta_eps(W) = Delta_0 + 2 eps |g|_1 holds exactly."""
        N = len(self.nodes)
        M, rhs = mp.matrix(N, N), mp.matrix(N, 1)
        for i, x in enumerate(self.nodes):
            M[0, i], M[1, i] = 1, self.sign[i]
            for k, v in enumerate(self.kernels(x)):
                M[2 + k, i] = v
        for k, v in enumerate(self.g):
            rhs[2 + k] = 2 * mp.sign(v)
        d = mp.lu_solve(M, rhs)
        return min([-s / d[i] for i, s in enumerate(self.sigma) if s * d[i] < 0] or [mp.inf])

    def delta(self, eps):
        """Upper bound for every eps; equality for eps <= eps_star()."""
        return self.delta0 + 2 * mpf(eps) * self.g_norm

    def materials(self):
        """The two indistinguishable materials as {rate: weight} (weights in physical units)."""
        u = lambda r: 1 if self.ref is None else (r * r + self.ref**2) / self.ref**2
        A = {x: s * u(x) for x, s in zip(self.nodes, self.sigma) if s > 0}
        B = {x: -s * u(x) for x, s in zip(self.nodes, self.sigma) if s < 0}
        return A, B
