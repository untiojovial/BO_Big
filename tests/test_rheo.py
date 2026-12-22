from fractions import Fraction as F
import numpy as np, pytest, sympy as sp
from mpmath import mp, mpf
from rheo_oed.extremal import Extremal, green
from rheo_oed.law import spacing, allocation, constants, optimal_frequencies, optimal_value, richardson_nodes, amplification
from rheo_oed.bounds import ambiguity
from rheo_oed.certificate import two_materials, readings, certify_upper
from rheo_oed import limits, relaxation

@pytest.fixture(autouse=True)
def precision():
    old = mp.dps; mp.dps = 50; yield; mp.dps = old

CASES = [([1], .1, 10, None), ([1, 2], .1, 10, None), ([.5, .55, .7, 3], .02, 50, None),
         ([1], .1, 10, 5), ([1, 1.5], .1, 10, 20), ([1, 1.3, 2], .05, 30, .7)]

@pytest.mark.parametrize("W,a,b,ref", CASES)
def test_primal_equals_dual_equals_closed_form(W, a, b, ref):
    e = Extremal(W, a, b, ref=ref)
    assert e.dual_residual() < 1e-40 and abs(e.primal_gap()) < 1e-40 and e.moment_residual() < 1e-40
    # |residual| <= E on a fine grid, not only at the nodes
    for r in [mpf(a) * (mpf(b) / a) ** (mpf(i) / 400) for i in range(401)]:
        assert abs(e.c + sum(g * k for g, k in zip(e.g, e.kernels(r)))) <= e.E * (1 + mpf(10) ** -30)

@pytest.mark.parametrize("W,a,b,ref", CASES)
def test_materials_are_indistinguishable(W, a, b, ref):
    A, B = Extremal(W, a, b, ref=ref).materials()
    assert all(m > 0 for m in list(A.values()) + list(B.values()))
    for w in W + ([ref] if ref else []):
        for K in (lambda r: w * w / (r * r + w * w), lambda r: w * r / (r * r + w * w)):
            assert abs(sum(m * K(r) for r, m in A.items()) - sum(m * K(r) for r, m in B.items())) < 1e-13
    if ref is None:
        assert abs(sum(A.values()) - 1) < 1e-40 and abs(sum(B.values()) - 1) < 1e-40

@pytest.mark.parametrize("W,a,b", [([1, 1.5], .1, 10), ([1, 2], .1, 10), ([1, 1.6], .3, 40), ([1], .02, 5)])
def test_exact_noise_formula_against_lp(W, a, b):
    e = Extremal(W, a, b); es = float(e.eps_star())
    for f in (0.2, 0.9):
        lo, up = ambiguity(W, a, b, f * es, tol=1e-7)
        assert lo - 1e-7 <= float(e.delta(f * es)) <= up + 1e-7
    assert ambiguity(W, a, b, 3 * es)[1] < float(e.delta(3 * es))      # only an upper bound beyond eps*

@pytest.mark.parametrize("n", range(2, 11))
def test_optimality_identity(n):
    y = sp.symbols("y"); U = sp.chebyshevu(n - 1, y)
    P = sp.expand(U - sp.chebyshevu(n - 2, y))
    assert sp.expand(P - sp.chebyshevt(n, y) + (y - 1) * U) == 0
    assert sp.LC(P, y) == 2 ** (n - 1)
    assert sp.rem(sp.expand(sp.diff(P, y) + (y - 1) * sp.diff(U, y)), sp.expand(U), y) == 0

@pytest.mark.parametrize("n", range(2, 8))
def test_pattern_is_the_minimiser(n):
    F_ = lambda d: d.sum() + (1 / (np.abs(d[:, None] - d[None]) + np.eye(n)).prod(1)).sum()
    d = np.array([float(t) for t in spacing(n)]) * 2 ** ((n - 1) / n)
    assert F_(d) == pytest.approx(n * 2 ** ((n - 1) / n), rel=1e-12)
    rng = np.random.default_rng(n)
    for _ in range(300):
        g = np.diff(d) * np.exp(rng.normal(0, rng.choice([.01, .1, 1]), n - 1))
        assert F_(np.r_[0, np.cumsum(g)]) >= F_(d) - 1e-12

def test_special_cases_and_allocation():
    t = spacing(3); assert abs((t[2] - t[1]) / (t[1] - t[0]) - 2) < 1e-40
    t, phi = spacing(5), (1 + mp.sqrt(5)) / 2
    assert abs((t[2] - t[1]) / (t[1] - t[0]) - phi**2) < 1e-40 and abs((t[3] - t[2]) / (t[1] - t[0]) - 2 * phi) < 1e-40
    for n in range(2, 8):
        t = spacing(n); w = [1 / abs(mp.fprod(x - y for y in t if y != x)) for x in t]
        assert max(abs(v / sum(w) - p) for v, p in zip(w, allocation(n))) < 1e-40

@pytest.mark.parametrize("n,ref", [(2, None), (3, None), (4, None), (3, 5)])
def test_leading_constant(n, ref):
    eps = mpf(10) ** -28; a, b = mpf(".1"), 10
    e = Extremal(optimal_frequencies(n, 1, a, b, eps, ref), a, b, ref=ref)
    d = constants(n, 1, a, b, ref)[0]
    assert abs((e.delta(eps) - d) / (optimal_value(n, 1, a, b, eps, ref) - d) - 1) < 1e-5 and e.eps_star() > eps

def test_green_is_decreasing_and_small_rate_bound():
    h = [green(w, .1, 1e9) for w in np.geomspace(.01, 100, 50)]
    assert all(x > y for x, y in zip(h, h[1:]))
    for w, v in zip(np.geomspace(.01, 100, 50), h):
        al = .1 / w; assert v ** 2 <= 2 * al + al ** 2 + 1e-6

def test_rational_certificates():
    A, B = two_materials([1, 2], [F(1, 10), F(411, 1000), F(1313, 1000), F(959, 250), F(10)])
    assert readings(A, [F(1), F(2)]) == readings(B, [F(1), F(2)]) and sum(A.values()) == sum(B.values()) == 1
    assert A[F(0)] > F(536, 1000) and F(0) not in B
    e = Extremal([1, 2], .1, 10); r = lambda v: F(round(float(v) * 10**9), 10**9)
    up = certify_upper([1, 2], F(1, 10), 10, 0, r(e.c), [r(v) for v in e.g], r(e.E) + F(1, 10**7))
    assert A[F(0)] < up < A[F(0)] + F(1, 10**5)
    assert certify_upper([1, 2], F(1, 10), 10, 0, r(e.c), [r(v) for v in e.g], r(e.E) - F(1, 1000)) is None

@pytest.mark.parametrize("n,w,a,b", [(1, 1, .1, 10), (2, 3, 1, 2), (3, .2, 2, 7), (5, 1, .01, 100), (6, 5, 4, 5)])
def test_constants_are_the_ones_proved_in_lean(n, w, a, b):
    """freqA and freqB of lean/RheoOED/FreqSlope.lean and FreqCert.lean."""
    w, a, b = mpf(w), mpf(a), mpf(b); h = green(w, a, b)
    X, Y = mp.sqrt(a * a + w * w), mp.sqrt(b * b + w * w)
    Q = 4 * (X * Y + a * b + w * w) * (a + 1j * w) * (b + 1j * w) / (b - a) ** 2
    dh = a * b / (w * X * Y * mp.tanh(h))
    d, A, B = constants(n, w, a, b)
    assert abs(d * mp.cosh(n * h) ** 2 - 1) < 1e-20
    assert abs(2 * d * mp.tanh(n * h) * dh / A - 1) < 1e-20
    assert abs(d * (abs((Q**n).real) + abs((Q**n).imag)) / w ** (n + 1) / B - 1) < 1e-20

@pytest.mark.parametrize("n", [3, 4, 5])
def test_equal_gaps_lose_little(n):
    eps = mpf(10) ** -30; a, b = mpf(".1"), 10
    d, A, B = constants(n, 1, a, b)
    s = (mpf(2) ** n * B * eps / (A * mp.factorial(n))) ** (mpf(1) / n)
    e = Extremal([1 + j * s for j in range(n)], a, b)
    ratio = (e.delta(eps) - d) / (optimal_value(n, 1, a, b, eps) - d)
    assert e.eps_star() > eps and abs(ratio - mpf(n) / 2 * (2 / mp.factorial(n)) ** (mpf(1) / n)) < 1e-4

@pytest.mark.parametrize("n,eps,tol", [(2, 1e-7, .01), (3, 1e-9, .02)])
def test_random_errors_and_repetitions(n, eps, tol):
    """Corollary 8: a linear programme (rates on a grid, disc replaced by a 96-gon) against the formula."""
    from scipy.optimize import linprog
    a, b = .3, 3.; d, A, _ = map(float, constants(n, 1, a, b))
    Q = 4 * (np.hypot(a, 1) * np.hypot(b, 1) + a * b + 1) * (a + 1j) * (b + 1j) / (b - a) ** 2
    s = (2 ** (n - 1) * d * abs(Q) ** n * eps / A) ** (1 / n)
    j = np.arange(n); w = 1 + s * (1 - np.cos(j * np.pi / n))
    r = np.r_[0, np.geomspace(a, b, 700)][:, None]; f = (r[:, 0] == 0) * 1.
    K = np.hstack([np.ones_like(r), w**2 / (r**2 + w**2), w * r / (r**2 + w**2)]); one = np.ones_like(r); O = np.zeros((len(r), n))
    t = np.arange(96) * np.pi / 48; norm = np.zeros((96 * n, 3 * n + 2))
    for i in j:
        norm[96 * i:96 * i + 96, [1 + i, 1 + n + i, 2 * n + 2 + i]] = np.c_[np.cos(t), np.sin(t), -np.ones(96)]
    sol = linprog(np.r_[np.zeros(2 * n + 1), 1, np.full(n, eps)], A_ub=np.vstack([np.hstack([K, -one, O]), np.hstack([-K, -one, O]), norm]),
                  b_ub=np.r_[f, -f, np.zeros(96 * n)], bounds=(None, None), method="highs")
    size = sol.x[2 * n + 2:]; weights = np.where(j == 0, 1 / n, 2 / n * np.cos(j * np.pi / 2 / n) ** 2)
    assert abs((2 * sol.fun - d) / (n * A * s) - 1) < tol
    assert np.abs(size / size.sum() - weights).max() < 3e-3

def test_published_example():
    A, B = two_materials([1, 2], [F(1, 10), F(2, 5), F(3, 2), F(4), F(10)])
    assert A[F(0)] == F(2574, 4831)
    assert readings(A, [F(1), F(2)]) == readings(B, [F(1), F(2)]) == [F(4019, 4831), F(710, 4831), F(8539, 9662), F(1127, 9662)]

@pytest.mark.parametrize("n,s", [(2, 2), (3, .3), (4, 2), (6, 10)])
def test_richardson_nodes_are_optimal(n, s):
    """Rescale random competitors to the same amplification: their product of nodes is larger."""
    z = richardson_nodes(n, s); L = amplification(z); best = mp.fprod(z); rng = np.random.default_rng(n)
    for size in (1e-3, .1, 1):
        for _ in range(10):
            gaps = [mpf(float(v)) * (q - p) for v, p, q in zip(np.exp(size * rng.normal(size=n - 1)), z, z[1:])]
            nodes = lambda c: [1 + c * mp.fsum(gaps[:j]) for j in range(n)]     # amplification decreases with c
            lo, hi = mpf(10) ** -4, mpf(10) ** 4
            for _ in range(70):
                mid = mp.sqrt(lo * hi); lo, hi = (mid, hi) if amplification(nodes(mid)) > L else (lo, mid)
            x = nodes(hi)
            assert amplification(x) <= L and mp.fprod(x) >= best * (1 - mpf(10) ** -15)
            if n > 2: assert mp.fprod(x) > best

def test_difference_curve_is_the_curve_of_the_pair():
    a, b, W = mpf(".2"), mpf(7), [mpf(1), mpf(3)]
    e = Extremal(W, a, b)
    for w in (".1", "2", "50"):
        z = mp.mpc(0, mpf(w))
        assert abs(mp.fsum(s * z / (z + r) for s, r in zip(e.sigma, e.nodes)) - limits.difference_curve(z, W, a, b)) < 1e-25

def test_exponent_is_the_harmonic_measure():
    a, b, w = mpf(".2"), mpf(2), mpf(1)
    al, be = limits._corners(a, b, w)
    I1 = mp.quad(lambda x: 2 / mp.sqrt(((al + x * x) ** 2 - 1) * (al + x * x - be)), [0, 1, 10, mp.inf])
    I2 = mp.quad(lambda x: 2 / mp.sqrt((x * x + 2) * (1 + x * x + be) * (1 + x * x + al)), [0, 1, 10, mp.inf])
    g = limits.exponent(a, b, w)
    assert abs(g - I1 / (I1 + I2)) < 1e-12 and g > limits.exponent_inf(a, w)
    assert abs(limits.exponent(a, mpf(10) ** 12, w) - limits.exponent_inf(a, w)) < 1e-9
    assert abs(limits.exponent_inf(1, 10**6) / (2 / mp.pi * mp.sqrt(mpf(2) / 10**6)) - 1) < 1e-5

@pytest.mark.parametrize("a, b, n", [("1", "5", 3), ("1", "5", 8), ("0.05", "20", 5)])
def test_optimal_design_and_power_law(a, b, n):
    a, b, w = mpf(a), mpf(b), mpf(1); g = limits.exponent(a, b, w)
    W, q, top = limits.optimal_design(a, b, w, n); e = Extremal(W, a, b)
    assert len(W) == n and w <= W[0] and top >= q ** (1 - g) * (1 - mpf(10) ** -20)
    # Delta <= (4 q + 2 sqrt(2) eps) / Theta(0), hence at most (4 + 2 sqrt 2) eps^gamma at eps = q
    assert e.delta(q) <= (4 + 2 * mp.sqrt(2)) * q / top <= (4 + 2 * mp.sqrt(2)) * q**g * (1 + mpf(10) ** -20)
    v = [limits.difference_curve(mp.mpc(0, mpf(10) ** (mpf(k) / 40)), W, a, b) for k in range(161)]
    eps = max(max(abs(z.real), abs(z.imag)) for z in v) / 2
    assert 1 < e.delta0 / eps**g < 7


def test_rule_of_the_optimal_design():
    a, b, w, n = mpf(1), mpf(5), mpf(1), 4
    W, q, top = limits.optimal_design(a, b, w, n)
    pa, pb = (mp.atanh(mp.tan(mp.atan(x) / 2)) for x in (a, b)); h, c = mp.tanh((pa + pb) / 2), mp.tanh((pb - pa) / 2)
    t = [c * mp.ellipfun("cd", (2 * j - 1) * mp.ellipk(c**4) / (2 * n), m=c**4) for j in range(1, 2 * n + 1)]
    P = [(h - x) / (1 - h * x) for x in t]
    B = lambda z: mp.fprod((p - z) / (1 - p * z) for p in P)
    rule = lambda z: (1 - z * z) * B(z) / (1 - z * z * B(z) * B(-z))
    s = [mp.sqrt(1 - (w / x) ** 2) + 1j * w / x for x in W]
    ell = lambda x: 1 + mp.fsum((1 - p**4) / abs(1 - p * p * x) ** 2 for p in P)
    g = [B(z) * (1 + z * z) / (2 * ell(z * z)) for z in s]
    for r in (0, a, 2, b):
        z = mp.tan(mp.atan(mpf(r) / w) / 2)
        comb = 1 / ell(1) + 2 * mp.fsum((k * p * (1 - z * z) / ((p - z) * (1 + p * z))).real for k, p in zip(g, s))
        assert abs(comb - rule(z)) < 1e-12 * top and (r == 0 or abs(rule(z)) <= 2 * q)
    assert abs(1 / ell(1) + 2 * mp.fsum(1 / ell(z * z) for z in s) - 1) < 1e-15
    assert 2 * mp.fsum(abs(k.real) + abs(k.imag) for k in g) <= mp.sqrt(2)

@pytest.mark.parametrize("n,T,a", [(2, "inf", 1), (3, "2", 0)])
def test_same_law_for_stress_relaxation(n, T, a):
    old, mp.dps = mp.dps, 40
    try:
        eps, T, b = mpf(10) ** -15, mpf(T), 20
        d, m, k = relaxation.law(n, 1, a, b, T); t, s = relaxation.optimal_times(n, 1, a, b, eps, T)
        best = relaxation.ambiguity(t[::-1], a, b, eps, T)
        assert abs((best - d) / (-n * k * m * s) - 1) < 1e-3
        for f in (.8, 1.25):                                    # moving any earlier reading makes it worse
            for j in range(1, n):
                u = list(t); u[j] = 1 - (1 - t[j]) * f
                assert relaxation.ambiguity(sorted(u), a, b, eps, T) > best
        _, g, x = relaxation.best_rule(t[::-1], a, b, T)
        sg = relaxation.extremal_weights(t[::-1], x, [2 * eps * mp.sign(v) for v in g])
        for y in (-1, -.3, .2, .8, 1):                          # the two materials differ by a Chebyshev polynomial
            F = mp.fsum(c * mp.exp(-r * (1 - s * (1 + y))) for c, r in zip(sg, x)) / (2 * eps)
            assert abs(F - mp.sign(m) * mp.chebyt(n, y)) < 1e-2
    finally:
        mp.dps = old
