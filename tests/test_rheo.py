from fractions import Fraction as F
import numpy as np, pytest, sympy as sp
from mpmath import mp, mpf
from rheo_oed.extremal import Extremal, green
from rheo_oed.law import spacing, allocation, constants, optimal_frequencies, optimal_value, richardson_nodes, amplification
from rheo_oed.bounds import ambiguity
from rheo_oed.certificate import two_materials, readings, certify_upper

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

@pytest.mark.parametrize("n", [3, 4, 5])
def test_equal_gaps_lose_little(n):
    eps = mpf(10) ** -30; a, b = mpf(".1"), 10
    d, A, B = constants(n, 1, a, b)
    s = (mpf(2) ** n * B * eps / (A * mp.factorial(n))) ** (mpf(1) / n)
    e = Extremal([1 + j * s for j in range(n)], a, b)
    ratio = (e.delta(eps) - d) / (optimal_value(n, 1, a, b, eps) - d)
    assert e.eps_star() > eps and abs(ratio - mpf(n) / 2 * (2 / mp.factorial(n)) ** (mpf(1) / n)) < 1e-4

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
