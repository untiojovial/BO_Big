"""Checks of the fundamental limit (eps^gamma) and of the law for stress relaxation. 40 digits, two-sided."""
import json, sys, pathlib
from concurrent.futures import ProcessPoolExecutor
from mpmath import mp, mpf, mpc
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.extremal import Extremal
from rheo_oed.limits import exponent, exponent_inf, frequencies_per_log, optimal_design, difference_curve
from rheo_oed.relaxation import law, optimal_times, ambiguity, best_rule, extremal_weights


def limit(job):
    """The optimal design with n frequencies: explicit pair (lower bound), explicit rule (upper bound)."""
    a, b, n = job
    mp.dps = 40
    a, b, w = mpf(a), mpf(b), mpf(1)
    W, q, top = optimal_design(a, b, w, n)
    e = Extremal(W, a, b)
    v = [difference_curve(mpc(0, w * mpf(10) ** (5 * (mpf(k) / 600) ** 2)), W, a, b) for k in range(601)]
    eps = max(max(abs(z.real), abs(z.imag)) for z in v) / 2     # the pair is indistinguishable on the sampled band
    g = exponent(a, b, w)
    return {"a": float(a), "b": float(b), "n": n, "eps": float(eps), "gamma": float(g), "gamma_inf": float(exponent_inf(a, w)),
            "M": float(frequencies_per_log(a, b, w)), "lower": float(e.delta0), "upper": float(e.delta(eps)),
            "lower_over_power": float(e.delta0 / eps**g), "upper_over_power": float(e.delta(eps) / eps**g),
            "q": float(q), "guarantee_over_power": float((4 + 2 * mp.sqrt(2)) * q / top / q**g), "rule_at_zero_over_power": float(top / q ** (1 - g))}


def relaxation(job):
    """Law for readings of G(t), t <= 1: value, competitors and the difference curve of the least favourable pair."""
    n, T, a, k = job
    mp.dps = 45
    a, b, T, eps = mpf(a), mpf(20), mpf(T), mpf(10) ** -k
    d, m, kap = law(n, 1, a, b, T)
    t, s = optimal_times(n, 1, a, b, eps, T)
    t = t[::-1]
    _, g, x = best_rule(t, a, b, T)
    sg = extremal_weights(t, x, [2 * eps * mp.sign(v) for v in g])
    F = lambda u: mp.fsum(c * mp.exp(-r * u) for c, r in zip(sg, x)) / (2 * eps)
    X = [mpf(i) / 60 - 1 for i in range(121)]
    curve = [F(1 - s * (1 + y)) for y in X]
    return {"n": n, "T": None if T == mp.inf else float(T), "a": float(a), "k": k, "d": float(d), "m": float(m), "s": float(s),
            "excess_over_law": float((ambiguity(t, a, b, eps, T) - d) / (-n * kap * m * s)),
            "alternates": all((-1) ** i * c > 0 for i, c in enumerate(sg)), "sign": int(mp.sign(m)),
            "curve": [float(v) for v in curve], "max_distance_to_Tn": float(max(abs(v - mp.sign(m) * mp.chebyt(n, y)) for v, y in zip(curve, X)))}


if __name__ == "__main__":
    A = [(a, b, n) for a, b in (("1", "5"), ("0.2", "5"), ("0.05", "5")) for n in (1, 2, 3, 4, 6, 8, 11, 14)]
    B = [(n, T, a, k) for n, ks in ((2, (8, 12)), (3, (6, 9, 15)), (4, (16, 24))) for T, a in (("inf", "1"), ("2", "0"), ("5", "0")) for k in ks]
    with ProcessPoolExecutor() as p:
        r1, r2 = p.map(limit, A), p.map(relaxation, B)
        r = {"limit": list(r1), "relaxation": list(r2)}
    (ROOT / "results" / "e9_limit_and_universality.json").write_text(json.dumps(r, indent=1))
    for q in r["limit"]:
        print({k: (float(f"{v:.4g}")) for k, v in q.items()})
    for q in r["relaxation"]:
        print({k: v for k, v in q.items() if k != "curve"})
