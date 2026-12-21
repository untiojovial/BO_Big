"""Convergence of the true small-noise optimum to the closed-form law, n = 2..5."""
import json, sys, pathlib
from concurrent.futures import ProcessPoolExecutor
from mpmath import mp, mpf
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.extremal import Extremal
from rheo_oed.law import optimal_frequencies, optimal_value, constants, spacing

def optimum(n, a, b, eps, ref):
    """Newton in log-gaps on the exact formula Delta_0 + 2 eps |g|_1."""
    W = optimal_frequencies(n, 1, a, b, eps, ref)
    q = [mp.log(v - u) for u, v in zip(W, W[1:])]
    def f(z):
        w = [mpf(1)]
        for v in z: w.append(w[-1] + mp.exp(v))
        return Extremal(w, a, b, ref=ref).delta(eps)
    H, m = mpf(10) ** -10, n - 1
    for _ in range(25):
        e = lambda *s: [v + H * sum(1 if i == k else -1 if i == -k - 1 else 0 for i in s) for k, v in enumerate(q)]
        f0 = f(q); P = [f(e(i)) for i in range(m)]; M = [f(e(-i - 1)) for i in range(m)]
        gr = mp.matrix([(p - r) / (2 * H) for p, r in zip(P, M)]); He = mp.matrix(m, m)
        for i in range(m):
            He[i, i] = (P[i] - 2 * f0 + M[i]) / H**2
            for j in range(i):
                He[i, j] = He[j, i] = (f(e(i, j)) - P[i] - P[j] + 2 * f0 - M[i] - M[j] + f(e(-i - 1, -j - 1))) / (2 * H**2)
        d = mp.lu_solve(He, -gr); st = max(abs(v) for v in d); k = min(1, mpf("0.5") / st) if st else 1
        q = [u + k * v for u, v in zip(q, d)]
        if st < mpf(10) ** -12: break
    w = [mpf(1)]
    for v in q: w.append(w[-1] + mp.exp(v))
    return w, Extremal(w, a, b, ref=ref)

def job(args):
    n, k, ref = args; mp.dps = 50
    a, b, eps = "0.1", 10, mpf(10) ** -k
    w, e = optimum(n, a, b, eps, ref); g = [v - u for u, v in zip(w, w[1:])]
    d = constants(n, 1, a, b, ref)[0]; t = spacing(n); tg = [v - u for u, v in zip(t, t[1:])]
    return {"n": n, "k": k, "ref": ref, "gap_ratios": [float(x / g[0]) for x in g], "law_ratios": [float(x / tg[0]) for x in tg],
            "value": float(e.delta(eps)), "excess": float(e.delta(eps) - d), "law_excess": float(optimal_value(n, 1, a, b, eps, ref) - d), "eps_star_over_eps": float(e.eps_star() / eps)}

if __name__ == "__main__":
    J = [(n, k, None) for n in (2, 3, 4, 5) for k in (6, 8, 10, 12, 16, 20)] + [(3, k, 5) for k in (8, 12, 16, 20)]
    with ProcessPoolExecutor(4) as ex: rows = list(ex.map(job, J, chunksize=1))
    (ROOT / "results/e3_law.json").write_text(json.dumps(rows, indent=1))
    for r in rows: print(r["n"], r["k"], r["ref"], [round(x, 5) for x in r["gap_ratios"]], "law", [round(x, 5) for x in r["law_ratios"]], "excess/law", round(r["excess"] / r["law_excess"], 6), "eps*/eps %.3g" % r["eps_star_over_eps"])
