"""How good is the closed-form design at realistic noise? Four designs, two-sided bounds."""
import json, sys, pathlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import minimize, minimize_scalar
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.bounds import ambiguity, value
from rheo_oed.law import optimal_frequencies, spacing

B = 100.0
def patterned(n, s):                       # Chebyshev pattern with free scale
    return 1 + s * np.array([float(t) for t in spacing(n)])

def job(args):
    a, eps, n = args
    v = lambda W: value(W, a, B, eps)
    out = {"a": a, "eps": eps, "n": n}
    law = [float(w) for w in optimal_frequencies(n, 1, a, B, eps)]
    sweep = list(np.geomspace(1, 100, n)) if n > 1 else [1.0]
    designs = {"log_sweep_2dec": sweep, "law_asymptotic": law}
    if n > 1:
        ls = np.linspace(np.log(0.05), np.log(100), 24)
        f = lambda z: v(patterned(n, np.exp(z)))
        z0 = ls[np.argmin([f(z) for z in ls])]
        z = minimize_scalar(f, bounds=(z0 - .4, z0 + .4), method="bounded", options={"xatol": 1e-3}).x
        designs["pattern_best_scale"] = list(patterned(n, np.exp(z)))
        F = lambda q: v(1 + np.cumsum(np.r_[0, np.exp(np.clip(q, -9, 9))]))
        starts = [np.log(np.diff(designs["pattern_best_scale"])), np.log(np.diff(np.geomspace(1, 10, n)))]
        best = min((minimize(F, q, method="Nelder-Mead", options={"xatol": 1e-3, "fatol": 1e-7, "maxfev": 220}) for q in starts), key=lambda r: r.fun)
        designs["numerical_optimum"] = list(1 + np.cumsum(np.r_[0, np.exp(best.x)]))
    for k, W in designs.items():
        lo, up = ambiguity(W, a, B, eps, tol=1e-5)
        out[k] = {"W": [round(float(w), 5) for w in W], "lower": lo, "upper": up}
    return out

def limit(args):                           # dense sweep: what no design with w >= 1 can beat (approx.)
    a, eps = args
    lo, up = ambiguity(np.unique(np.r_[np.geomspace(1, 1000, 60), np.linspace(1, 6, 25)]), a, B, eps, tol=1e-4, rounds=4)
    return {"a": a, "eps": eps, "lower": lo, "upper": up}

if __name__ == "__main__":
    P = [(a, e) for a in (0.1, 0.01) for e in (1e-2, 3e-3, 1e-3, 1e-4)]
    with ProcessPoolExecutor(4) as ex:
        lim = list(ex.map(limit, P))
        rows = list(ex.map(job, [(a, e, n) for a, e in P for n in (1, 2, 3, 4)]))
    (ROOT / "results/e4_finite_noise.json").write_text(json.dumps({"rows": rows, "dense_limit": lim}, indent=1))
    for l in lim: print("dense", l)
    for r in rows:
        print(r["a"], r["eps"], r["n"], {k: (round(v["lower"], 4), round(v["upper"] - v["lower"], 6)) for k, v in r.items() if isinstance(v, dict)}, r.get("numerical_optimum", {}).get("W"))
