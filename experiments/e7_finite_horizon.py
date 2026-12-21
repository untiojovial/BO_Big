"""No lower rate a: predict G(T) at a finite horizon instead of G(infinity).

Rates in [0, b]; target f(r) = exp(-r T). Duality is unchanged (f is continuous), so
Delta = 2 min |f - c - g.K| + eps |g|_1. Dense sweep in [1, 1000], w_min = 1.
Also: excess of equal gaps over the optimal pattern at small noise, (n/2)(2/n!)^(1/n).
"""
import json, math, sys, pathlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import linprog
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.bounds import kernel

W = np.unique(np.r_[np.geomspace(1, 1000, 45), np.linspace(1, 6, 15)])
def bracket(args):
    T, eps = args; b = 300.0
    fine = np.r_[0.0, np.geomspace(1e-6, b, 8001)]
    r = fine[::20]; F, K = np.exp(-fine * T), kernel(W, fine)
    for _ in range(6):
        k, f = kernel(W, r), np.exp(-r * T); o = np.ones((len(r), 1)); m = k.shape[1]
        A = np.vstack([np.hstack([-o, -o, -k, k]), np.hstack([-o, o, k, -k])])
        s = linprog(np.r_[1, 0, np.full(2 * m, eps)], A_ub=A, b_ub=np.r_[-f, f], bounds=[(0, None), (None, None)] + [(0, None)] * (2 * m), method="highs")
        g = s.x[2:2 + m] - s.x[2 + m:]; res = np.abs(F - s.x[1] - K @ g)
        up = 2 * (res.max() + eps * np.abs(g).sum())
        if up - 2 * s.fun < 1e-4: break
        i = np.flatnonzero((res[1:-1] >= res[:-2]) & (res[1:-1] >= res[2:])) + 1
        r = np.unique(np.r_[r, fine[i]])
    return {"T_times_wmin": T, "eps": eps, "lower": 2 * s.fun, "upper": up}

if __name__ == "__main__":
    J = [(float(T), e) for e in (3e-2, 1e-2, 1e-3, 1e-4) for T in np.geomspace(0.1, 100, 19)]
    with ProcessPoolExecutor(4) as ex: rows = list(ex.map(bracket, J))
    hor = {}
    for e in (3e-2, 1e-2, 1e-3, 1e-4):
        q = [r for r in rows if r["eps"] == e]; U = [r["upper"] for r in q]; T = np.log([r["T_times_wmin"] for r in q])
        hor[str(e)] = float(np.exp(np.interp(0.1, U, T))) if U[0] < .1 else None
        print(e, [(round(r["T_times_wmin"], 2), round(r["upper"], 3)) for r in q])
    eq = {n: (n / 2) * (2 / math.factorial(n)) ** (1 / n) for n in (2, 3, 4, 5, 6, 10, 50, 150)}
    (ROOT / "results/e7_finite_horizon.json").write_text(json.dumps({"rows": rows, "horizon_10pct": hor, "equal_gap_excess_ratio": eq}, indent=1))
    print("width", max(r["upper"] - r["lower"] for r in rows)); print("T*wmin for 10%:", hor); print("equal gaps / pattern:", eq, "limit e/2 =", math.e / 2)
