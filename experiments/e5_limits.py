"""(i) Dense-sweep limit against w_min/a and noise; (ii) saturation of log sweeps; (iii) pasted table."""
import json, sys, pathlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.bounds import ambiguity

DENSE = np.unique(np.r_[np.geomspace(1, 1000, 45), np.linspace(1, 6, 15)])
def dense(args):
    x, eps = args
    lo, up = ambiguity(DENSE, 1 / x, max(100.0, 30 / x), eps, tol=2e-4, rounds=4)
    return {"wmin_over_a": x, "eps": eps, "lower": lo, "upper": float(up)}

def h_inf(alpha):                                   # b = infinity, alpha = a/w
    return np.arccosh(alpha + np.sqrt(1 + alpha**2))

if __name__ == "__main__":
    J = [(float(x), e) for e in (3e-2, 1e-2, 1e-3, 1e-4) for x in np.geomspace(0.1, 100, 19)]
    with ProcessPoolExecutor(4) as ex: rows = list(ex.map(dense, J))
    sweep = []
    for ppd in (5, 10):
        rho = 10 ** (1 / ppd)
        for x in (1, 3, 10, 30, 100, 300, 1000):
            al = 1 / x
            total = h_inf(al * rho ** -np.arange(0, 4000 / ppd * ppd)).sum()
            sweep.append({"points_per_decade": ppd, "wmin_over_a": x, "Delta0_infinite_sweep": float(np.cosh(total) ** -2.0),
                          "bound": float(np.cosh(np.sqrt(2 * al + al**2) / (1 - rho ** -0.5)) ** -2.0),
                          "equivalent_points_at_wmin": float(total / h_inf(al))})
    table = [{"w2": w, "Delta": ambiguity([1, w], 0.1, 10, 1e-3)[0]} for w in (1.001, 1.01, 1.05, 1.1, 1.2, 1.5, 2, 10)]
    (ROOT / "results/e5_limits.json").write_text(json.dumps({"dense": rows, "log_sweep": sweep, "second_frequency": table}, indent=1))
    print("max width", max(r["upper"] - r["lower"] for r in rows))
    for e in (3e-2, 1e-2, 1e-3, 1e-4): print(e, [(round(r["wmin_over_a"], 2), round(r["upper"], 3)) for r in rows if r["eps"] == e])
    for s in sweep: print(s)
    print([(t["w2"], round(100 * t["Delta"], 2)) for t in table])
