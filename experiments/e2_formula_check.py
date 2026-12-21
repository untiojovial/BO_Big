"""Closed form vs independent evidence: explicit primal and dual (60 digits) and LP bounds."""
import json, sys, pathlib
import numpy as np
from mpmath import mp
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.extremal import Extremal
from rheo_oed.bounds import ambiguity
mp.dps = 60
rng = np.random.default_rng(2026)
rows = []
for t in range(200):
    a = 10 ** rng.uniform(-3, 0); b = a * 10 ** rng.uniform(0.5, 4); n = int(rng.integers(1, 7))
    W = np.sort(10 ** rng.uniform(-1.5, 1.5, n))
    if n > 1 and np.min(np.diff(np.log(W))) < 1e-3: continue
    unc = bool(t % 2); ref = float(W[-1] * 10 ** rng.uniform(0.1, 1)) if unc else None
    e = Extremal(W, a, b, ref=ref)
    row = {"a": a, "b": b, "W": W.tolist(), "ref": ref, "Delta0": float(e.delta0),
           "dual_residual": float(e.dual_residual()), "primal_gap": float(abs(e.primal_gap())), "moment_residual": float(e.moment_residual())}
    es = float(e.eps_star()); row["eps_star"] = es
    if not unc and es > 2e-4:                                # LP is reliable in double precision here
        eps = es * 0.9
        lo, up = ambiguity(W, a, b, eps, tol=1e-6)
        row["LP"] = {"eps": eps, "lower": lo, "upper": float(up), "formula": float(e.delta(eps))}
    rows.append(row)
s = {"designs": len(rows), "max_dual_residual": max(r["dual_residual"] for r in rows), "max_primal_gap": max(r["primal_gap"] for r in rows),
     "max_moment_residual": max(r["moment_residual"] for r in rows), "LP_checked": sum("LP" in r for r in rows),
     "LP_max_dev": max(max(r["LP"]["lower"] - r["LP"]["formula"], r["LP"]["formula"] - r["LP"]["upper"], 0) for r in rows if "LP" in r),
     "LP_max_width": max(r["LP"]["upper"] - r["LP"]["lower"] for r in rows if "LP" in r)}
(ROOT / "results/e2_formula_check.json").write_text(json.dumps({"summary": s, "rows": rows}, indent=1))
print(s)
