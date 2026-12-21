"""Exact rational bracket for W = {1,2} (noise-free) and W = {1,3/2} (eps = 10^-3)."""
import json, sys, pathlib
from fractions import Fraction as F
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.extremal import Extremal
from rheo_oed.certificate import two_materials, readings, certify_upper

rat = lambda x, d: F(round(x * d), d)
out = {}
a, b = F(1, 10), F(10)
e = Extremal([1, 2], "0.1", 10)
rates = [a] + [rat(float(x), 1000) for x in e.nodes[2:-1]] + [b]
A, B = two_materials([1, 2], rates)
ra, rb = readings(A, [F(1), F(2)]), readings(B, [F(1), F(2)])
assert ra == rb and sum(A.values()) == sum(B.values()) == 1
out["counterexample"] = {"W": [1, 2], "a": "1/10", "b": "10", "rates": [str(r) for r in rates],
    "solid": {str(k): str(v) for k, v in A.items()}, "liquid": {str(k): str(v) for k, v in B.items()},
    "readings_equal": True, "readings": [float(v) for v in ra], "theta_solid": float(A[F(0)]), "Delta0": float(e.delta0)}
for name, W, eps in (("noise_free", [F(1), F(2)], F(0)), ("eps_1e-3", [F(1), F(3, 2)], F(1, 1000))):
    e = Extremal([float(w) for w in W], "0.1", 10)
    c, g = rat(float(e.c), 10**9), [rat(float(v), 10**9) for v in e.g]
    t = rat(float(e.E), 10**9) + F(2, 10**8)
    up = certify_upper(W, a, b, eps, c, g, t)
    out["upper_" + name] = {"W": [str(w) for w in W], "eps": str(eps), "certified_upper": float(up), "exact_formula": float(e.delta(float(eps))), "eps_star": float(e.eps_star())}
(ROOT / "results/e1_certificates.json").write_text(json.dumps(out, indent=1))
print(json.dumps(out, indent=1))
