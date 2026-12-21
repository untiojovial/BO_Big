"""Real data: isothermal frequency sweeps of two commercial PLA grades.

Bacova, Peponaki, Vlassopoulos, Zenodo 17288444 (CC-BY 4.0). No time-temperature
superposition and no lower rate: for each temperature, the largest permanent modulus
compatible with the whole sweep and any positive spectrum.
Usage: python e8_real_pla.py <folder with the two unzipped archives>
"""
import json, re, sys, pathlib
import numpy as np
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
from e6_real_polyisoprene import interval, noise_level

def load(path):
    rows = [l.split("\t")[:3] for l in open(path, encoding="latin-1") if re.match(r"\s*\d", l)]
    d = np.array(rows, float)
    return d[np.argsort(d[:, 0])]

out = []
for path in sorted(pathlib.Path(sys.argv[1]).rglob("DFS_*")):
    if path.suffix == ".RSD02" or not path.is_file():
        continue
    d = load(path); w, sc = d[:, 0], d[:, 1].max(); y = np.r_[d[:, 1], d[:, 2]] / sc
    mag = np.tile(np.hypot(d[:, 1], d[:, 2]) / sc, 2); a = 1e-5 * w[0]
    e0 = noise_level(w, y, mag, a); eps = max(1.2 * e0, 0.01)
    lo, hi = interval(w, y, mag, a, eps)
    out.append({"grade": "recycled" if "recycled" in str(path) else "3D850", "T": int(re.search(r"_T(\d+)", path.name)[1]), "n": len(w), "w_min": w[0],
                "tan_delta": d[0, 2] / d[0, 1], "G1": d[0, 1], "misfit": e0, "eps": eps, "theta_lo": lo * sc, "theta_hi": hi * sc})
    r = out[-1]; print(r["grade"], r["T"], "C n=%d w_min=%.3g tan=%.2f G'=%.4g misfit=%.4f eps=%.4f theta in [%.3g, %.4g] hi/G'=%.2f" % (r["n"], r["w_min"], r["tan_delta"], r["G1"], e0, eps, r["theta_lo"], r["theta_hi"], hi * sc / r["G1"]))
(ROOT / "results/e8_real_pla.json").write_text(json.dumps(out, indent=1))
