"""Real data: linear polyisoprene melts (RepTate data files, T_ref = -35 C).

The full master curves reach the terminal regime, so the truth is known: theta = 0.
We hide every frequency below w_c and ask what the remaining data can certify about
the equilibrium modulus, for all positive relaxation spectra. The largest compatible
theta does not need a lower rate a: slow modes are allowed down to 1e-3 of the terminal
rate, and lowering that limit further changes nothing (checked with "a_check").
Usage: python e6_real_polyisoprene.py <folder PI_LINEAR of the RepTate wheel>
"""
import json, sys, pathlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import linprog
ROOT = pathlib.Path(__file__).resolve().parents[1]

def load(path):
    d = np.array([[float(x) for x in l.split()[:3]] for l in open(path) if len(l.split()) >= 3 and l.split()[0][0].isdigit()])
    d = d[(d[:, 0] > 0) & (d[:, 1] > 0) & (d[:, 2] > 0)]
    return d[np.argsort(d[:, 0])]

def design(w, a, per_dec=20):
    top = 1e3 * w.max()
    r = np.r_[0.0, np.geomspace(a, top, int(per_dec * np.log10(top / a)) + 1)]
    D = r[None, :] ** 2 + w[:, None] ** 2
    K = np.vstack([w[:, None] ** 2 / D, w[:, None] * r / D])
    return r, np.hstack([K, np.r_[0 * w, w / w.max()][:, None]])   # last column: Newtonian term

def noise_level(w, y, mag, a):
    _, K = design(w, a)
    Ks, ys = K / mag[:, None], y / mag
    o = np.ones((len(ys), 1)); m = K.shape[1]
    s = linprog(np.r_[np.zeros(m), 1], A_ub=np.vstack([np.hstack([Ks, -o]), np.hstack([-Ks, -o])]), b_ub=np.r_[ys, -ys], method="highs")
    return s.x[-1]

def interval(w, y, mag, a, eps):
    _, K = design(w, a)
    Ks, ys = K / mag[:, None], y / mag
    A, b = np.vstack([Ks, -Ks]), np.r_[ys + eps, eps - ys]
    c = np.zeros(K.shape[1]); c[0] = 1
    lo, hi = linprog(c, A_ub=A, b_ub=b, method="highs"), linprog(-c, A_ub=A, b_ub=b, method="highs")
    return (lo.fun, -hi.fun) if lo.status == 0 and hi.status == 0 else (None, None)

def job(path):
    d = load(path); scale = d[:, 1].max()
    w, y = d[:, 0], np.r_[d[:, 1], d[:, 2]] / scale
    n = len(w); mag = np.tile(np.hypot(y[:n], y[n:]), 2)
    tau = (y[0] / (w[0] * y[n]))                 # terminal time estimate G'/(w G'') at the lowest w
    a = 1e-3 / tau                               # numerical floor for slow modes, not an assumption
    e0 = noise_level(w, y, mag, a); eps = 1.2 * e0
    out = {"file": pathlib.Path(path).name, "n": n, "w": [w[0], w[-1]], "tau_terminal": tau, "a": a, "consistency_error": e0, "eps": eps, "scale_Pa": scale, "cuts": []}
    for lw in np.arange(np.log10(w[0]), min(np.log10(w[-1]) - 1, np.log10(w[0]) + 8), 0.5):
        k = np.flatnonzero(w >= 10 ** lw * .999); idx = np.r_[k, n + k]
        lo, hi = interval(w[k], y[idx], mag[idx], a, eps)
        hi2 = interval(w[k], y[idx], mag[idx], a / 100, eps)[1] if len(out["cuts"]) % 4 == 0 else None
        out["cuts"].append({"w_min": w[k[0]], "points": len(k), "G1_at_wmin": y[k[0]] * scale, "theta_lo": None if lo is None else lo * scale, "theta_hi": None if hi is None else hi * scale, "a_check": None if not (hi and hi2) else hi2 / hi})
    return out

if __name__ == "__main__":
    base = pathlib.Path(sys.argv[1])
    files = [base / f"PI_{m}_T-35.tts" for m in ("23.4k", "94.9k", "225.9k", "483.1k")]
    with ProcessPoolExecutor(4) as ex:
        res = list(ex.map(job, map(str, files)))
    (ROOT / "results/e6_real_polyisoprene.json").write_text(json.dumps(res, indent=1))
    print("a_check range", *(f([c["a_check"] for r in res for c in r["cuts"] if c["a_check"]]) for f in (min, max)))
    for r in res:
        print(r["file"], "tau", f"{r['tau_terminal']:.3g}", "a", f"{r['a']:.3g}", "consistency", round(r["consistency_error"], 4), "eps", round(r["eps"], 4))
        for c in r["cuts"]:
            print("   w_min*tau=%.3g n=%d G'(w_min)=%.4g theta in [%s, %s] hi/G'=%s" % (c["w_min"] * r["tau_terminal"], c["points"], c["G1_at_wmin"], *(("%.4g" % c[k]) if c[k] is not None else None for k in ("theta_lo", "theta_hi")), None if c["theta_hi"] is None else round(c["theta_hi"] / c["G1_at_wmin"], 3)))
