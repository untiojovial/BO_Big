"""Figures of the paper from results/*.json."""
import json, sys, pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rheo_oed.law import spacing
R = lambda n: json.loads((ROOT / "results" / n).read_text())
C = ["#257de0", "#f47230", "#00b894"]; INK, SEC = "#191919", "#666666"
SEQ = ["#9cc4f2", "#5a9fe8", "#257de0", "#134a8a"]
plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans", "axes.spines.top": False, "axes.spines.right": False, "axes.edgecolor": "#b5b5b5", "text.color": INK,
    "axes.labelcolor": SEC, "xtick.color": SEC, "ytick.color": SEC, "axes.grid": True, "grid.color": "#ececec", "grid.linewidth": .8, "axes.axisbelow": True,
    "lines.linewidth": 2, "legend.frameon": False, "pdf.fonttype": 42, "axes.titlesize": 9.5, "axes.titlelocation": "left"})
def save(f, n):
    f.savefig(ROOT / "paper" / f"{n}.pdf", bbox_inches="tight"); f.savefig(ROOT / "results" / f"{n}.png", dpi=200, bbox_inches="tight"); plt.close(f)

# 1. pattern and convergence
f, (x, y) = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={"wspace": .3})
for n in range(2, 8):
    t = [float(v) / 2 for v in spacing(n)]
    x.plot([0, 1], [n, n], color="#dcdcdc", lw=1, zorder=1); x.scatter(t, [n] * n, s=42, color=C[0], zorder=3, edgecolor="white", linewidth=1)
    x.scatter([1], [n], s=30, facecolor="white", edgecolor="#b5b5b5", zorder=2)
x.set(xlabel=r"$(\omega_j-\omega_{\min})/2s$", ylabel="number of frequencies n", yticks=range(2, 8), title="(a) Optimal pattern"); x.grid(False)
law = [r for r in R("e3_law.json") if r["ref"] is None]
for n, c in zip((3, 4, 5), C):
    q = [r for r in law if r["n"] == n]
    y.loglog([10.0 ** -r["k"] for r in q], [max(abs(u / v - 1) for u, v in zip(r["gap_ratios"][1:], r["law_ratios"][1:])) for r in q], "-o", color=c, ms=5, label=f"n = {n}")
y.axvspan(1e-3, 3e-2, color="#f1f1f1", zorder=0); y.text(5.5e-3, 2e-5, "typical\nrheometer", ha="center", fontsize=7.5, color=SEC)
y.set(xlabel=r"reading error $\varepsilon$", ylabel="largest relative deviation of gap ratios", title="(b) True optimum approaches the law", xlim=(1e-21, 5e-2)); y.legend()
save(f, "fig1_law")

# 2. what any sweep can certify
f, x = plt.subplots(figsize=(4.9, 3.1)); d = R("e5_limits.json")["dense"]
for e, c, lab, h in zip((1e-4, 1e-3, 1e-2, 3e-2), SEQ, ("0.01%", "0.1%", "1%", "3%"), (35, 50, 65, 80)):
    q = [r for r in d if r["eps"] == e]; X = [r["wmin_over_a"] for r in q]; Y = [100 * r["upper"] for r in q]
    x.semilogx(X, Y, color=c)
    x.text(np.interp(h, Y, X), h, lab, fontsize=8, ha="center", va="center", bbox={"fc": "white", "ec": "none", "pad": 1})
x.axhline(10, color="#b5b5b5", lw=1, ls="--"); x.text(.1, 12, "10% ambiguity", fontsize=7.5, color=SEC)
x.set(xlabel=r"lowest frequency / slowest admissible rate, $\omega_{\min}/a$", ylabel="worst-case ambiguity of permanent stiffness (%)", ylim=(0, 102), title="Dense sweep above $\\omega_{\\min}$; label = reading error")
save(f, "fig2_limits")

# 3. designs
E4 = R("e4_finite_noise.json"); f, ax = plt.subplots(1, 3, figsize=(7.2, 2.7), sharey=True, gridspec_kw={"wspace": .08})
for x, e, t in zip(ax, (1e-2, 1e-3, 1e-4), ("1%", "0.1%", "0.01%")):
    q = [r for r in E4["rows"] if r["a"] == .1 and r["eps"] == e]
    for k, c, m, lab in (("log_sweep_2dec", C[1], "s", "log sweep, 2 decades"), ("law_asymptotic", C[2], "^", "closed-form law"), ("numerical_optimum", C[0], "o", "numerical optimum")):
        p = [(r["n"], 100 * r[k]["upper"]) for r in q if k in r]
        if k == "numerical_optimum": p = [(1, 100 * q[0]["law_asymptotic"]["upper"])] + p
        x.plot(*zip(*p), "-" + m, color=c, ms=5.5, label=lab, markeredgecolor="white", markeredgewidth=.8)
    L = 100 * next(l["upper"] for l in E4["dense_limit"] if l["a"] == .1 and l["eps"] == e)
    x.axhline(L, color="#8a8a8a", lw=1, ls="--"); x.text(1, L - 5.5, "dense sweep", fontsize=7.5, color=SEC)
    x.set(title=f"reading error {t}", xticks=(1, 2, 3, 4), xlabel="frequencies n", ylim=(25, 90))
ax[0].set_ylabel("ambiguity (%)"); f.legend(*ax[0].get_legend_handles_labels(), loc="upper center", ncol=3, bbox_to_anchor=(.5, 1.1))
save(f, "fig3_designs")

# 4. real data
P = R("e6_real_polyisoprene.json"); f, (x, y) = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={"wspace": .3})
r = next(p for p in P if "483" in p["file"]); q = r["cuts"]; T = [c["w_min"] * r["tau_terminal"] for c in q]
x.loglog(T, [c["G1_at_wmin"] for c in q], "-s", color=C[1], ms=4.5, label=r"$G'$ at lowest frequency kept"); x.loglog(T, [c["theta_hi"] for c in q], "-o", color=C[0], ms=4.5, label=r"largest compatible $\theta$")
x.set(xlabel=r"lowest frequency kept $\times$ terminal time", ylabel="Pa", title="(a) PI 483k (true value: 0)"); x.legend(fontsize=7.5)
for p, c, m in zip([p for p in P if "23.4" not in p["file"]], C, "osD"):
    y.semilogx([c_["w_min"] * p["tau_terminal"] for c_ in p["cuts"] if c_["w_min"] * p["tau_terminal"] > .15], [100 * c_["theta_hi"] / c_["G1_at_wmin"] for c_ in p["cuts"] if c_["w_min"] * p["tau_terminal"] > .15], "-" + m, color=c, ms=4.5, label=p["file"].split("_")[1])
y.set(xlabel=r"lowest frequency kept $\times$ terminal time", ylabel=r"largest $\theta$ / $G'$ (%)", ylim=(0, 110), title="(b) Share of $G'$ that could be permanent"); y.legend(title="PI melt", fontsize=7.5, title_fontsize=7.5)
save(f, "fig4_real")

# 5. fundamental limit and least favourable difference curve
E9 = R("e9_limit_and_universality.json"); f, (x, y) = plt.subplots(1, 2, figsize=(7.2, 3.0), gridspec_kw={"wspace": .3})
for a, c, m in zip((1.0, .2, .05), C, "osD"):
    q = [r for r in E9["limit"] if r["a"] == a]; e = [r["eps"] for r in q]
    x.fill_between(e, [r["lower"] for r in q], [min(1, r["upper"]) for r in q], color=c, alpha=.25, lw=0)
    x.loglog(e, [r["lower"] for r in q], "-" + m, color=c, ms=4, label=rf"$\omega_{{\min}}/a={1/a:.0f}$, $\gamma={q[0]['gamma']:.3f}$")
x.set(xlabel=r"reading error $\varepsilon$, all frequencies above $\omega_{\min}$", ylabel="worst-case ambiguity", title=r"(a) No sweep beats $\varepsilon^{\gamma}$", xlim=(1e-20, 1), ylim=(1e-15, 2)); x.legend(fontsize=7.5, loc="lower right")
X = np.linspace(-1, 1, 121)
for n, k, c in ((2, 12, C[0]), (3, 15, C[1]), (4, 24, C[2])):
    r = next(r for r in E9["relaxation"] if r["n"] == n and r["k"] == k and r["T"] == 2)
    y.plot((X + 1) / 2, r["curve"], color=c, label=f"n = {n}"); p = [(1 - np.cos(j * np.pi / n)) / 2 for j in range(n)]
    y.plot(p, np.interp(p, (X + 1) / 2, r["curve"]), "o", color=c, ms=6, markeredgecolor="white")
y.set(xlabel=r"$(t_{\max}-t)/2s$", ylabel=r"difference of the two $G(t)$ / $2\varepsilon$", title="(b) Least favourable pair: a Chebyshev polynomial", ylim=(-1.15, 1.65)); y.legend(ncol=3, fontsize=7.5, loc="upper center")
save(f, "fig5_limit")
