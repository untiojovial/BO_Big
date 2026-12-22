import RheoOED.LimitUpper
import RheoOED.LimitLower
import RheoOED.GammaLimit
/-!
# Theorem 13: the fundamental limit
-/
open Real Finset Filter Topology
namespace RheoOED

theorem h_pos {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) : 0 < h a b w := by
  have ba : 0 < b - a := by linarith
  have hb := ha.trans hab
  have h1 : w < √(a ^ 2 + w ^ 2) := lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos ha])
  have h2 : w < √(b ^ 2 + w ^ 2) := lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hb])
  have h3 : 1 < (a * √(b ^ 2 + w ^ 2) + b * √(a ^ 2 + w ^ 2)) / ((b - a) * w) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left h1 hb, mul_lt_mul_of_pos_left h2 ha, mul_pos ha hw]
  exact log_pos (by linarith [sqrt_nonneg (((a * √(b ^ 2 + w ^ 2) + b * √(a ^ 2 + w ^ 2)) / ((b - a) * w)) ^ 2 - 1)])

/-- **Theorem 13 (i) and (ii).** Reading every frequency above `w` leaves an ambiguity of exact order
`ε^γ`, and `⌈M log (1/ε)⌉` frequencies are as good as all of them. -/
theorem fundamental_limit {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      c * ε ^ limGamma a b w ≤ Delta a b (Set.Ici w) ε ∧
      Delta a b (Set.Ici w) ε ≤ C * ε ^ limGamma a b w ∧
      ∃ ω : Fin ⌈limM a b w * log (1 / ε)⌉₊ → ℝ, (∀ j, w ≤ ω j) ∧
        Delta a b (Set.range ω) ε ≤ C * ε ^ limGamma a b w := by
  obtain ⟨c, c0, L⟩ := Delta_lower ha hab hw
  obtain ⟨C, C0, U⟩ := design_limit ha hab hw
  refine ⟨c, C, c0, C0, fun ε h0 h1 => ?_⟩
  obtain ⟨ω, w1, w2⟩ := U ε h0 h1
  have D : Delta a b (Set.range ω) ε ≤ C * ε ^ limGamma a b w :=
    Delta_le hab.le h0.le fun d hd => w2 d (by rwa [ambiguityOn_range] at hd)
  refine ⟨L ε h0 (by linarith), le_trans (Delta_mono hab.le h0.le ?_) D, ω, w1, D⟩
  rintro _ ⟨j, rfl⟩; exact w1 j

/-- **Theorem 13 (iii).** A sweep that reaches the order `ε^γ` has at least
`γ/(2h(w)) log (1/ε) - C''` frequencies. -/
theorem frequencies_needed {a b w C' : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) (hC : 0 < C') :
    ∃ C'' : ℝ, ∀ ε, 0 < ε → ∀ W : Finset ℝ, (∀ x ∈ W, w ≤ x) →
      Delta a b W ε ≤ C' * ε ^ limGamma a b w →
      limGamma a b w / (2 * h a b w) * log (1 / ε) - C'' ≤ #W := by
  have hp := h_pos ha hab hw
  refine ⟨log C' / (2 * h a b w), fun ε h0 W hW hD => ?_⟩
  have := (count_lower ha hab hw W hW h0.le).trans hD
  have := log_le_log (exp_pos _) this
  rw [log_exp, log_mul hC.ne' (rpow_pos_of_pos h0 _).ne', log_rpow h0] at this
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ (by positivity), one_div, log_inv]
  linarith

/-- **Theorem 13 (iv).** `0 < γ < 1`; `γ` decreases strictly in `b`, to
`γ_∞ = (2/π) arccos tan (½ arctan (w/a))`, and `γ_∞ ~ (2/π)√(2a/w)` as `a → 0`. -/
theorem limit_exponent {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    (0 < limGamma a b w ∧ limGamma a b w < 1) ∧
    (∀ b', b < b' → limGamma a b' w < limGamma a b w) ∧
    Tendsto (fun b => limGamma a b w) atTop (𝓝 (2 / π * arccos (tan (arctan (w / a) / 2)))) ∧
    Tendsto (fun a => 2 / π * arccos (tan (arctan (w / a) / 2)) / (2 / π * √(2 * a / w)))
      (𝓝[>] 0) (𝓝 1) :=
  ⟨limGamma_lt ha hab hw, fun _ hb => limGamma_anti ha hab hb hw, limGamma_tendsto ha hw,
    gammaInf_equiv hw⟩
end RheoOED
