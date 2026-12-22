import Mathlib
/-!
# Cauchy's formula on a slit

For `G` analytic in the unit disc, with real coefficients, and `t = c (ζ+1/ζ)/2` with `|ζ| < 1`,
the average of `Re G(e^{iψ})/(t - c cos ψ)` is `(2/c) ζ G(ζ)/(1-ζ²)`.
-/
open Real MeasureTheory
namespace RheoOED

/-- The point of the circle. -/
noncomputable def ec (ψ : ℝ) : ℂ := circleMap 0 1 ψ

theorem ec_norm (ψ : ℝ) : ‖ec ψ‖ = 1 := by simp [ec, circleMap]
theorem ec_ne (ψ : ℝ) : ec ψ ≠ 0 := by intro h; have := ec_norm ψ; rw [h] at this; simp at this
theorem ec_cont : Continuous ec := continuous_circleMap 0 1
theorem ec_cos (ψ : ℝ) : ec ψ + (ec ψ)⁻¹ = 2 * (cos ψ : ℝ) := by
  simp only [ec, circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]; ring_nf
theorem ec_refl (ψ : ℝ) : ec (2 * π - ψ) = (starRingEnd ℂ) (ec ψ) := by
  simp only [ec, circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show ((2 * π - ψ : ℝ) : ℂ) * Complex.I = ψ * -Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem cauchy_slit {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (Metric.ball 0 1)) {c : ℝ} (h0 : 0 < c)
    {ζ t : ℂ} (hz : ζ ≠ 0) (hz1 : ‖ζ‖ < 1) (ht : t = c * (ζ + ζ⁻¹) / 2) :
    (∫ ψ in (0 : ℝ)..2 * π, G (ec ψ) / (t - c * (cos ψ : ℝ))) = 2 * π * (2 / c * ζ * G ζ / (1 - ζ ^ 2)) := by
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have d0 : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ζ * z ≠ 0 := fun z hz' h => by
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul] at this
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have cl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have hF : DiffContOnCl ℂ (fun z => (1 - ζ * z)⁻¹ • G z) (Metric.ball 0 1) := by
    refine DiffContOnCl.smul ?_ hG
    refine DifferentiableOn.diffContOnCl fun z hz' => ?_
    rw [cl] at hz'
    have := d0 z (by simpa using hz')
    have hd : DifferentiableAt ℂ (fun z : ℂ => 1 - ζ * z) z := by fun_prop
    exact (hd.inv this).differentiableWithinAt
  have key := hF.circleIntegral_sub_inv_smul (w := ζ) (by simpa using hz1)
  rw [circleIntegral] at key
  have int : ∀ ψ : ℝ, deriv (circleMap 0 1) ψ • ((circleMap 0 1 ψ - ζ)⁻¹ •
      (1 - ζ * circleMap 0 1 ψ)⁻¹ • G (circleMap 0 1 ψ)) =
      (c * Complex.I / (2 * ζ)) * (G (ec ψ) / (t - c * (cos ψ : ℝ))) := fun ψ => by
    have e := ec_cos ψ
    have n := ec_norm ψ
    have z0 := ec_ne ψ
    rw [deriv_circleMap]
    change (ec ψ * Complex.I) • ((ec ψ - ζ)⁻¹ • (1 - ζ * ec ψ)⁻¹ • G (ec ψ)) = _
    have a1 := d0 (ec ψ) n.le
    have a2 : ec ψ - ζ ≠ 0 := by
      intro h; rw [sub_eq_zero.1 h] at n; linarith
    have a3 : t - c * (cos ψ : ℝ) = -(c / 2) * ((ec ψ - ζ) * (1 - ζ * ec ψ) / (ec ψ * ζ)) * -1 * 1 := by
      have : ((cos ψ : ℝ) : ℂ) = (ec ψ + (ec ψ)⁻¹) / 2 := by rw [e]; ring
      rw [this, ht]; field_simp; ring
    rw [a3]
    simp only [smul_eq_mul]
    field_simp; ring
  simp only [int] at key
  rw [intervalIntegral.integral_const_mul] at key
  have I0 := Complex.I_ne_zero
  have e2 := d0 ζ hz1.le
  rw [← sq] at e2 key
  simp only [smul_eq_mul] at key
  rw [← mul_right_inj' (show (c * Complex.I / (2 * ζ)) ≠ 0 from
    div_ne_zero (mul_ne_zero cn I0) (mul_ne_zero two_ne_zero hz)), key]
  field_simp; ring

/-- The imaginary part does not contribute. -/
theorem re_part {G M : ℝ → ℂ} (hG : Continuous G) (hM : Continuous M)
    (h1 : ∀ ψ, G (2 * π - ψ) = (starRingEnd ℂ) (G ψ)) (h2 : ∀ ψ, M (2 * π - ψ) = M ψ) :
    ∫ ψ in (0 : ℝ)..2 * π, ((G ψ).re : ℂ) * M ψ = ∫ ψ in (0 : ℝ)..2 * π, G ψ * M ψ := by
  have e : ∫ ψ in (0 : ℝ)..2 * π, (starRingEnd ℂ) (G ψ) * M ψ = ∫ ψ in (0 : ℝ)..2 * π, G ψ * M ψ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun ψ => G ψ * M ψ) (2 * π)
    simp only [h1, h2, sub_self, sub_zero] at this
    exact this
  have c1 : Continuous fun ψ => (starRingEnd ℂ) (G ψ) * M ψ := (Complex.continuous_conj.comp hG).mul hM
  have s := intervalIntegral.integral_add ((hG.mul hM).intervalIntegrable (0 : ℝ) (2 * π) (μ := volume))
    (c1.intervalIntegrable 0 (2 * π))
  have r : ∀ ψ, G ψ * M ψ + (starRingEnd ℂ) (G ψ) * M ψ = 2 * (((G ψ).re : ℂ) * M ψ) := fun ψ => by
    rw [← add_mul, Complex.add_conj]; push_cast; ring
  simp only [r, e] at s
  rw [intervalIntegral.integral_const_mul] at s
  linear_combination s / 2

/-- The transform of `Re G` on the slit, at a point off the slit. -/
theorem slit_integral {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (Metric.ball 0 1))
    (hc : ∀ z, G ((starRingEnd ℂ) z) = (starRingEnd ℂ) (G z)) {c : ℝ} (h0 : 0 < c) {t σ : ℂ}
    (hσ : σ ^ 2 = t ^ 2 - c ^ 2) (hz : ‖(t - σ) / c‖ < 1)
    (hoff : ∀ x : ℝ, |x| ≤ c → t - x ≠ 0) :
    ∫ ψ in (0 : ℝ)..2 * π, ((G (ec ψ)).re : ℂ) * (1 / (t - c * (cos ψ : ℝ))) =
      2 * π * (G ((t - σ) / c) / σ) := by
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have pr : (t - σ) * (t + σ) = c ^ 2 := by linear_combination -hσ
  have n1 : t - σ ≠ 0 := by intro h; rw [h, zero_mul] at pr; exact pow_ne_zero 2 cn pr.symm
  have n2 : t + σ ≠ 0 := by intro h; rw [h, mul_zero] at pr; exact pow_ne_zero 2 cn pr.symm
  have s0 : σ ≠ 0 := by
    rintro rfl
    have e : (t / c) ^ 2 = 1 := by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 cn)]; linear_combination -hσ
    have := congrArg norm e
    rw [norm_pow, norm_one] at this
    rw [sub_zero] at hz
    have := pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    linarith
  have cl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have cG : Continuous fun ψ => G (ec ψ) := by
    have := hG.continuousOn; rw [cl] at this
    exact this.comp_continuous ec_cont fun ψ => by simp [ec_norm]
  have off : ∀ ψ : ℝ, t - c * (cos ψ : ℝ) ≠ 0 := fun ψ => by
    have := hoff (c * cos ψ) (by rw [abs_mul, abs_of_pos h0]; exact mul_le_of_le_one_right h0.le (abs_cos_le_one ψ))
    push_cast at this ⊢; exact this
  have cM : Continuous fun ψ : ℝ => 1 / (t - c * (cos ψ : ℝ)) :=
    Continuous.div (by fun_prop) (by fun_prop) off
  rw [re_part cG cM (fun ψ => by rw [ec_refl, hc]) (fun ψ => by rw [cos_two_pi_sub])]
  have := cauchy_slit hG h0 (ζ := (t - σ) / c) (t := t) (div_ne_zero n1 cn) hz (by
    rw [inv_div]
    have : (c : ℂ) / (t - σ) = (t + σ) / c := by rw [div_eq_div_iff n1 cn]; linear_combination -pr
    rw [this]; field_simp)
  simp only [mul_one_div]
  rw [this]
  congr 1
  have e : 1 - ((t - σ) / c) ^ 2 = 2 * σ * (t - σ) / c ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 cn), sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 cn)]
    linear_combination -pr
  rw [e]; field_simp; ring
end RheoOED
