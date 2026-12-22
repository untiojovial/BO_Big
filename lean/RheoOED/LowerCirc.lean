import RheoOED.LowerPole
/-!
# Averages over the circle
-/
open Real MeasureTheory
namespace RheoOED

/-- The uniform law on the circle. -/
noncomputable def circ : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))

instance : IsProbabilityMeasure circ := ⟨by
  have p : (0 : ℝ) < 2 * π := by positivity
  rw [circ, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ p.ne', ENNReal.ofReal_one]⟩

theorem circ_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂circ = (2 * π)⁻¹ • ∫ ψ in (0 : ℝ)..2 * π, f ψ := by
  have p : (0 : ℝ) < 2 * π := by positivity
  rw [circ, integral_smul_measure, intervalIntegral.integral_of_le p.le,
    ENNReal.toReal_ofReal (by positivity)]

theorem pf_combo {c h : ℝ} (s : Finset ℕ) {p₁ p₂ p₃ p₄ : ℂ} (h1 : Continuous (pf c h s p₁))
    (h2 : Continuous (pf c h s p₂)) (h3 : Continuous (pf c h s p₃)) (h4 : Continuous (pf c h s p₄)) :
    ∫ ψ in (0 : ℝ)..2 * π, (pf c h s p₁ ψ + pf c h s p₂ ψ - pf c h s p₃ ψ - pf c h s p₄ ψ) =
      (∫ ψ in (0 : ℝ)..2 * π, pf c h s p₁ ψ) + (∫ ψ in (0 : ℝ)..2 * π, pf c h s p₂ ψ) -
      (∫ ψ in (0 : ℝ)..2 * π, pf c h s p₃ ψ) - ∫ ψ in (0 : ℝ)..2 * π, pf c h s p₄ ψ := by
  have i := fun {f : ℝ → ℂ} (hf : Continuous f) => hf.intervalIntegrable (μ := volume) 0 (2 * π)
  rw [intervalIntegral.integral_sub (i ((h1.add h2).sub h3)) (i h4),
    intervalIntegral.integral_sub (i (h1.add h2)) (i h3), intervalIntegral.integral_add (i h1) (i h2)]

/-- The bound of a transform on the circle. -/
noncomputable def eb (c h : ℝ) (s : Finset ℕ) : ℝ :=
  exp (-∑ i ∈ s, slitA (slitSeq c i) 1) / (√(1 - c ^ 2) * (1 - h))

theorem theta_bound {c h : ℝ} (c0 : 0 < c) (ch : c < h) (h1 : h < 1) (s : Finset ℕ) {α : ℝ} (α0 : 0 < α)
    {g : ℝ → ℝ} (z0 : ∀ ψ, (g ψ : ℂ) = α * (pf c h s 0 ψ - pf c h s 1 ψ - pf c h s (-1) ψ)) :
    α * (exp (-∑ i ∈ s, slitA (slitSeq c i) (posSeq c h i)) / √(h ^ 2 - c ^ 2) - 2 * eb c h s) ≤
      ∫ x, g x ∂circ := by
  have h0 := c0.trans ch
  have c1 := ch.trans h1
  have P1 := pf_circle c0 c1 h0 h1 s (p := 1) (by simp)
  have P2 := pf_circle c0 c1 h0 h1 s (p := -1) (by simp)
  have P0 := pf_zero c0 ch h1 s
  have pi2 : (0 : ℝ) < 2 * π := by positivity
  have i := fun {f : ℝ → ℂ} (hf : Continuous f) => hf.intervalIntegrable (μ := volume) 0 (2 * π)
  have k1 : ((∫ x, g x ∂circ : ℝ) : ℂ) = (2 * π)⁻¹ * (α * ((∫ ψ in (0 : ℝ)..2 * π, pf c h s 0 ψ) -
      (∫ ψ in (0 : ℝ)..2 * π, pf c h s 1 ψ) - ∫ ψ in (0 : ℝ)..2 * π, pf c h s (-1) ψ)) := by
    rw [← integral_complex_ofReal, circ_integral]
    simp only [z0]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (i (P0.1.sub P1.1)) (i P2.1),
      intervalIntegral.integral_sub (i P0.1) (i P1.1), Complex.real_smul]
  rw [P0.2] at k1
  have b1 := P1.2
  have b2 := P2.2
  change _ ≤ 2 * π * eb c h s at b1
  change _ ≤ 2 * π * eb c h s at b2
  generalize exp (-∑ i ∈ s, slitA (slitSeq c i) (posSeq c h i)) / √(h ^ 2 - c ^ 2) = A at *
  generalize eb c h s = e at *
  generalize (∫ ψ in (0 : ℝ)..2 * π, pf c h s 1 ψ) = X at *
  generalize (∫ ψ in (0 : ℝ)..2 * π, pf c h s (-1) ψ) = Y at *
  generalize (∫ x, g x ∂circ) = θ at *
  have pn : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have k2 : ((θ - α * A : ℝ) : ℂ) = -(α * (2 * π)⁻¹ : ℝ) * (X + Y) := by
    push_cast; rw [k1]; push_cast; field_simp; ring
  have k3 := congrArg norm k2
  rw [Complex.norm_real, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ α * (2 * π)⁻¹)] at k3
  have k4 : |θ - α * A| ≤ α * (2 * π)⁻¹ * (2 * π * e + 2 * π * e) := by
    rw [← Real.norm_eq_abs, k3]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2)) (by positivity)
  have k5 : α * (2 * π)⁻¹ * (2 * π * e + 2 * π * e) = α * (2 * e) := by field_simp; ring
  rw [k5] at k4
  have := (abs_le.1 k4).1
  linarith

theorem reading_bound {c h : ℝ} (c0 : 0 < c) (ch : c < h) (h1 : h < 1) (s : Finset ℕ) {α : ℝ} (α0 : 0 < α)
    {f₁ f₂ : ℝ → ℝ} (i1 : Integrable f₁ circ) (i2 : Integrable f₂ circ) {p : ℂ} (hp : ‖p‖ = 1)
    (hf : ∀ ψ, (f₁ ψ : ℂ) - (f₂ ψ : ℂ) * Complex.I =
      α * (pf c h s p ψ + pf c h s (-p⁻¹) ψ - pf c h s 1 ψ - pf c h s (-1) ψ)) :
    |∫ x, f₁ x ∂circ| ≤ α * (4 * eb c h s) ∧ |∫ x, f₂ x ∂circ| ≤ α * (4 * eb c h s) := by
  have h0 := c0.trans ch
  have c1 := ch.trans h1
  have pn' : ‖-p⁻¹‖ = 1 := by rw [norm_neg, norm_inv, hp, inv_one]
  have P1 := pf_circle c0 c1 h0 h1 s (p := 1) (by simp)
  have P2 := pf_circle c0 c1 h0 h1 s (p := -1) (by simp)
  have Q1 := pf_circle c0 c1 h0 h1 s hp
  have Q2 := pf_circle c0 c1 h0 h1 s pn'
  have pi2 : (0 : ℝ) < 2 * π := by positivity
  have Z : ((∫ x, f₁ x ∂circ : ℝ) : ℂ) + ((-∫ x, f₂ x ∂circ : ℝ) : ℂ) * Complex.I =
      ((2 * π)⁻¹ * α : ℝ) * ((∫ ψ in (0 : ℝ)..2 * π, pf c h s p ψ) +
        (∫ ψ in (0 : ℝ)..2 * π, pf c h s (-p⁻¹) ψ) -
        (∫ ψ in (0 : ℝ)..2 * π, pf c h s 1 ψ) - ∫ ψ in (0 : ℝ)..2 * π, pf c h s (-1) ψ) := by
    have : ((-∫ x, f₂ x ∂circ : ℝ) : ℂ) * Complex.I = -∫ x, (f₂ x : ℂ) * Complex.I ∂circ := by
      rw [integral_mul_const, integral_complex_ofReal]; push_cast; ring
    rw [this, ← integral_complex_ofReal, ← sub_eq_add_neg, ← integral_sub i1.ofReal (i2.ofReal.mul_const _)]
    simp only [hf]
    rw [circ_integral, intervalIntegral.integral_const_mul, pf_combo s Q1.1 Q2.1 P1.1 P2.1,
      Complex.real_smul]
    push_cast; ring
  have b1 := P1.2; have b2 := P2.2; have b3 := Q1.2; have b4 := Q2.2
  change _ ≤ 2 * π * eb c h s at b1
  change _ ≤ 2 * π * eb c h s at b2
  change _ ≤ 2 * π * eb c h s at b3
  change _ ≤ 2 * π * eb c h s at b4
  generalize (∫ ψ in (0 : ℝ)..2 * π, pf c h s 1 ψ) = X at *
  generalize (∫ ψ in (0 : ℝ)..2 * π, pf c h s (-1) ψ) = Y at *
  generalize (∫ ψ in (0 : ℝ)..2 * π, pf c h s p ψ) = X' at *
  generalize (∫ ψ in (0 : ℝ)..2 * π, pf c h s (-p⁻¹) ψ) = Y' at *
  generalize (∫ x, f₁ x ∂circ) = I₁ at *
  generalize (∫ x, f₂ x ∂circ) = I₂ at *
  generalize eb c h s = e at *
  have ZB : ‖(I₁ : ℂ) + ((-I₂ : ℝ) : ℂ) * Complex.I‖ ≤ α * (4 * e) := by
    rw [Z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have n0 := norm_sub_le (X' + Y' - X) Y
    have n1 := norm_sub_le (X' + Y') X
    have n2 := norm_add_le X' Y'
    calc _ ≤ (2 * π)⁻¹ * α * (2 * π * (4 * e)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp; ring
  constructor
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans ZB); simp
  · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans ZB); simp
end RheoOED
