import RheoOED.LowerCauchy
import RheoOED.LowerValues
import RheoOED.LowerKernel
/-!
# The transforms of the poles
-/
open Real
namespace RheoOED

/-- The integrand attached to a pole. -/
noncomputable def pf (c h : ℝ) (s : Finset ℕ) (p : ℂ) (ψ : ℝ) : ℂ :=
  ((Gs c s (ec ψ)).re : ℂ) * pole h p (c * cos ψ)

theorem Gs_ec_cont {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (s : Finset ℕ) :
    Continuous fun ψ => Gs c s (ec ψ) := by
  have := (Gs_diff h0 h1 s).continuousOn
  rw [closure_ball _ one_ne_zero] at this
  exact this.comp_continuous ec_cont fun ψ => by simp [ec_norm]

theorem pf_cont {c h : ℝ} (h0 : 0 < c) (h1 : c < 1) (s : Finset ℕ) {p : ℂ} (hp : 1 - h * p ≠ 0)
    (off : ∀ x : ℝ, |x| ≤ c → (h - p) / (1 - h * p) - x ≠ 0) : Continuous (pf c h s p) := by
  refine (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (Gs_ec_cont h0 h1 s))).mul ?_
  unfold pole
  refine Continuous.div (by fun_prop) (by fun_prop) fun ψ => mul_ne_zero hp (off _ ?_)
  rw [abs_mul, abs_of_pos h0]; exact mul_le_of_le_one_right h0.le (abs_cos_le_one ψ)

theorem mobius_circle {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {p : ℂ} (hp : ‖p‖ = 1) :
    1 - h ≤ ‖1 - h * p‖ ∧ 1 - h * p ≠ 0 ∧ ‖(h - p) / (1 - h * p)‖ = 1 := by
  have a : 1 - h ≤ ‖1 - h * p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (h * p)
    rw [norm_one, norm_mul, hp, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_one] at this
    exact this
  have pos : 0 < ‖1 - h * p‖ := by linarith
  refine ⟨a, norm_pos_iff.1 pos, ?_⟩
  rw [norm_div, div_eq_one_iff_eq pos.ne']
  have key : ‖1 - h * p‖ ^ 2 - ‖h - p‖ ^ 2 = (1 - h ^ 2) * (1 - ‖p‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hp] at key
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)).symm

theorem pf_value {c h : ℝ} (h0 : 0 < c) (h1 : c < 1) (s : Finset ℕ) {p σ : ℂ}
    (hσ : σ ^ 2 = ((h - p) / (1 - h * p)) ^ 2 - c ^ 2) (hz : ‖((h - p) / (1 - h * p) - σ) / c‖ < 1)
    (off : ∀ x : ℝ, |x| ≤ c → (h - p) / (1 - h * p) - x ≠ 0) :
    ∫ ψ in (0 : ℝ)..2 * π, pf c h s p ψ =
      2 * π * (1 / (1 - h * p) * (Gs c s (((h - p) / (1 - h * p) - σ) / c) / σ)) := by
  have e : ∀ ψ, pf c h s p ψ = 1 / (1 - h * p) *
      (((Gs c s (ec ψ)).re : ℂ) * (1 / ((h - p) / (1 - h * p) - c * (cos ψ : ℝ)))) := fun ψ => by
    rw [pf, pole, ← one_div_mul_one_div]; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, slit_integral (Gs_diff h0 h1 s) (Gs_conj s) h0 hσ hz off]
  ring

theorem pf_circle {c h : ℝ} (h0 : 0 < c) (h1 : c < 1) (hh : 0 < h) (hh1 : h < 1) (s : Finset ℕ) {p : ℂ}
    (hp : ‖p‖ = 1) : Continuous (pf c h s p) ∧ ‖∫ ψ in (0 : ℝ)..2 * π, pf c h s p ψ‖ ≤
      2 * π * (rexp (-∑ i ∈ s, slitA (slitSeq c i) 1) / (√(1 - c ^ 2) * (1 - h))) := by
  obtain ⟨a, b, d⟩ := mobius_circle hh hh1 hp
  obtain ⟨σ, hσ, hz, off, bd⟩ := Gs_circle h0 h1 d s
  refine ⟨pf_cont h0 h1 s b off, ?_⟩
  rw [pf_value h0 h1 s hσ hz off, norm_mul, norm_mul, norm_mul, norm_div, norm_one]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [n2, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have q : 0 < 1 - h := by linarith
  calc _ ≤ 1 / (1 - h) * (rexp (-∑ i ∈ s, slitA (slitSeq c i) 1) / √(1 - c ^ 2)) :=
        mul_le_mul (one_div_le_one_div_of_le q a) bd (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_mul_div_comm, one_mul, mul_comm (1 - h)]

theorem pf_zero {c h : ℝ} (h0 : 0 < c) (hh : c < h) (hh1 : h < 1) (s : Finset ℕ) :
    Continuous (pf c h s 0) ∧ ∫ ψ in (0 : ℝ)..2 * π, pf c h s 0 ψ =
      ((2 * π * (rexp (-∑ i ∈ s, slitA (slitSeq c i) (posSeq c h i)) / √(h ^ 2 - c ^ 2)) : ℝ) : ℂ) := by
  have h1 := hh.trans hh1
  obtain ⟨hσ, hz, off, v⟩ := Gs_point h0 h1 hh hh1 s
  have e : ((h : ℂ) - 0) / (1 - h * 0) = h := by simp
  rw [← e] at hσ hz off
  have b : (1 : ℂ) - h * 0 ≠ 0 := by simp
  refine ⟨pf_cont h0 h1 s b off, ?_⟩
  rw [pf_value h0 h1 s hσ hz off, e, v]
  push_cast; simp

/-- The point of the circle of the frequency `x ≥ w`. -/
noncomputable def pc (w x : ℝ) : ℂ := (√(1 - (w / x) ^ 2) : ℝ) - (w / x : ℝ) * Complex.I

theorem pc_spec {w x : ℝ} (hw : 0 < w) (hx : w ≤ x) :
    ‖pc w x‖ = 1 ∧ pc w x ^ 2 = 1 - 2 * (w / x : ℝ) * Complex.I * pc w x := by
  have x0 := hw.trans_le hx
  have y1 : w / x ≤ 1 := by rw [div_le_one x0]; exact hx
  have y0 : 0 < w / x := div_pos hw x0
  have q : 0 ≤ 1 - (w / x) ^ 2 := by nlinarith
  have s := sq_sqrt q
  constructor
  · have : pc w x = (√(1 - (w / x) ^ 2) : ℝ) + (-(w / x) : ℝ) * Complex.I := by
      rw [pc]; push_cast; ring
    rw [this, Complex.norm_add_mul_I, s, neg_sq, sub_add_cancel, sqrt_one]
  · have s' : ((√(1 - (w / x) ^ 2) : ℝ) : ℂ) ^ 2 = 1 - ((w / x : ℝ) : ℂ) ^ 2 := by exact_mod_cast s
    rw [pc]
    linear_combination s' + (-((w / x : ℝ) : ℂ) ^ 2) * Complex.I_sq

/-- The reading of the rate `2wq/(1-q²)` at the frequency `x`. -/
theorem reading_eq {w x q : ℝ} (hw : 0 < w) (hx : w ≤ x) (q0 : 0 < q) (q1 : q < 1) :
    pc w x - q ≠ 0 ∧ 1 + pc w x * q ≠ 0 ∧
    pc w x * (1 - (q : ℂ) ^ 2) / ((pc w x - q) * (1 + pc w x * q)) =
      ((x ^ 2 / ((2 * w * q / (1 - q ^ 2)) ^ 2 + x ^ 2) : ℝ) : ℂ) +
        ((x * (2 * w * q / (1 - q ^ 2)) / ((2 * w * q / (1 - q ^ 2)) ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨n, e⟩ := pc_spec hw hx
  have x0 := hw.trans_le hx
  set p := pc w x
  have p0 : p ≠ 0 := by intro h; rw [h] at n; simp at n
  have r1 : p - q ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_of_nonneg q0.le] at n; linarith
  have r2 : 1 + p * q ≠ 0 := fun h => by
    have : p * q = -1 := by linear_combination h
    have := congrArg norm this
    rw [norm_mul, n, one_mul, Complex.norm_real, Real.norm_of_nonneg q0.le, norm_neg, norm_one] at this
    linarith
  refine ⟨r1, r2, ?_⟩
  have qq : 0 < 1 - q ^ 2 := by nlinarith
  have qC : (1 : ℂ) - (q : ℂ) ^ 2 ≠ 0 := by exact_mod_cast qq.ne'
  have xC : (x : ℂ) ≠ 0 := by exact_mod_cast x0.ne'
  have den : (p - q) * (1 + p * q) = p * ((1 - q ^ 2) - 2 * (w / x : ℝ) * q * Complex.I) := by
    linear_combination (q : ℂ) * e
  have dn : (1 - (q : ℂ) ^ 2) - 2 * (w / x : ℝ) * q * Complex.I ≠ 0 := fun h => by
    rw [h, mul_zero] at den
    exact mul_ne_zero r1 r2 den
  rw [den, mul_div_mul_left _ _ p0]
  clear_value p
  clear den e r1 r2 n p0
  have D : (0 : ℝ) < (2 * w * q) ^ 2 + (x * (1 - q ^ 2)) ^ 2 := by positivity
  have DC : (((2 * w * q) ^ 2 + (x * (1 - q ^ 2)) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast D.ne'
  have e1 : x ^ 2 / ((2 * w * q / (1 - q ^ 2)) ^ 2 + x ^ 2) =
      (x * (1 - q ^ 2)) ^ 2 / ((2 * w * q) ^ 2 + (x * (1 - q ^ 2)) ^ 2) := by
    field_simp; ring
  have e2 : x * (2 * w * q / (1 - q ^ 2)) / ((2 * w * q / (1 - q ^ 2)) ^ 2 + x ^ 2) =
      x * (2 * w * q) * (1 - q ^ 2) / ((2 * w * q) ^ 2 + (x * (1 - q ^ 2)) ^ 2) := by
    field_simp; ring
  have e3 : (1 - (q : ℂ) ^ 2) - 2 * (w / x : ℝ) * q * Complex.I =
      (x * (1 - (q : ℂ) ^ 2) - 2 * w * q * Complex.I) / x := by push_cast; field_simp; ring
  have n0 : x * (1 - (q : ℂ) ^ 2) - 2 * w * q * Complex.I ≠ 0 := fun h => dn (by rw [e3, h, zero_div])
  rw [e1, e2, e3, Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div, ← add_div, div_div_eq_mul_div,
    div_eq_div_iff n0 DC]
  push_cast
  linear_combination (x * (1 - (q : ℂ) ^ 2) * (2 * w * q) ^ 2) * Complex.I_sq
end RheoOED
