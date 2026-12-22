import Mathlib
/-!
# Elliptic integrals of a slit

`ellF φ l` and `ellK l` are the incomplete and complete elliptic integrals of the first kind with
parameter `l`. `slitF c` is the primitive of `1/√((u²-c²)(1-c²u²))` that vanishes at `c`, written with
`ellF`. The quadratic map `u ↦ (u²-c₁)/(1-c₁u²)`, with `c₁ = stp c`, takes the slit `[-c,c]` to
`[-c₁,c₁]` and multiplies `slitF` by `2/(1+c₁²)` (Landen).
-/
open Real Set
namespace RheoOED

noncomputable def ellF (φ l : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, 1 / √(1 - l * sin θ ^ 2)
noncomputable def ellK (l : ℝ) : ℝ := ellF (π / 2) l

theorem ell_pos {l : ℝ} (hl : l < 1) (h0 : 0 ≤ l) (θ : ℝ) : 0 < 1 - l * sin θ ^ 2 := by
  nlinarith [sin_sq_le_one θ, sq_nonneg (sin θ)]

theorem ell_cont {l : ℝ} (hl : l < 1) (h0 : 0 ≤ l) :
    Continuous fun θ => 1 / √(1 - l * sin θ ^ 2) :=
  Continuous.div (by fun_prop) (by fun_prop) fun θ => (sqrt_pos.2 (ell_pos hl h0 θ)).ne'

theorem ellF_deriv {l : ℝ} (hl : l < 1) (h0 : 0 ≤ l) (φ : ℝ) :
    HasDerivAt (fun φ => ellF φ l) (1 / √(1 - l * sin φ ^ 2)) φ := by
  have hc := ell_cont hl h0
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem ellF_zero (l : ℝ) : ellF 0 l = 0 := by simp [ellF]

theorem ellK_bounds {l : ℝ} (hl : l < 1) (h0 : 0 ≤ l) :
    π / 2 ≤ ellK l ∧ ellK l ≤ π / 2 / √(1 - l) := by
  have hc := ell_cont hl h0
  have p := pi_pos
  constructor
  · have := intervalIntegral.integral_mono_on (a := 0) (b := π / 2) (by positivity)
      (intervalIntegrable_const (c := (1 : ℝ)) (μ := MeasureTheory.volume))
      (hc.intervalIntegrable _ _) fun θ _ => by
        rw [le_div_iff₀ (sqrt_pos.2 (ell_pos hl h0 θ)), one_mul, sqrt_le_one]
        nlinarith [sq_nonneg (sin θ)]
    simpa [ellK, ellF] using this
  · have := intervalIntegral.integral_mono_on (a := 0) (b := π / 2) (by positivity)
      (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := 1 / √(1 - l)) (μ := MeasureTheory.volume)) fun θ _ => by
        apply one_div_le_one_div_of_le (sqrt_pos.2 (by linarith))
        apply sqrt_le_sqrt
        nlinarith [sin_sq_le_one θ]
    have e : ellK l ≤ (π / 2) * (1 / √(1 - l)) := by simpa [ellK, ellF] using this
    rw [mul_one_div] at e; exact e

theorem ellK_pos {l : ℝ} (hl : l < 1) (h0 : 0 ≤ l) : 0 < ellK l :=
  lt_of_lt_of_le (by positivity) (ellK_bounds hl h0).1

/-- `sin² φ` as a function of the position `u ∈ [c,1]`. -/
noncomputable def slitY (c u : ℝ) : ℝ :=
  ((1 + c) / (1 - c)) ^ 2 * ((u - c) * (1 - c * u)) / ((u + c) * (1 + c * u))

/-- The parameter of the elliptic integrals of the slit `[-c,c]`. -/
noncomputable def slitL (c : ℝ) : ℝ := ((1 - c) / (1 + c)) ^ 4

noncomputable def slitF (c u : ℝ) : ℝ :=
  2 / (1 + c) ^ 2 * ellF (arcsin √(slitY c u)) (slitL c)

variable {c u : ℝ}

theorem slitL_mem (h0 : 0 < c) (h1 : c < 1) : 0 < slitL c ∧ slitL c < 1 := by
  have : 0 < (1 - c) / (1 + c) := div_pos (by linarith) (by linarith)
  refine ⟨pow_pos this 4, pow_lt_one₀ this.le ?_ (by norm_num)⟩
  rw [div_lt_one (by linarith)]; linarith

theorem slitY_sub (h0 : 0 < c) (h1 : c < 1) (hu : 0 < u) :
    1 - slitY c u = 2 * c * (1 + c ^ 2) * (1 - u) ^ 2 / ((1 - c) ^ 2 * ((u + c) * (1 + c * u))) := by
  have a1 : 1 - c ≠ 0 := by linarith
  have a2 : u + c ≠ 0 := by positivity
  have a3 : 1 + c * u ≠ 0 := by positivity
  unfold slitY; field_simp; ring

theorem slitL_sub (h0 : 0 < c) (h1 : c < 1) (hu : 0 < u) :
    1 - slitL c * slitY c u =
      2 * c * (1 + c ^ 2) * (1 + u) ^ 2 / ((1 + c) ^ 2 * ((u + c) * (1 + c * u))) := by
  have a1 : 1 - c ≠ 0 := by linarith
  have a0 : 1 + c ≠ 0 := by linarith
  have a2 : u + c ≠ 0 := by positivity
  have a3 : 1 + c * u ≠ 0 := by positivity
  unfold slitY slitL; field_simp; ring

theorem slitY_self (c : ℝ) : slitY c c = 0 := by simp [slitY]
theorem slitY_one (h0 : 0 < c) (h1 : c < 1) : slitY c 1 = 1 := by
  have := slitY_sub (u := 1) h0 h1 one_pos; norm_num at this; linarith

theorem slitF_self (c : ℝ) : slitF c c = 0 := by simp [slitF, slitY_self, ellF_zero]
theorem slitF_one (h0 : 0 < c) (h1 : c < 1) : slitF c 1 = 2 / (1 + c) ^ 2 * ellK (slitL c) := by
  simp [slitF, slitY_one h0 h1, ellK]

theorem slitY_hasDeriv (h0 : 0 < c) (h1 : c < 1) (hu : 0 < u) :
    HasDerivAt (slitY c) (((1 + c) / (1 - c)) ^ 2 * (2 * c * (1 + c ^ 2) * (1 - u ^ 2)) /
      ((u + c) * (1 + c * u)) ^ 2) u := by
  have a1 : 1 - c ≠ 0 := by linarith
  have a2 : u + c ≠ 0 := by positivity
  have a3 : 1 + c * u ≠ 0 := by positivity
  have n1 : HasDerivAt (fun u : ℝ => (u - c) * (1 - c * u)) (1 * (1 - c * u) + (u - c) * (-(c * 1))) u :=
    ((hasDerivAt_id u).sub_const c).mul (((hasDerivAt_id u).const_mul c).const_sub 1)
  have n2 : HasDerivAt (fun u : ℝ => (u + c) * (1 + c * u)) (1 * (1 + c * u) + (u + c) * (c * 1)) u :=
    ((hasDerivAt_id u).add_const c).mul (((hasDerivAt_id u).const_mul c).const_add 1)
  convert (n1.const_mul (((1 + c) / (1 - c)) ^ 2)).div n2 (mul_ne_zero a2 a3) using 1
  field_simp; ring

theorem slitF_hasDeriv (h0 : 0 < c) (h1 : c < 1) (hu : c < u) (hu1 : u < 1) :
    HasDerivAt (slitF c) (1 / √((u ^ 2 - c ^ 2) * (1 - c ^ 2 * u ^ 2))) u := by
  have u0 : 0 < u := h0.trans hu
  have cu : c * u < 1 := by nlinarith
  obtain ⟨l0, l1⟩ := slitL_mem h0 h1
  have a1 : 0 < 1 - c := by linarith
  have a0 : 0 < 1 + c := by linarith
  have a2 : 0 < u + c := by positivity
  have a3 : 0 < 1 + c * u := by positivity
  have a4 : 0 < u - c := by linarith
  have a5 : 0 < 1 - c * u := by linarith
  have a6 : 0 < 1 - u := by linarith
  have y0 : 0 < slitY c u := by unfold slitY; positivity
  have y1 : 0 < 1 - slitY c u := by rw [slitY_sub h0 h1 u0]; positivity
  have y2 : 0 < 1 - slitL c * slitY c u := by rw [slitL_sub h0 h1 u0]; positivity
  have s1 : √(slitY c u) < 1 := by rw [sqrt_lt' one_pos]; linarith
  have s0 := sqrt_nonneg (slitY c u)
  have d1 := (slitY_hasDeriv h0 h1 u0).sqrt y0.ne'
  have d2 := (hasDerivAt_arcsin (x := √(slitY c u)) (by linarith) s1.ne).comp u d1
  have d3 := ((ellF_deriv l1 l0.le (arcsin √(slitY c u))).comp u d2).const_mul (2 / (1 + c) ^ 2)
  convert d3 using 1
  rw [sin_arcsin (by linarith) s1.le, sq_sqrt y0.le]
  have q0 : 0 < (u ^ 2 - c ^ 2) * (1 - c ^ 2 * u ^ 2) := by
    have : (u ^ 2 - c ^ 2) * (1 - c ^ 2 * u ^ 2) = (u - c) * (u + c) * ((1 - c * u) * (1 + c * u)) := by ring
    rw [this]; positivity
  have b6 : 0 < 1 - u ^ 2 := by nlinarith
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow, one_pow]
  rw [sq_sqrt q0.le, sq_sqrt y2.le, sq_sqrt y1.le, sq_sqrt y0.le, slitY_sub h0 h1 u0,
    slitL_sub h0 h1 u0, slitY]
  have : (u ^ 2 - c ^ 2) * (1 - c ^ 2 * u ^ 2) = (u - c) * (u + c) * ((1 - c * u) * (1 + c * u)) := by ring
  rw [this]
  have e6 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
  rw [e6]
  have a7 : 0 < 1 + u := by linarith
  field_simp; ring

theorem slitF_cont (h0 : 0 < c) (h1 : c < 1) : ContinuousOn (slitF c) (Icc c 1) := by
  obtain ⟨l0, l1⟩ := slitL_mem h0 h1
  have k1 : ContinuousOn (slitY c) (Icc c 1) := fun u hu =>
    (slitY_hasDeriv h0 h1 (h0.trans_le hu.1)).continuousAt.continuousWithinAt
  have k2 : Continuous fun φ => ellF φ (slitL c) :=
    continuous_iff_continuousAt.2 fun φ => (ellF_deriv l1 l0.le φ).continuousAt
  exact continuousOn_const.mul (k2.comp_continuousOn (continuous_arcsin.comp_continuousOn k1.sqrt))
end RheoOED
