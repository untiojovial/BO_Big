import RheoOED.ModulusErr
import RheoOED.DesignBound
/-!
# From the rates and frequencies to the slit

With `p = halfTan w r` the band `[a,b]` becomes `[p_a,p_b]`, and `t = (h-p)/(1-hp)` maps it to the slit
`[-c,c]` and the zero rate to `h`. The exponent and the constant of the paper are those of the slit.
-/
open Real
namespace RheoOED

noncomputable def tq (a w : ℝ) : ℝ := a / √(a ^ 2 + w ^ 2)
/-- The parameter `λ` of the paper. -/
noncomputable def limLam (a b w : ℝ) : ℝ :=
  (1 + tq a w) * (1 - tq b w) / ((1 - tq a w) * (1 + tq b w))
/-- The exponent `γ = F(φ|λ)/K(λ)`, `sin² φ = t_a(1+t_b)/(t_b(1+t_a))`. -/
noncomputable def limGamma (a b w : ℝ) : ℝ :=
  ellF (arcsin √(tq a w * (1 + tq b w) / (tq b w * (1 + tq a w)))) (limLam a b w) / ellK (limLam a b w)
/-- The number `M = K(1-λ)/(2π K(λ))` of frequencies per unit of `log (1/ε)`. -/
noncomputable def limM (a b w : ℝ) : ℝ := ellK (1 - limLam a b w) / (2 * π * ellK (limLam a b w))

theorem exists_slit {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1) : ∃ c h : ℝ,
    0 < c ∧ c < h ∧ h < 1 ∧ p = (h - c) / (1 - h * c) ∧ r = (h + c) / (1 + h * c) := by
  have r0 : 0 < r := hp.trans hpr
  have q : 0 < 1 + p * r := by positivity
  set T := (p + r) / (1 + p * r) with hT
  have T0 : 0 < T := by positivity
  have T1 : T < 1 := by rw [hT, div_lt_one q]; nlinarith [mul_pos (sub_pos.2 (hpr.trans hr)) (sub_pos.2 hr)]
  have s0 := sqrt_pos.2 T0
  have s1 : √T < 1 := by rw [sqrt_lt' one_pos]; linarith
  obtain ⟨h0, h1, e, -⟩ := stp_spec s0 s1
  rw [sq_sqrt T0.le] at e
  set h := stp √T
  have e' : (p + r) * (1 + h ^ 2) = 2 * h * (1 + p * r) := by
    rw [hT, div_mul_eq_mul_div, div_eq_iff q.ne'] at e; linarith
  have hph : p < h := by
    by_contra hc; push_neg at hc
    have f1 : 0 < (r - h) * (1 - h * p) := mul_pos (by linarith) (by nlinarith)
    have f2 : 0 ≤ (p - h) * (1 - h * r) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have d : 0 < 1 - h * p := by nlinarith
  refine ⟨(h - p) / (1 - h * p), h, div_pos (by linarith) d, ?_, h1, ?_, ?_⟩
  · rw [div_lt_iff₀ d]; nlinarith [mul_pos hp (show 0 < 1 - h ^ 2 by nlinarith)]
  · have d2 : 1 - h ^ 2 ≠ 0 := by nlinarith
    have : 1 - h * ((h - p) / (1 - h * p)) = (1 - h ^ 2) / (1 - h * p) := by field_simp; ring
    rw [this]; field_simp; ring
  · have d2 : 0 < 1 + h ^ 2 - 2 * h * p := by nlinarith [sq_nonneg (h - 1)]
    have : 1 + h * ((h - p) / (1 - h * p)) = (1 + h ^ 2 - 2 * h * p) / (1 - h * p) := by field_simp; ring
    rw [this]
    have d3 := d2.ne'
    rw [eq_div_iff (div_ne_zero d3 d.ne')]
    field_simp
    linear_combination e'

theorem tq_halfTan {a w : ℝ} (hw : 0 < w) (ha : 0 < a) :
    tq a w = 2 * halfTan w a / (1 + halfTan w a ^ 2) := by
  have s := sq_sqrt (show 0 ≤ a ^ 2 + w ^ 2 by positivity)
  have s0 := sqrt_pos.2 (show 0 < a ^ 2 + w ^ 2 by positivity)
  unfold tq halfTan
  set R := √(a ^ 2 + w ^ 2)
  clear_value R
  have : a ^ 2 + (R - w) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff s0.ne' (by positivity)]
  field_simp
  linear_combination (-a ^ 2 * 1) * s

theorem lam_aux {p r c h : ℝ} (p1 : p < 1) (r0 : 0 < r) (c0 : 0 < c) (c1 : c < 1) (h0 : 0 < h)
    (h1 : h < 1) (p0 : 0 < p) (ea : p = (h - c) / (1 - h * c)) (eb : r = (h + c) / (1 + h * c)) :
    (1 + 2 * p / (1 + p ^ 2)) * (1 - 2 * r / (1 + r ^ 2)) /
      ((1 - 2 * p / (1 + p ^ 2)) * (1 + 2 * r / (1 + r ^ 2))) = slitL c := by
  have d1 : 0 < 1 - h * c := by nlinarith
  have d2 : 0 < 1 + h * c := by positivity
  have e1 : (1 + p) / (1 - p) = (1 + h) * (1 - c) / ((1 - h) * (1 + c)) := by
    rw [div_eq_div_iff (by linarith) (by nlinarith), ea]; field_simp; ring
  have e2 : (1 - r) / (1 + r) = (1 - h) * (1 - c) / ((1 + h) * (1 + c)) := by
    rw [div_eq_div_iff (by linarith) (by positivity), eb]; field_simp; ring
  have e3 : (1 + 2 * p / (1 + p ^ 2)) * (1 - 2 * r / (1 + r ^ 2)) /
      ((1 - 2 * p / (1 + p ^ 2)) * (1 + 2 * r / (1 + r ^ 2))) =
      ((1 + p) / (1 - p) * ((1 - r) / (1 + r))) ^ 2 := by
    have a1 : 1 - p ≠ 0 := by linarith
    have a2 : 1 + r ≠ 0 := by positivity
    have a3 : 1 + p ^ 2 ≠ 0 := by positivity
    have a4 : 1 + r ^ 2 ≠ 0 := by positivity
    have b1 : 1 + 2 * p / (1 + p ^ 2) = (1 + p) ^ 2 / (1 + p ^ 2) := by field_simp; ring
    have b2 : 1 - 2 * r / (1 + r ^ 2) = (1 - r) ^ 2 / (1 + r ^ 2) := by field_simp; ring
    have b3 : 1 - 2 * p / (1 + p ^ 2) = (1 - p) ^ 2 / (1 + p ^ 2) := by field_simp; ring
    have b4 : 1 + 2 * r / (1 + r ^ 2) = (1 + r) ^ 2 / (1 + r ^ 2) := by field_simp; ring
    rw [b1, b2, b3, b4]; field_simp; ring
  rw [e3, e1, e2, slitL]
  have a1 : 1 - h ≠ 0 := by linarith
  have a2 : 1 + h ≠ 0 := by positivity
  have a3 : 1 + c ≠ 0 := by positivity
  field_simp; ring

theorem y_aux {p r c h : ℝ} (r0 : 0 < r) (c0 : 0 < c) (c1 : c < 1) (h0 : 0 < h)
    (h1 : h < 1) (p0 : 0 < p) (ea : p = (h - c) / (1 - h * c)) (eb : r = (h + c) / (1 + h * c)) :
    2 * p / (1 + p ^ 2) * (1 + 2 * r / (1 + r ^ 2)) /
      (2 * r / (1 + r ^ 2) * (1 + 2 * p / (1 + p ^ 2))) = slitY c h := by
  have d1 : 0 < 1 - h * c := by nlinarith
  have d2 : 0 < 1 + h * c := by positivity
  have a1 : 1 - c ≠ 0 := by linarith
  have a2 : 1 + h ≠ 0 := by positivity
  have a3 : 1 + c ≠ 0 := by positivity
  have a4 : h + c ≠ 0 := by positivity
  have e1 : p / (1 + p) ^ 2 = (h - c) * (1 - h * c) / ((1 + h) ^ 2 * (1 - c) ^ 2) := by
    have : 1 + p = (1 + h) * (1 - c) / (1 - h * c) := by rw [ea]; field_simp; ring
    rw [this, ea]; field_simp; ring
  have e2 : (1 + r) ^ 2 / r = (1 + h) ^ 2 * (1 + c) ^ 2 / ((h + c) * (1 + h * c)) := by
    have : 1 + r = (1 + h) * (1 + c) / (1 + h * c) := by rw [eb]; field_simp; ring
    rw [this, eb]; field_simp; ring
  have e3 : 2 * p / (1 + p ^ 2) * (1 + 2 * r / (1 + r ^ 2)) /
      (2 * r / (1 + r ^ 2) * (1 + 2 * p / (1 + p ^ 2))) = p / (1 + p) ^ 2 * ((1 + r) ^ 2 / r) := by
    have a3 : 1 + p ^ 2 ≠ 0 := by positivity
    have a4 : 1 + r ^ 2 ≠ 0 := by positivity
    have a5 : 1 + p ≠ 0 := by positivity
    have b1 : 1 + 2 * p / (1 + p ^ 2) = (1 + p) ^ 2 / (1 + p ^ 2) := by field_simp; ring
    have b4 : 1 + 2 * r / (1 + r ^ 2) = (1 + r) ^ 2 / (1 + r ^ 2) := by field_simp; ring
    rw [b1, b4]; field_simp; ring
  rw [e3, e1, e2, slitY, mul_comm c h]
  field_simp; ring

/-- The parameters of the slit of a band. -/
theorem band_slit {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) : ∃ c h : ℝ,
    0 < c ∧ c < h ∧ h < 1 ∧ halfTan w a = (h - c) / (1 - h * c) ∧
    halfTan w b = (h + c) / (1 + h * c) ∧ limGamma a b w = slitG c h ∧
    limM a b w = 1 / (2 * slitV c) := by
  have hb := ha.trans hab
  obtain ⟨p0, p1, ep⟩ := halfTan_spec hw ha
  obtain ⟨r0, r1, er⟩ := halfTan_spec hw hb
  have ta := tq_halfTan hw ha
  have tb := tq_halfTan hw hb
  set p := halfTan w a
  set r := halfTan w b
  have hpr : p < r := by
    by_contra hc; push_neg at hc
    have q1 : 0 < 1 - p ^ 2 := by nlinarith
    have q2 : 0 < 1 - r ^ 2 := by nlinarith
    rw [← ep, ← er, div_lt_div_iff₀ q1 q2] at hab
    have : 0 ≤ (p - r) * (1 + p * r) := mul_nonneg (by linarith) (by positivity)
    nlinarith [mul_nonneg hw.le this]
  obtain ⟨c, h, c0, ch, h1, ea, eb⟩ := exists_slit p0 hpr r1
  have h0 := c0.trans ch
  have c1 := ch.trans h1
  have d1 : 0 < 1 - h * c := by nlinarith
  have d2 : 0 < 1 + h * c := by positivity
  have l : limLam a b w = slitL c := by
    rw [limLam, ta, tb]; exact lam_aux p1 r0 c0 c1 h0 h1 p0 ea eb
  have y : tq a w * (1 + tq b w) / (tq b w * (1 + tq a w)) = slitY c h := by
    rw [ta, tb]; exact y_aux r0 c0 c1 h0 h1 p0 ea eb
  refine ⟨c, h, c0, ch, h1, ea, eb, ?_, ?_⟩
  · rw [limGamma, l, y, slitG, slitF_one c0 c1, slitF]
    have := (ellK_pos (slitL_mem c0 c1).2 (slitL_mem c0 c1).1.le).ne'
    have : 1 + c ≠ 0 := by positivity
    field_simp; ring
  · rw [limM, l, slitV]
    obtain ⟨l0, l1⟩ := slitL_mem c0 c1
    have := (ellK_pos l1 l0.le).ne'
    have := (ellK_pos (l := 1 - slitL c) (by linarith) (by linarith)).ne'
    have := pi_pos.ne'
    generalize ellK (1 - slitL c) = A at *
    generalize ellK (slitL c) = B at *
    field_simp; left; ring
end RheoOED
