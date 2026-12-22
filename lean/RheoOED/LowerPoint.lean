import RheoOED.LowerPole
import RheoOED.PullBack
/-!
# The weight and the rates
-/
open Real MeasureTheory
namespace RheoOED

theorem rate_mono {w p r : ℝ} (hw : 0 < w) (p0 : 0 < p) (hpr : p ≤ r) (r1 : r < 1) :
    2 * w * p / (1 - p ^ 2) ≤ 2 * w * r / (1 - r ^ 2) := by
  have q1 : 0 < 1 - p ^ 2 := by nlinarith
  have q2 : 0 < 1 - r ^ 2 := by nlinarith
  rw [div_le_div_iff₀ q1 q2]
  have : 0 ≤ (r - p) * (1 + p * r) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith [mul_nonneg hw.le this]

/-- The points of the slit, back in the band. -/
theorem slit_band {c h t : ℝ} (c0 : 0 < c) (ch : c < h) (h1 : h < 1) (ht : |t| ≤ c) :
    0 < 1 - h * t ∧ (h - c) / (1 - h * c) ≤ (h - t) / (1 - h * t) ∧
      (h - t) / (1 - h * t) ≤ (h + c) / (1 + h * c) := by
  have h0 := c0.trans ch
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have d : 0 < 1 - h * t := by nlinarith
  have d1 : 0 < 1 - h * c := by nlinarith
  have d2 : 0 < 1 + h * c := by positivity
  have hh : 0 < 1 - h ^ 2 := by nlinarith
  refine ⟨d, ?_, ?_⟩
  · rw [div_le_div_iff₀ d1 d]; nlinarith [mul_nonneg hh.le (show 0 ≤ c - t by linarith)]
  · rw [div_le_div_iff₀ d d2]; nlinarith [mul_nonneg hh.le (show 0 ≤ c + t by linarith)]

/-- The weight and the rates, with the two identities behind the construction. -/
theorem weights {a b w c h : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) (c0 : 0 < c) (ch : c < h)
    (h1 : h < 1) (pa : halfTan w a = (h - c) / (1 - h * c)) (pb : halfTan w b = (h + c) / (1 + h * c)) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : Finset ℕ, ∃ g R : ℝ → ℝ, Continuous g ∧ Continuous R ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x, a ≤ R x ∧ R x ≤ b) ∧
      (∀ ψ, (g ψ : ℂ) = α * (pf c h s 0 ψ - pf c h s 1 ψ - pf c h s (-1) ψ)) ∧
      ∀ x, w ≤ x → ∀ ψ, ((g ψ * (1 - x ^ 2 / (R ψ ^ 2 + x ^ 2)) : ℝ) : ℂ) -
          ((g ψ * (x * R ψ / (R ψ ^ 2 + x ^ 2)) : ℝ) : ℂ) * Complex.I =
        α * (pf c h s (pc w x) ψ + pf c h s (-(pc w x)⁻¹) ψ - pf c h s 1 ψ - pf c h s (-1) ψ) := by
  have h0 := c0.trans ch
  have c1 := ch.trans h1
  obtain ⟨u0, u1, eu⟩ := halfTan_spec hw ha
  obtain ⟨v0, v1, ev⟩ := halfTan_spec hw (ha.trans hab)
  rw [pa] at u0 u1 eu
  rw [pb] at v0 v1 ev
  have SB := fun (t : ℝ) (ht : |t| ≤ c) => slit_band c0 ch h1 ht
  generalize (h - c) / (1 - h * c) = u at *
  generalize (h + c) / (1 + h * c) = v at *
  have vv : 0 < 1 - v ^ 2 := by nlinarith
  have hh : 0 < 1 - h := by linarith
  have α0 : 0 < u * (1 - v ^ 2) / 2 * (1 - h) := by positivity
  refine ⟨_, α0, fun s => ?_⟩
  obtain ⟨α, hα⟩ : ∃ α, α = u * (1 - v ^ 2) / 2 * (1 - h) := ⟨_, rfl⟩
  rw [← hα] at α0 ⊢
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun ψ => c * cos ψ := ⟨_, rfl⟩
  have te : ∀ ψ, c * cos ψ = t ψ := fun ψ => by rw [ht]
  have tc : ∀ ψ, |t ψ| ≤ c := fun ψ => by
    rw [← te, abs_mul, abs_of_pos c0]; exact mul_le_of_le_one_right c0.le (abs_cos_le_one ψ)
  have tcont : Continuous t := by rw [ht]; fun_prop
  have B := fun ψ => SB _ (tc ψ)
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun ψ => (h - t ψ) / (1 - h * t ψ) := ⟨_, rfl⟩
  have qe : ∀ ψ, (h - t ψ) / (1 - h * t ψ) = q ψ := fun ψ => by rw [hq]
  have qcont : Continuous q := by
    rw [hq]; exact Continuous.div (by fun_prop) (by fun_prop) fun ψ => (B ψ).1.ne'
  simp only [qe] at B
  have q0 : ∀ ψ, 0 < q ψ := fun ψ => u0.trans_le (B ψ).2.1
  have q1 : ∀ ψ, q ψ < 1 := fun ψ => (B ψ).2.2.trans_lt v1
  have qq : ∀ ψ, 0 < 1 - q ψ ^ 2 := fun ψ => by have := q0 ψ; have := q1 ψ; nlinarith
  have we : ∀ ψ, wt h (t ψ) = q ψ * (1 - q ψ ^ 2) / (1 + q ψ ^ 2) * (1 - h * t ψ) := fun ψ => by
    rw [wt, qe]
  have W : ∀ ψ, α ≤ wt h (t ψ) := fun ψ => by
    have b := B ψ
    rw [we, hα]
    have x1 : u * (1 - v ^ 2) ≤ q ψ * (1 - q ψ ^ 2) := by
      refine mul_le_mul b.2.1 ?_ vv.le (q0 ψ).le
      have : q ψ ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (q0 ψ).le b.2.2 2
      linarith
    have x2 : u * (1 - v ^ 2) / 2 ≤ q ψ * (1 - q ψ ^ 2) / (1 + q ψ ^ 2) :=
      div_le_div₀ (mul_nonneg (q0 ψ).le (qq ψ).le) x1 (by positivity) (by have := qq ψ; linarith)
    have x3 : 1 - h ≤ 1 - h * t ψ := by
      have := (abs_le.1 (tc ψ)).2
      nlinarith
    exact mul_le_mul x2 x3 hh.le (div_nonneg (mul_nonneg (q0 ψ).le (qq ψ).le) (by positivity))
  have Wc : Continuous fun ψ => wt h (t ψ) := by
    simp only [we]
    refine (Continuous.div (by fun_prop) (by fun_prop) fun ψ => ?_).mul (by fun_prop)
    positivity
  have W0 : ∀ ψ, 0 < wt h (t ψ) := fun ψ => α0.trans_le (W ψ)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun ψ => (Gs c s (ec ψ)).re := ⟨_, rfl⟩
  have Fc : Continuous F := by rw [hF]; exact Complex.continuous_re.comp (Gs_ec_cont c0 c1 s)
  have F1 : ∀ ψ, |F ψ| ≤ 1 := fun ψ => by
    rw [hF]; exact (Complex.abs_re_le_norm _).trans (Gs_le c0 c1 s (ec_norm ψ).le)
  have pfe : ∀ p ψ, pf c h s p ψ = (F ψ : ℂ) * pole h p (t ψ) := fun p ψ => by rw [pf, hF, te]
  have n1 : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have n3 : (1 : ℝ) + h ≠ 0 := by linarith
  have gw : ∀ ψ, ((α * F ψ / wt h (t ψ) : ℝ) : ℂ) * wt h (t ψ) = α * F ψ := fun ψ => by
    have w0 : (wt h (t ψ) : ℂ) ≠ 0 := by exact_mod_cast (W0 ψ).ne'
    push_cast; exact div_mul_cancel₀ _ w0
  refine ⟨fun ψ => α * F ψ / wt h (t ψ), fun ψ => 2 * w * q ψ / (1 - q ψ ^ 2),
    Continuous.div (by fun_prop) Wc fun ψ => (W0 ψ).ne',
    Continuous.div (by fun_prop) (by fun_prop) fun ψ => (qq ψ).ne', fun ψ => ?_, fun ψ => ?_,
    fun ψ => ?_, fun x hx ψ => ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos α0, abs_of_pos (W0 ψ), div_le_one (W0 ψ)]
    exact (mul_le_of_le_one_right α0.le (F1 ψ)).trans (W ψ)
  · rw [← eu, ← ev]
    exact ⟨rate_mono hw u0 (B ψ).2.1 (q1 ψ), rate_mono hw (q0 ψ) (B ψ).2.2 v1⟩
  · have := one_eq_poles (B ψ).1.ne' n1 hh.ne' n3 (by rw [qe]; exact sub_ne_zero.2 (q1 ψ).ne')
      (by rw [qe]; exact q0 ψ)
    have g' := gw ψ
    rw [pfe, pfe, pfe]
    generalize ((α * F ψ / wt h (t ψ) : ℝ) : ℂ) = G at *
    linear_combination G * this + (pole h 0 (t ψ) - pole h 1 (t ψ) - pole h (-1) (t ψ)) * g'
  · obtain ⟨pn, -⟩ := pc_spec hw hx
    obtain ⟨r1, r2, rd⟩ := reading_eq hw hx (q0 ψ) (q1 ψ)
    generalize pc w x = p at *
    have p0 : p ≠ 0 := by intro h; rw [h] at pn; simp at pn
    have pn' : ‖-p⁻¹‖ = 1 := by rw [norm_neg, norm_inv, pn, inv_one]
    have m1 := (mobius_circle h0 h1 pn).2.1
    have m2 := (mobius_circle h0 h1 pn').2.1
    have := one_sub_reading (B ψ).1.ne' n1 hh.ne' n3 p0 m1 m2 (by rw [qe]; exact sub_ne_zero.2 (q1 ψ).ne')
      (by rw [qe]; exact q0 ψ) (by rw [qe]; exact r1) (by rw [qe]; exact r2)
    rw [qe, rd] at this
    have g' := gw ψ
    rw [pfe, pfe, pfe, pfe, Complex.ofReal_mul, Complex.ofReal_mul (α * F ψ / wt h (t ψ))]
    generalize ((α * F ψ / wt h (t ψ) : ℝ) : ℂ) = G at *
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination G * this + (pole h p (t ψ) + pole h (-p⁻¹) (t ψ) - pole h 1 (t ψ) -
      pole h (-1) (t ψ)) * g'
end RheoOED
