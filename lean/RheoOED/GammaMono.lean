import RheoOED.Geometry
/-!
# Theorem 14 (iv): `γ` lies in `(0,1)` and decreases strictly in `b`
-/
open Real Set
namespace RheoOED

noncomputable def gY (s t x : ℝ) : ℝ := (s - x) * (1 + t) / ((t - x) * (1 + s))
noncomputable def gL (s t : ℝ) : ℝ := (1 + s) * (1 - t) / ((1 - s) * (1 + t))
/-- The integral of `dx/√((1-x²)(1-x/t)(1-x/s))` from `x` to `s`, up to a factor free of `t`. -/
noncomputable def gP (s t x : ℝ) : ℝ := √(t / (1 + t)) * ellF (arcsin √(gY s t x)) (gL s t)

variable {s t x : ℝ}

theorem gL_mem (s0 : 0 < s) (st : s < t) (t1 : t < 1) : 0 < gL s t ∧ gL s t < 1 := by
  have a : 0 < 1 - s := by linarith
  have b : 0 < 1 - t := by linarith
  have c : 0 < 1 + t := by linarith
  refine ⟨by unfold gL; positivity, ?_⟩
  rw [gL, div_lt_one (by positivity)]; nlinarith

theorem gY_sub (s0 : 0 < s) (st : s < t) (hx : x < t) :
    1 - gY s t x = (t - s) * (1 + x) / ((t - x) * (1 + s)) := by
  have a : t - x ≠ 0 := by linarith
  have b : 1 + s ≠ 0 := by linarith
  rw [gY]; field_simp; ring

theorem gL_sub (s0 : 0 < s) (st : s < t) (t1 : t < 1) (hx : x < t) :
    1 - gL s t * gY s t x = (t - s) * (1 - x) / ((1 - s) * (t - x)) := by
  have a : t - x ≠ 0 := by linarith
  have b : 1 + s ≠ 0 := by linarith
  have c : 1 - s ≠ 0 := by linarith
  have d : 1 + t ≠ 0 := by linarith
  rw [gY, gL]; field_simp; ring

theorem gP_hasDeriv (s0 : 0 < s) (st : s < t) (t1 : t < 1) (hx : -1 < x) (hs : x < s) :
    HasDerivAt (gP s t) (-(√((1 - s) / ((s - x) * (1 - x ^ 2))) / 2 * √(t / (t - x)))) x := by
  have t0 := s0.trans st
  have a1 : 0 < t - x := by linarith
  have a2 : 0 < s - x := by linarith
  have a3 : 0 < 1 + x := by linarith
  have a4 : 0 < 1 - x := by linarith
  have a5 : 0 < t - s := by linarith
  have a6 : 0 < 1 - s := by linarith
  have a7 : 0 < 1 + s := by linarith
  have a8 : 0 < 1 + t := by linarith
  have a9 : 0 < 1 - x ^ 2 := by nlinarith
  obtain ⟨L0, L1⟩ := gL_mem s0 st t1
  have y0 : 0 < gY s t x := by unfold gY; positivity
  have y1 : 0 < 1 - gY s t x := by rw [gY_sub s0 st (hs.trans st)]; positivity
  have dY : HasDerivAt (gY s t) (-((1 + t) * (t - s) / ((1 + s) * (t - x) ^ 2))) x := by
    have n : HasDerivAt (fun x => (s - x) * (1 + t)) (-1 * (1 + t)) x :=
      ((hasDerivAt_id x).const_sub s).mul_const _
    have d : HasDerivAt (fun x => (t - x) * (1 + s)) (-1 * (1 + s)) x :=
      ((hasDerivAt_id x).const_sub t).mul_const _
    refine (n.div d (by positivity)).congr_deriv ?_
    field_simp; ring
  have sy : √(gY s t x) < 1 := by rw [sqrt_lt' one_pos]; linarith
  have sy0 := sqrt_nonneg (gY s t x)
  have dA := (hasDerivAt_arcsin (by linarith) sy.ne).comp x (dY.sqrt y0.ne')
  have dF := ((ellF_deriv L1 L0.le (arcsin √(gY s t x))).comp x dA).const_mul √(t / (1 + t))
  refine dF.congr_deriv ?_
  rw [sin_arcsin (by linarith) sy.le, sq_sqrt y0.le, gL_sub s0 st t1 (hs.trans st),
    gY_sub s0 st (hs.trans st)]
  have pull : ∀ {P Q : ℝ}, 0 < P → 0 < Q → P ^ 2 = Q ^ 2 → P = Q := fun hP hQ h =>
    (sq_eq_sq₀ hP.le hQ.le).1 h
  have e : √(t / (1 + t)) * (1 / √((t - s) * (1 - x) / ((1 - s) * (t - x))) *
      (1 / √((t - s) * (1 + x) / ((t - x) * (1 + s))) *
        ((1 + t) * (t - s) / ((1 + s) * (t - x) ^ 2) / (2 * √(gY s t x))))) =
      √((1 - s) / ((s - x) * (1 - x ^ 2))) / 2 * √(t / (t - x)) := by
    apply pull
    · positivity
    · positivity
    · simp only [mul_pow, div_pow]
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt y0.le,
        sq_sqrt (by positivity), sq_sqrt (by positivity), gY,
        show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
      field_simp; ring
  rw [← e]; ring

theorem gP_cont (s0 : 0 < s) (st : s < t) (t1 : t < 1) : ContinuousOn (gP s t) (Icc (-1) s) := by
  obtain ⟨L0, L1⟩ := gL_mem s0 st t1
  have cF : Continuous fun φ => ellF φ (gL s t) :=
    continuous_iff_continuousAt.2 fun φ => (ellF_deriv L1 L0.le φ).continuousAt
  refine continuousOn_const.mul (cF.comp_continuousOn (continuous_arcsin.comp_continuousOn
    (ContinuousOn.sqrt ?_)))
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
  have : 0 < t - x := by linarith [hx.2]
  have : 0 < 1 + s := by linarith
  positivity

theorem gP_end (s t : ℝ) : gP s t s = 0 := by simp [gP, gY, ellF_zero]

theorem gP_start (s0 : 0 < s) (st : s < t) : gP s t (-1) = √(t / (1 + t)) * ellK (gL s t) := by
  have a : 1 + s ≠ 0 := by linarith
  have b : 1 + t ≠ 0 := by linarith
  have : gY s t (-1) = 1 := by
    rw [gY, sub_neg_eq_add, sub_neg_eq_add, add_comm s, add_comm t]; field_simp; ring
  rw [gP, this, sqrt_one, arcsin_one, ellK]

theorem gP_anti (s0 : 0 < s) (st : s < t) (t1 : t < 1) : StrictAntiOn (gP s t) (Icc (-1) s) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (gP_cont s0 st t1) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(gP_hasDeriv s0 st t1 hx.1 hx.2).deriv]
  have a1 : 0 < t - x := by linarith [hx.2]
  have a2 : 0 < s - x := by linarith [hx.2]
  have a6 : 0 < 1 - s := by linarith
  have a9 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have t0 := s0.trans st
  have : 0 < √((1 - s) / ((s - x) * (1 - x ^ 2))) / 2 * √(t / (t - x)) := by positivity
  linarith

/-- The exponent in these variables. -/
noncomputable def gG (s t : ℝ) : ℝ := gP s t 0 / gP s t (-1)

theorem gG_mem (s0 : 0 < s) (st : s < t) (t1 : t < 1) : 0 < gG s t ∧ gG s t < 1 := by
  have A := gP_anti s0 st t1
  have i0 : (0 : ℝ) ∈ Icc (-1) s := ⟨by norm_num, s0.le⟩
  have i1 : (-1 : ℝ) ∈ Icc (-1) s := ⟨le_rfl, by linarith⟩
  have i2 : s ∈ Icc (-1) s := ⟨by linarith, le_rfl⟩
  have h1 := A i0 i2 s0
  have h2 := A i1 i0 (by norm_num)
  rw [gP_end] at h1
  exact ⟨div_pos h1 (h1.trans h2), (div_lt_one (h1.trans h2)).2 h2⟩

theorem gG_anti {t' : ℝ} (s0 : 0 < s) (st : s < t) (tt : t < t') (t1 : t' < 1) : gG s t' < gG s t := by
  have st' := st.trans tt
  have t1' := tt.trans t1
  have t0 := s0.trans st
  have cD := (gP_cont s0 st t1').sub (gP_cont s0 st' t1)
  have dD : ∀ x, -1 < x → x < s → deriv (fun x => gP s t x - gP s t' x) x =
      √((1 - s) / ((s - x) * (1 - x ^ 2))) / 2 * (√(t' / (t' - x)) - √(t / (t - x))) := fun x h1 h2 => by
    rw [((gP_hasDeriv s0 st t1' h1 h2).sub (gP_hasDeriv s0 st' t1 h1 h2)).deriv]; ring
  have wp : ∀ x, -1 < x → x < s → 0 < √((1 - s) / ((s - x) * (1 - x ^ 2))) / 2 := fun x h1 h2 => by
    have a2 : 0 < s - x := by linarith
    have a6 : 0 < 1 - s := by linarith
    have a9 : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  have R : StrictAntiOn (fun x => gP s t x - gP s t' x) (Icc 0 s) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (cD.mono (Icc_subset_Icc_left (by norm_num))) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [dD x (by linarith [hx.1]) hx.2]
    refine mul_neg_of_pos_of_neg (wp x (by linarith [hx.1]) hx.2) (sub_neg.2 ?_)
    have b1 : 0 < t - x := by linarith [hx.2]
    have b2 : 0 < t' - x := by linarith [hx.2]
    refine sqrt_lt_sqrt (div_nonneg (t0.trans tt).le b2.le) ?_
    rw [div_lt_div_iff₀ b2 b1]; nlinarith [mul_pos hx.1 (sub_pos.2 tt)]
  have Q : StrictMonoOn (fun x => gP s t x - gP s t' x) (Icc (-1) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (cD.mono (Icc_subset_Icc_right s0.le)) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [dD x hx.1 (hx.2.trans s0)]
    refine mul_pos (wp x hx.1 (hx.2.trans s0)) (sub_pos.2 ?_)
    have b1 : 0 < t - x := by linarith [hx.2]
    have b2 : 0 < t' - x := by linarith [hx.2]
    refine sqrt_lt_sqrt (div_nonneg t0.le b1.le) ?_
    rw [div_lt_div_iff₀ b1 b2]; nlinarith [mul_pos (neg_pos.2 hx.2) (sub_pos.2 tt)]
  have r := R ⟨le_rfl, s0.le⟩ ⟨s0.le, le_rfl⟩ s0
  have q := Q ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (-1 : ℝ) < 0)
  simp only [gP_end, sub_zero] at r q
  have i0 : (0 : ℝ) ∈ Icc (-1) s := ⟨by norm_num, s0.le⟩
  have i1 : (-1 : ℝ) ∈ Icc (-1) s := ⟨le_rfl, by linarith⟩
  have i2 : s ∈ Icc (-1) s := ⟨by linarith, le_rfl⟩
  have A := gP_anti s0 st t1' i0 i2 s0
  have A' := gP_anti s0 st' t1 i0 i2 s0
  have B := gP_anti s0 st t1' i1 i0 (by norm_num)
  have B' := gP_anti s0 st' t1 i1 i0 (by norm_num)
  rw [gP_end] at A A'
  rw [gG, gG, div_lt_div_iff₀ (A'.trans B') (A.trans B)]
  nlinarith [mul_pos A' (sub_pos.2 B), mul_pos A (sub_pos.2 B')]

theorem tq_mem {a w : ℝ} (ha : 0 < a) (hw : 0 < w) : 0 < tq a w ∧ tq a w < 1 := by
  have h : 0 < a ^ 2 + w ^ 2 := by positivity
  refine ⟨by unfold tq; positivity, ?_⟩
  rw [tq, div_lt_one (sqrt_pos.2 h)]
  exact lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hw])

theorem tq_mono {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) : tq a w < tq b w := by
  have hb := ha.trans hab
  have h1 : 0 < a ^ 2 + w ^ 2 := by positivity
  have h2 : 0 < b ^ 2 + w ^ 2 := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 (tq_mem hb hw).1.le ?_
  rw [tq, tq, div_pow, div_pow, sq_sqrt h1.le, sq_sqrt h2.le, div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos (sq_pos_of_pos hw) (show 0 < b ^ 2 - a ^ 2 by nlinarith)]

theorem limGamma_eq {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    limGamma a b w = gG (tq a w) (tq b w) := by
  have t1 := tq_mem ha hw
  have t2 := tq_mem (ha.trans hab) hw
  have t3 := tq_mono ha hab hw
  have : 0 < √(tq b w / (1 + tq b w)) := by have := t2.1; positivity
  rw [gG, gP_start t1.1 t3, gP, mul_div_mul_left _ _ this.ne', limGamma]
  simp only [limLam, gL, gY, sub_zero]

/-- `0 < γ < 1`. -/
theorem limGamma_lt {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    0 < limGamma a b w ∧ limGamma a b w < 1 := by
  rw [limGamma_eq ha hab hw]
  exact gG_mem (tq_mem ha hw).1 (tq_mono ha hab hw) (tq_mem (ha.trans hab) hw).2

/-- **Theorem 14 (iv), first half.** `γ` decreases strictly in `b`. -/
theorem limGamma_anti {a b b' w : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < b') (hw : 0 < w) :
    limGamma a b' w < limGamma a b w := by
  rw [limGamma_eq ha hab hw, limGamma_eq ha (hab.trans hb) hw]
  exact gG_anti (tq_mem ha hw).1 (tq_mono ha hab hw) (tq_mono (ha.trans hab) hb hw)
    (tq_mem (ha.trans (hab.trans hb)) hw).2
end RheoOED
