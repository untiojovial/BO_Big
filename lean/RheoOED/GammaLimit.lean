import RheoOED.Geometry
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
/-!
# Theorem 13 (iv): the limit `b → ∞`
-/
open Real Set Filter Topology
namespace RheoOED

theorem ellF_bounds {l φ : ℝ} (h0 : 0 ≤ l) (hl : l < 1) (hφ : 0 ≤ φ) :
    φ ≤ ellF φ l ∧ ellF φ l ≤ φ / √(1 - l) := by
  have q : 0 < 1 - l := by linarith
  have ic := (ell_cont hl h0).intervalIntegrable (μ := MeasureTheory.volume) 0 φ
  have low : ∀ θ : ℝ, 1 ≤ 1 / √(1 - l * sin θ ^ 2) := fun θ => by
    have p := ell_pos hl h0 θ
    rw [le_div_iff₀ (sqrt_pos.2 p), one_mul, sqrt_le_left one_pos.le, one_pow]
    nlinarith [mul_nonneg h0 (sq_nonneg (sin θ))]
  have up : ∀ θ : ℝ, 1 / √(1 - l * sin θ ^ 2) ≤ 1 / √(1 - l) := fun θ => by
    refine one_div_le_one_div_of_le (sqrt_pos.2 q) (sqrt_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) h0]
  constructor
  · have := intervalIntegral.integral_mono_on hφ (intervalIntegrable_const (c := (1 : ℝ))) ic
      fun θ _ => low θ
    simpa [ellF] using this
  · have := intervalIntegral.integral_mono_on hφ ic (intervalIntegrable_const (c := 1 / √(1 - l)))
      fun θ _ => up θ
    refine this.trans (le_of_eq ?_)
    simp [div_eq_mul_inv]

/-- The limit exponent. -/
noncomputable def limGammaInf (a w : ℝ) : ℝ := 2 / π * arccos (tan (arctan (w / a) / 2))

theorem gammaInf_eq {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    limGammaInf a w = 2 / π * arcsin √(2 * tq a w / (1 + tq a w)) := by
  have hr : 0 < a ^ 2 + w ^ 2 := by positivity
  have r0 := sqrt_pos.2 hr
  have t0 : 0 < tq a w := by unfold tq; positivity
  have x0 : 0 < arctan (w / a) := by
    rw [← arctan_zero]; exact arctan_strictMono (by positivity)
  have x1 := arctan_lt_pi_div_two (w / a)
  have ct : cos (arctan (w / a)) = tq a w := by
    rw [cos_arctan, tq, div_eq_div_iff (by positivity) r0.ne', one_mul]
    have : a ^ 2 + w ^ 2 = a ^ 2 * (1 + (w / a) ^ 2) := by field_simp
    rw [this, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  set x := arctan (w / a)
  have c0 : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have dbl : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have T0 : 0 < tan (x / 2) := by rw [tan_eq_sin_div_cos]; positivity
  have T2 : tan (x / 2) ^ 2 = (1 - tq a w) / (1 + tq a w) := by
    rw [tan_eq_sin_div_cos, div_pow, sin_sq, ← ct, dbl, div_eq_div_iff (by positivity) (by
      have : (0 : ℝ) < cos (x / 2) ^ 2 := by positivity
      linarith)]; ring
  have T1 : tan (x / 2) ≤ 1 := by
    refine (sq_le_one_iff₀ T0.le).1 ?_
    rw [T2, div_le_one (by linarith)]; linarith
  rw [limGammaInf, arccos_eq_arcsin T0.le, T2]
  congr 3
  have : 1 + tq a w ≠ 0 := by linarith
  field_simp; ring

theorem tq_lim (w : ℝ) : Tendsto (fun b => tq b w) atTop (𝓝 1) := by
  have h1 : Tendsto (fun b : ℝ => (w / b) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := w)).div_atTop tendsto_id
    simpa using this.pow 2
  have h2 : Tendsto (fun b : ℝ => 1 / √(1 + (w / b) ^ 2)) atTop (𝓝 1) := by
    have := ((h1.const_add 1).sqrt).inv₀ (by simp)
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [tq, div_eq_div_iff (by positivity) (by positivity), one_mul]
  have : b ^ 2 + w ^ 2 = b ^ 2 * (1 + (w / b) ^ 2) := by field_simp
  rw [this, sqrt_mul (sq_nonneg b), sqrt_sq hb.le]

/-- **Theorem 13 (iv), second half.** `γ → γ_∞` as `b → ∞`. -/
theorem limGamma_tendsto {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    Tendsto (fun b => limGamma a b w) atTop (𝓝 (limGammaInf a w)) := by
  have T := tq_lim w
  have t0 : 0 < tq a w := by unfold tq; positivity
  have t1 : tq a w < 1 := by
    rw [tq, div_lt_one (by positivity)]; exact lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hw])
  set s := tq a w
  have Lam : Tendsto (fun b => limLam a b w) atTop (𝓝 0) := by
    have n : Tendsto (fun b => (1 + s) * (1 - tq b w)) atTop (𝓝 ((1 + s) * (1 - 1))) :=
      (T.const_sub 1).const_mul _
    have d : Tendsto (fun b => (1 - s) * (1 + tq b w)) atTop (𝓝 ((1 - s) * (1 + 1))) :=
      (T.const_add 1).const_mul _
    have := n.div d (by have : 1 - s ≠ 0 := by linarith
                        positivity)
    simpa [limLam] using this
  have Phi : Tendsto (fun b => arcsin √(s * (1 + tq b w) / (tq b w * (1 + s)))) atTop
      (𝓝 (arcsin √(2 * s / (1 + s)))) := by
    have n : Tendsto (fun b => s * (1 + tq b w)) atTop (𝓝 (s * (1 + 1))) := (T.const_add 1).const_mul _
    have d : Tendsto (fun b => tq b w * (1 + s)) atTop (𝓝 (1 * (1 + s))) := T.mul_const _
    have := n.div d (by rw [one_mul]; linarith)
    have := (continuous_arcsin.tendsto _).comp this.sqrt
    refine this.congr_dist ?_ |> fun h => by
      have e : s * (1 + 1) / (1 * (1 + s)) = 2 * s / (1 + s) := by ring
      rw [e] at h; exact h
    simp
  have Sq : Tendsto (fun b => √(1 - limLam a b w)) atTop (𝓝 1) := by
    simpa using (Lam.const_sub 1).sqrt
  have lo := (Phi.const_mul (2 / π)).mul Sq
  have hi := (Phi.const_mul (2 / π)).div Sq one_ne_zero
  rw [mul_one, ← gammaInf_eq ha hw] at lo
  rw [div_one, ← gammaInf_eq ha hw] at hi
  have ev : ∀ᶠ b in atTop, 0 ≤ limLam a b w ∧ limLam a b w < 1 := by
    have e1 : ∀ᶠ b in atTop, limLam a b w < 1 := Lam.eventually (gt_mem_nhds one_pos)
    filter_upwards [e1, eventually_gt_atTop 0] with b h1 hb
    have b0 : 0 < tq b w := by unfold tq; positivity
    have b1 : tq b w < 1 := by
      rw [tq, div_lt_one (by positivity)]; exact lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hw])
    refine ⟨div_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_), h1⟩ <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [ev] with b ⟨l0, l1⟩
    have p0 : 0 ≤ arcsin √(s * (1 + tq b w) / (tq b w * (1 + s))) := arcsin_nonneg.2 (sqrt_nonneg _)
    have F := ellF_bounds l0 l1 p0
    have K := ellK_bounds l1 l0
    have r : 0 < √(1 - limLam a b w) := sqrt_pos.2 (by linarith)
    have K0 := ellK_pos l1 l0
    change _ ≤ ellF _ _ / ellK _
    rw [le_div_iff₀ K0]
    refine le_trans ?_ F.1
    calc _ ≤ 2 / π * arcsin √(s * (1 + tq b w) / (tq b w * (1 + s))) * √(1 - limLam a b w) *
          (π / 2 / √(1 - limLam a b w)) := mul_le_mul_of_nonneg_left K.2 (by positivity)
      _ = _ := by field_simp; ring
  · filter_upwards [ev] with b ⟨l0, l1⟩
    have p0 : 0 ≤ arcsin √(s * (1 + tq b w) / (tq b w * (1 + s))) := arcsin_nonneg.2 (sqrt_nonneg _)
    have F := ellF_bounds l0 l1 p0
    have K := ellK_bounds l1 l0
    have r : 0 < √(1 - limLam a b w) := sqrt_pos.2 (by linarith)
    have K0 := ellK_pos l1 l0
    change ellF _ _ / ellK _ ≤ _
    rw [div_le_iff₀ K0]
    refine F.2.trans ?_
    calc _ = 2 / π * arcsin √(s * (1 + tq b w) / (tq b w * (1 + s))) / √(1 - limLam a b w) *
          (π / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left K.1 (by positivity)

/-- `γ_∞ ~ (2/π) √(2a/w)` as `a → 0`. -/
theorem gammaInf_equiv {w : ℝ} (hw : 0 < w) :
    Tendsto (fun a => limGammaInf a w / (2 / π * √(2 * a / w))) (𝓝[>] 0) (𝓝 1) := by
  have cT : Tendsto (fun a => tq a w) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun a => tq a w) 0 := by
      unfold tq; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have := this.tendsto; simp only [tq, zero_div] at this ⊢
    exact this.mono_left nhdsWithin_le_nhds
  set y : ℝ → ℝ := fun a => √(2 * tq a w / (1 + tq a w)) with hy
  have cy : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have := ((cT.const_mul 2).div (cT.const_add 1) (by norm_num)).sqrt
    simpa using this
  have as : Tendsto (fun x => arcsin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).tendsto_slope_zero
    simp at this
    refine this.congr fun x => ?_
    rw [div_eq_inv_mul]
  have yp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < y a := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have : 0 < tq a w := by unfold tq; positivity
    simp only [hy]; positivity
  have L1 : Tendsto (fun a => arcsin (y a) / y a) (𝓝[>] 0) (𝓝 1) :=
    as.comp (tendsto_nhdsWithin_iff.2 ⟨cy, yp.mono fun a h => h.ne'⟩)
  have L2 : Tendsto (fun a => √(w / √(a ^ 2 + w ^ 2) / (1 + tq a w))) (𝓝[>] 0) (𝓝 1) := by
    have c1 : ContinuousAt (fun a : ℝ => w / √(a ^ 2 + w ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have h1 := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : w / √((0 : ℝ) ^ 2 + w ^ 2) = 1 := by
      rw [zero_pow two_ne_zero, zero_add, sqrt_sq hw.le, div_self hw.ne']
    rw [e] at h1
    have := (h1.div (cT.const_add 1) (by norm_num)).sqrt
    simpa using this
  have := L1.mul L2
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin, yp] with a (ha : 0 < a) hya
  have r0 : 0 < √(a ^ 2 + w ^ 2) := by positivity
  have t0 : 0 < tq a w := by unfold tq; positivity
  have z0 : 0 < √(2 * a / w) := by positivity
  have ye : y a = √(2 * a / w) * √(w / √(a ^ 2 + w ^ 2) / (1 + tq a w)) := by
    rw [← sqrt_mul (by positivity)]
    simp only [hy]; congr 1
    nth_rewrite 1 [tq]
    field_simp
  have u0 : 0 < √(w / √(a ^ 2 + w ^ 2) / (1 + tq a w)) := by positivity
  rw [gammaInf_eq ha hw, mul_div_mul_left _ _ (by positivity : 2 / π ≠ 0)]
  change _ = arcsin (y a) / _
  rw [div_mul_eq_mul_div, div_eq_div_iff hya.ne' z0.ne', ye]; ring
end RheoOED
