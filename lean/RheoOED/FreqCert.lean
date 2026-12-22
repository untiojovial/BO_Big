import RheoOED.FreqKernel
import RheoOED.MergedExtremal
import RheoOED.Weights
import RheoOED.HDeriv
import RheoOED.Universality
import RheoOED.Relaxation
/-!
# The readings `G', G''` satisfy the hypothesis (N) of the universal law
-/
open Polynomial Finset
namespace RheoOED

variable {a b w : ℝ} {m : ℕ}

/-- `G''` (`true`) and `G'` (`false`) of one mode at the frequency `w + z`, with the derivatives in `z`. -/
noncomputable def kg (a b w : ℝ) : Bool → rates a b → ℕ → ℝ → ℝ :=
  fun s x l z => if s then (kc x l (w + z)).im else (kc x l (w + z)).re

theorem kg_cont (hw : 0 < w) {η : ℝ} (s : Bool) (l : ℕ) :
    ContinuousOn (fun p : rates a b × ℝ => kg a b w s p.1 l p.2) (Set.univ ×ˢ Set.Icc 0 η) := by
  have c : ContinuousOn (fun p : rates a b × ℝ => kc p.1 l (w + p.2)) (Set.univ ×ˢ Set.Icc 0 η) := by
    unfold kc
    refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
    exact pow_ne_zero _ (kc_den _ (by linarith [hp.2.1]))
  cases s
  · exact Complex.continuous_re.comp_continuousOn c
  · exact Complex.continuous_im.comp_continuousOn c

theorem kg_deriv (hw : 0 < w) (s : Bool) (x : rates a b) (l : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (kg a b w s x l) (kg a b w s x (l + 1) z) z := by
  have h := (kc_deriv x l (z := w + z) (by linarith)).comp_const_add w z
  cases s
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h)
  · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z h)

/-- Each derivative at the end point is a polynomial of degree `≤ 2m+2` over `(x²+w²)^{m+1}`. -/
theorem kg_poly (hw : 0 < w) (s : Bool) {l : ℕ} (hl : l ≤ m) : ∃ R : ℝ[X], R.natDegree ≤ 2 * (m + 1) ∧
    ∀ x : rates a b, kg a b w s x l 0 = R.eval (x : ℝ) / ((x : ℝ) ^ 2 + w ^ 2) ^ (m + 1) := by
  obtain ⟨R, dR, eR, -⟩ := re_poly hw l (if s then -Complex.I * l.factorial else l.factorial)
  have f0 : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  refine ⟨R * (X ^ 2 + C (w ^ 2)) ^ (m - l), ?_, fun x => ?_⟩
  · have : (X ^ 2 + C (w ^ 2) : ℝ[X]).natDegree ≤ 2 := by compute_degree
    refine natDegree_mul_le.trans ?_
    have := (natDegree_pow_le (p := (X ^ 2 + C (w ^ 2) : ℝ[X])) (n := m - l)).trans (Nat.mul_le_mul_left _ this)
    omega
  · have D : 0 < (x : ℝ) ^ 2 + w ^ 2 := by positivity
    have e : kg a b w s x l 0 = R.eval (x : ℝ) / ((x : ℝ) ^ 2 + w ^ 2) ^ (l + 1) := by
      rw [← eR]
      cases s
      · simp only [kg, add_zero, Bool.false_eq_true, if_false]; congr 1; field_simp
      · simp only [kg, add_zero, if_true]
        rw [show -Complex.I * l.factorial * (kc x l w / l.factorial) = -Complex.I * kc x l w by field_simp; ring]
        simp
    rw [e, show m + 1 = l + 1 + (m - l) by omega, pow_add _ (l + 1) (m - l)]
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
    rw [mul_div_mul_right _ _ (pow_ne_zero _ D.ne')]

theorem kc_part (κ : ℂ) (x : rates a b) (l : ℕ) :
    (κ * (kc x l w / l.factorial)).re =
      -κ.im * (kg a b w true x l 0 / l.factorial) + κ.re * (kg a b w false x l 0 / l.factorial) := by
  have : (kc x l w / l.factorial : ℂ) = kc x l w * ((1 / l.factorial : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.mul_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  simp only [kg, add_zero, if_true, Bool.false_eq_true, if_false]; ring

/-- Coefficients of the limit rule from the complex coefficients. -/
def ruleOf (E : ℝ) (κ : ℕ → ℂ) : Bool → Fin (m + 1) → ℝ := fun s l => if s then -(E * (κ l).im) else E * (κ l).re

theorem limitRule_ruleOf (E c₀ : ℝ) (κ : ℕ → ℂ) (x : rates a b) :
    limitRule (E * c₀) (ruleOf (m := m) E κ) (kg a b w) x =
      E * (c₀ + ∑ l ∈ range (m + 1), (κ l * (kc x l w / l.factorial)).re) := by
  unfold limitRule
  rw [Fintype.sum_bool, mul_add, mul_sum, Finset.sum_range, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [kc_part]; simp only [ruleOf, if_true, Bool.false_eq_true, if_false]; ring

/-- The constant `B` of the law: `(|Re Qⁿ| + |Im Qⁿ|) / (cosh²(n h) wⁿ⁺¹)`. -/
noncomputable def freqB (a b w : ℝ) (n : ℕ) : ℝ :=
  (|(quadConst a b w ^ n).re| + |(quadConst a b w ^ n).im|) / (Real.cosh (n * h a b w) ^ 2 * w ^ (n + 1))

theorem last_coeff (hw : 0 < w) {κ Q : ℂ}
    (h : κ * (-Complex.I) ^ m * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (m + 1) / 2 = 2 ^ m * Q ^ (m + 1)) :
    κ = (((-1) ^ m / w ^ (m + 2) : ℝ) : ℂ) * Q ^ (m + 1) := by
  have wC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e1 : (-Complex.I) ^ m * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (m + 1) / 2 = 2 ^ m * (-1) ^ m * (w : ℂ) ^ (m + 2) := by
    have i1 : (-Complex.I) ^ m * (-Complex.I) ^ m = (-1) ^ m := by
      rw [← mul_pow]; congr 1; linear_combination Complex.I_sq
    rw [show -(2 * Complex.I * (w : ℂ)) = 2 * -Complex.I * w by ring, mul_pow, mul_pow, pow_succ (-Complex.I), pow_succ (2 : ℂ), ← i1]
    linear_combination (-(-Complex.I) ^ m * (-Complex.I) ^ m * 2 ^ m * (w : ℂ) ^ (m + 2)) * Complex.I_sq
  have e2 : κ * (2 ^ m * (-1) ^ m * (w : ℂ) ^ (m + 2)) = 2 ^ m * Q ^ (m + 1) := by rw [← e1, ← h]; ring
  have s : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have t : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ wC)]
  refine mul_left_cancel₀ t ?_
  linear_combination (-1) ^ m * e2 - κ * 2 ^ m * (w : ℂ) ^ (m + 2) * s

theorem noiseB_ruleOf (hw : 0 < w) {κ : ℕ → ℂ}
    (h : κ m * (-Complex.I) ^ m * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (m + 1) / 2 =
      2 ^ m * quadConst a b w ^ (m + 1)) :
    noiseB (ruleOf (m := m) (1 / (2 * Real.cosh ((m + 1 : ℕ) * RheoOED.h a b w) ^ 2)) κ) = freqB a b w (m + 1) := by
  have c := Real.cosh_pos ((m + 1 : ℕ) * RheoOED.h a b w)
  unfold noiseB freqB
  rw [Fintype.sum_bool]
  simp only [ruleOf, if_true, Bool.false_eq_true, if_false, Fin.val_last]
  rw [last_coeff hw h, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  generalize Real.cosh ((m + 1 : ℕ) * RheoOED.h a b w) = C at *
  have s : |(-1 : ℝ) ^ m / w ^ (m + 2)| = 1 / w ^ (m + 2) := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : 0 < w ^ (m + 2))]
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, s, abs_of_pos (by positivity : 0 < 1 / (2 * C ^ 2))]
  field_simp; ring

/-- `2 |Γ|`: the price of random errors. -/
noncomputable def freqC (a b w : ℝ) (n : ℕ) : ℝ := ‖quadConst a b w ^ n‖ / (Real.cosh (n * h a b w) ^ 2 * w ^ (n + 1))

theorem noiseC_ruleOf (hw : 0 < w) {κ : ℕ → ℂ}
    (h : κ m * (-Complex.I) ^ m * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (m + 1) / 2 =
      2 ^ m * quadConst a b w ^ (m + 1)) :
    2 * √(∑ s, ruleOf (m := m) (1 / (2 * Real.cosh ((m + 1 : ℕ) * RheoOED.h a b w) ^ 2)) κ s (Fin.last m) ^ 2) =
      freqC a b w (m + 1) := by
  have c := Real.cosh_pos ((m + 1 : ℕ) * RheoOED.h a b w)
  unfold freqC
  rw [Fintype.sum_bool]
  simp only [ruleOf, if_true, Bool.false_eq_true, if_false, Fin.val_last]
  rw [last_coeff hw h, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  generalize Real.cosh ((m + 1 : ℕ) * RheoOED.h a b w) = C at *
  generalize quadConst a b w ^ (m + 1) = Q
  have s : ((-1 : ℝ) ^ m / w ^ (m + 2)) ^ 2 = (1 / w ^ (m + 2)) ^ 2 := by
    rw [div_pow, div_pow, ← pow_mul, mul_comm m 2, pow_mul]; simp
  have e : (-(1 / (2 * C ^ 2) * ((-1) ^ m / w ^ (m + 2) * Q.im))) ^ 2 + (1 / (2 * C ^ 2) * ((-1) ^ m / w ^ (m + 2) * Q.re)) ^ 2 =
      (1 / (2 * C ^ 2) * (1 / w ^ (m + 2)) * ‖Q‖) ^ 2 := by
    rw [mul_pow _ ‖Q‖, Complex.sq_norm, Complex.normSq_apply]
    linear_combination (1 / (2 * C ^ 2)) ^ 2 * (Q.im ^ 2 + Q.re ^ 2) * s
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp; ring

/-- The points where the limit rule errs most: the zero rate and `2n+1` rates in `[a,b]`. -/
theorem merged_nodes (ha : 0 < a) (hab : a < b) (hw : 0 < w) (m : ℕ) : ∃ r : Fin (2 * (m + 1) + 2) → ℝ, StrictMono r ∧ r 0 = 0 ∧
    ∀ k : Fin (2 * (m + 1) + 1), r k.succ ∈ Set.Icc a b ∧ ph a b w (r k.succ) = k.val * (Real.pi / (2 * (m + 1))) := by
  obtain ⟨y, h1, h2⟩ := exists_nodes (c := Real.pi / (2 * (m + 1))) (by positivity) hab.le (ph a b w) (ph_cont hw) (2 * (m + 1))
    (ph_a hab hw) (by rw [ph_b hab hw]; push_cast; field_simp)
  refine ⟨Fin.cons 0 fun k => y k, ?_, rfl, fun k => ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha.trans_le (h1 0 (by omega)).1
    · have := h2 j.val (by omega)
      simpa [Fin.succ_castSucc] using this
  · obtain ⟨p, q, s⟩ := h1 k.val (by omega)
    simpa using ⟨⟨p, q⟩, s⟩
end RheoOED
