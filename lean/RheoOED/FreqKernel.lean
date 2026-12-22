import Mathlib
/-!
# The complex reading at one frequency and its derivatives

A mode of rate `x` read at the frequency `z` gives `iz/(x+iz)`. Its derivatives in `z` at `w`, up to order
`n`, together with the constants, are exactly the functions `q(x)/(x²+w²)^{n+1}` with `deg q ≤ 2n+2`.
-/
open Polynomial Finset
namespace RheoOED

/-- The `l`-th derivative in `z` of `iz/(x+iz)`. -/
noncomputable def kc (x : ℝ) (l : ℕ) (z : ℝ) : ℂ :=
  (if l = 0 then 1 else 0) - x * (-Complex.I) ^ l * l.factorial / (x + Complex.I * z) ^ (l + 1)

theorem kc_den (x : ℝ) {z : ℝ} (hz : 0 < z) : (x : ℂ) + Complex.I * z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; exact hz.ne' this

theorem kc_deriv (x : ℝ) (l : ℕ) {z : ℝ} (hz : 0 < z) : HasDerivAt (kc x l) (kc x (l + 1) z) z := by
  have d := kc_den x hz
  have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) + Complex.I * z) Complex.I z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul Complex.I).const_add (x : ℂ)
  have h2 := ((h1.pow (l + 1)).inv (pow_ne_zero _ d)).const_mul ((x : ℂ) * (-Complex.I) ^ l * l.factorial)
  have h3 := (h2.const_sub (if l = 0 then (1 : ℂ) else 0)).comp_ofReal
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [kc, if_neg (Nat.succ_ne_zero l), Nat.factorial_succ]
    push_cast [Nat.add_sub_cancel]
    field_simp; ring
  · exact Filter.Eventually.of_forall fun z => by simp [kc, div_eq_mul_inv]

theorem kc_zero (x : ℝ) {z : ℝ} (hz : 0 < z) :
    (kc x 0 z).re = z ^ 2 / (x ^ 2 + z ^ 2) ∧ (kc x 0 z).im = z * x / (x ^ 2 + z ^ 2) := by
  have d := kc_den x hz
  have D : 0 < x ^ 2 + z ^ 2 := by positivity
  have DC : (x : ℂ) ^ 2 + (z : ℂ) ^ 2 ≠ 0 := by exact_mod_cast D.ne'
  have : kc x 0 z = ((z ^ 2 / (x ^ 2 + z ^ 2) : ℝ) : ℂ) + ((z * x / (x ^ 2 + z ^ 2) : ℝ) : ℂ) * Complex.I := by
    simp only [kc, if_true, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, sub_eq_iff_eq_add, div_add_div _ _ DC d, eq_div_iff (mul_ne_zero DC d)]
    linear_combination (-(z : ℂ) ^ 2 * x) * Complex.I_sq
  rw [this]
  constructor
  · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- Real and imaginary part of a power of `X - iw`. -/
theorem exists_UV (w : ℝ) (k : ℕ) : ∃ U V : ℝ[X], U.natDegree ≤ k ∧ V.natDegree ≤ k ∧
    U.map Complex.ofRealHom + C Complex.I * V.map Complex.ofRealHom = (X - C (Complex.I * w)) ^ k ∧
    U.map Complex.ofRealHom - C Complex.I * V.map Complex.ofRealHom = (X + C (Complex.I * w)) ^ k := by
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨U, V, dU, dV, e1, e2⟩ := ih
    have I2 : (C Complex.I * C Complex.I : ℂ[X]) = -1 := by rw [← C_mul, Complex.I_mul_I]; simp
    refine ⟨U * X + C w * V, V * X - C w * U, ?_, ?_, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp [dU]))
        ((natDegree_C_mul_le _ _).trans (by omega)))
    · exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simp [dV]))
        ((natDegree_C_mul_le _ _).trans (by omega)))
    · rw [pow_succ, ← e1]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, C_mul,
        Complex.ofRealHom_eq_coe]
      linear_combination (C (w : ℂ) * V.map Complex.ofRealHom) * I2
    · rw [pow_succ, ← e2]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, C_mul,
        Complex.ofRealHom_eq_coe]
      linear_combination (C (w : ℂ) * V.map Complex.ofRealHom) * I2

theorem eval_ofReal (p : ℝ[X]) (x : ℝ) : (p.map Complex.ofRealHom).eval (x : ℂ) = (p.eval x : ℝ) := by
  rw [eval_map]; exact eval₂_at_apply Complex.ofRealHom x

/-- Each derivative is a polynomial over a power of `x²+w²`; its numerator is known at `-iw`. -/
theorem re_poly {w : ℝ} (hw : 0 < w) (l : ℕ) (μ : ℂ) : ∃ R : ℝ[X], R.natDegree ≤ 2 * (l + 1) ∧
    (∀ x : ℝ, (μ * (kc x l w / l.factorial)).re = R.eval x / (x ^ 2 + w ^ 2) ^ (l + 1)) ∧
    (R.map Complex.ofRealHom).eval (-(Complex.I * w)) =
      μ * (-Complex.I) ^ l * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (l + 1) / 2 := by
  obtain ⟨U, V, dU, dV, e1, e2⟩ := exists_UV w (l + 1)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ * (-Complex.I) ^ l := ⟨_, rfl⟩
  have νe : (ν.re : ℂ) + ν.im * Complex.I = ν := Complex.re_add_im ν
  refine ⟨C (if l = 0 then μ.re else 0) * (X ^ 2 + C (w ^ 2)) - X * (C ν.re * U - C ν.im * V), ?_, fun x => ?_, ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_) ?_)
    · have : (X ^ 2 + C (w ^ 2) : ℝ[X]).natDegree ≤ 2 := by compute_degree
      omega
    · refine natDegree_mul_le.trans ?_
      have : (C ν.re * U - C ν.im * V : ℝ[X]).natDegree ≤ l + 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans dU) ((natDegree_C_mul_le _ _).trans dV))
      simp only [natDegree_X]; omega
  · have D : 0 < x ^ 2 + w ^ 2 := by positivity
    have DC : ((x : ℂ) ^ 2 + (w : ℂ) ^ 2) ≠ 0 := by exact_mod_cast D.ne'
    have d := kc_den x hw
    have f0 : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
    have ex := congrArg (Polynomial.eval (x : ℂ)) e1
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_ofReal] at ex
    have pr : ((x : ℂ) + Complex.I * w) * (x - Complex.I * w) = (x : ℂ) ^ 2 + (w : ℂ) ^ 2 := by
      linear_combination (-(w : ℂ) ^ 2) * Complex.I_sq
    have inv : 1 / ((x : ℂ) + Complex.I * w) ^ (l + 1) =
        ((U.eval x : ℝ) + Complex.I * (V.eval x : ℝ)) / ((x ^ 2 + w ^ 2 : ℝ) ^ (l + 1) : ℝ) := by
      rw [ex]; push_cast
      rw [div_eq_div_iff (pow_ne_zero _ d) (pow_ne_zero _ DC), one_mul, ← mul_pow, mul_comm, ← mul_comm, ← pr]
      ring
    have main : μ * (kc x l w / l.factorial) = μ * (if l = 0 then 1 else 0) -
        x * ν * (((U.eval x : ℝ) + Complex.I * (V.eval x : ℝ)) / ((x ^ 2 + w ^ 2 : ℝ) ^ (l + 1) : ℝ)) := by
      rw [← inv, kc, hν]
      by_cases hl : l = 0
      · subst hl; simp; ring
      · simp only [if_neg hl]; field_simp; ring
    have main2 : μ * (kc x l w / l.factorial) = μ * ((if l = 0 then 1 else 0 : ℝ) : ℂ) -
        ((x / (x ^ 2 + w ^ 2) ^ (l + 1) : ℝ) : ℂ) *
          (((ν.re * U.eval x - ν.im * V.eval x : ℝ) : ℂ) + ((ν.re * V.eval x + ν.im * U.eval x : ℝ) : ℂ) * Complex.I) := by
      rw [main]
      have : ((if l = 0 then 1 else 0 : ℝ) : ℂ) = (if l = 0 then 1 else 0 : ℂ) := by split_ifs <;> simp
      rw [this]
      nth_rewrite 1 [← νe]
      push_cast
      linear_combination (-(x : ℂ) * ν.im * ((V.eval x : ℝ) : ℂ) / ((x : ℂ) ^ 2 + (w : ℂ) ^ 2) ^ (l + 1)) * Complex.I_sq
    rw [main2, Complex.sub_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
      eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X]
    by_cases hl : l = 0
    · subst hl; simp only [if_true]; field_simp
    · simp only [if_neg hl]; field_simp
  · have a1 := congrArg (Polynomial.eval (-(Complex.I * w))) e1
    have a2 := congrArg (Polynomial.eval (-(Complex.I * w))) e2
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, neg_add_cancel,
      zero_pow (Nat.succ_ne_zero l)] at a1 a2
    have z : (-(Complex.I * w)) ^ 2 + (w : ℂ) ^ 2 = 0 := by linear_combination ((w : ℂ) ^ 2) * Complex.I_sq
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Complex.ofRealHom_eq_coe, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, Complex.ofReal_pow, z, mul_zero,
      zero_sub]
    rw [← hν]
    generalize (U.map Complex.ofRealHom).eval (-(Complex.I * w)) = u at *
    generalize (V.map Complex.ofRealHom).eval (-(Complex.I * w)) = v at *
    have e3 : (-(2 * Complex.I * w)) ^ (l + 1) = 2 * u := by
      rw [show -(2 * Complex.I * (w : ℂ)) = -(Complex.I * w) - Complex.I * w by ring, ← a1]
      linear_combination -a2
    have e4 : v = -Complex.I * u := by linear_combination (Complex.I) * a2 + v * Complex.I_sq
    rw [e3, e4]
    nth_rewrite 3 [← νe]
    ring

theorem div_quad {w : ℝ} (hw : 0 < w) {p : ℝ[X]} (h : (p.map Complex.ofRealHom).eval (-(Complex.I * w)) = 0) :
    ∃ q : ℝ[X], p = (X ^ 2 + C (w ^ 2)) * q ∧ q.natDegree = p.natDegree - 2 := by
  have mon : (X ^ 2 + C (w ^ 2) : ℝ[X]).Monic := monic_X_pow_add_C _ two_ne_zero
  have dg : (X ^ 2 + C (w ^ 2) : ℝ[X]).natDegree = 2 := natDegree_X_pow_add_C
  refine ⟨p /ₘ (X ^ 2 + C (w ^ 2)), ?_, by rw [natDegree_divByMonic _ mon, dg]⟩
  have e := modByMonic_add_div p mon
  suffices z : p %ₘ (X ^ 2 + C (w ^ 2)) = 0 by rw [z, zero_add] at e; exact e.symm
  have dl : (p %ₘ (X ^ 2 + C (w ^ 2))).natDegree < 2 := by
    have := natDegree_modByMonic_lt p mon fun h => by rw [h] at dg; simp at dg
    rwa [dg] at this
  obtain ⟨u, v, huv⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 dl)
  rw [huv] at e ⊢
  rw [← e] at h
  have z : (-(Complex.I * w)) ^ 2 + (w : ℂ) ^ 2 = 0 := by linear_combination ((w : ℂ) ^ 2) * Complex.I_sq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Complex.ofRealHom_eq_coe,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_pow, z, zero_mul, add_zero] at h
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp at r i
  rcases i with i | i
  · rw [r, i]; simp
  · exact absurd i hw.ne'

/-- Every `q(x)/(x²+w²)^{n+1}` is a combination of the reading and its derivatives; the last coefficient is
given by the value of `q` at `-iw`. -/
theorem jet_rep {w : ℝ} (hw : 0 < w) (n : ℕ) : ∀ q : ℝ[X], q.natDegree ≤ 2 * (n + 1) → ∃ (c₀ : ℝ) (κ : ℕ → ℂ),
    (∀ x : ℝ, q.eval x / (x ^ 2 + w ^ 2) ^ (n + 1) =
      c₀ + ∑ l ∈ range (n + 1), (κ l * (kc x l w / l.factorial)).re) ∧
    κ n * (-Complex.I) ^ n * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (n + 1) / 2 =
      (q.map Complex.ofRealHom).eval (-(Complex.I * w)) := by
  have wC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have top : ∀ (n : ℕ) (q : ℝ[X]), q.natDegree ≤ 2 * (n + 1) → ∃ (μ : ℂ) (q₁ : ℝ[X]), q₁.natDegree ≤ 2 * n ∧
      (∀ x : ℝ, q.eval x / (x ^ 2 + w ^ 2) ^ (n + 1) =
        (μ * (kc x n w / n.factorial)).re + q₁.eval x / (x ^ 2 + w ^ 2) ^ n) ∧
      μ * (-Complex.I) ^ n * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (n + 1) / 2 =
        (q.map Complex.ofRealHom).eval (-(Complex.I * w)) := by
    intro n q hq
    have K0 : (-Complex.I) ^ n * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (n + 1) ≠ 0 := by
      have := Complex.I_ne_zero
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 this)) (mul_ne_zero this wC)) (pow_ne_zero _ ?_)
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero this) wC)
    obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, μ * (-Complex.I) ^ n * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (n + 1) / 2 =
        (q.map Complex.ofRealHom).eval (-(Complex.I * w)) := by
      obtain ⟨K, hK⟩ : ∃ K, K = (-Complex.I) ^ n * (Complex.I * w) * (-(2 * Complex.I * w)) ^ (n + 1) := ⟨_, rfl⟩
      rw [← hK] at K0
      refine ⟨2 * (q.map Complex.ofRealHom).eval (-(Complex.I * w)) / K, ?_⟩
      rw [mul_assoc, mul_assoc, ← mul_assoc ((-Complex.I) ^ n), ← hK]; field_simp
    obtain ⟨R, dR, eR, vR⟩ := re_poly hw n μ
    obtain ⟨q₁, e1, d1⟩ := div_quad hw (p := q - R) (by
      rw [Polynomial.map_sub, eval_sub, vR, hμ, sub_self])
    refine ⟨μ, q₁, ?_, fun x => ?_, hμ⟩
    · have := (natDegree_sub_le q R).trans (max_le hq dR)
      omega
    · have D : 0 < x ^ 2 + w ^ 2 := by positivity
      have : q.eval x = R.eval x + (x ^ 2 + w ^ 2) * q₁.eval x := by
        have := congrArg (Polynomial.eval x) e1
        simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C] at this
        linarith
      rw [eR, this, pow_succ (x ^ 2 + w ^ 2) n, add_div, mul_comm (x ^ 2 + w ^ 2) (q₁.eval x), mul_div_mul_right _ _ D.ne']
  induction n with
  | zero =>
    intro q hq
    obtain ⟨μ, q₁, d1, e1, v1⟩ := top 0 q hq
    refine ⟨q₁.coeff 0, fun _ => μ, fun x => ?_, v1⟩
    rw [e1 x, eq_C_of_natDegree_le_zero (p := q₁) (by omega)]
    simp; ring
  | succ n ih =>
    intro q hq
    obtain ⟨μ, q₁, d1, e1, v1⟩ := top (n + 1) q hq
    obtain ⟨c₀, κ, e2, -⟩ := ih q₁ d1
    refine ⟨c₀, Function.update κ (n + 1) μ, fun x => ?_, by rw [Function.update_self]; exact v1⟩
    rw [e1 x, e2 x, sum_range_succ _ (n + 1), Function.update_self]
    have : ∑ l ∈ range (n + 1), (Function.update κ (n + 1) μ l * (kc x l w / l.factorial)).re =
        ∑ l ∈ range (n + 1), (κ l * (kc x l w / l.factorial)).re := sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (by have := mem_range.1 hl; omega)]
    rw [this]; ring
end RheoOED
