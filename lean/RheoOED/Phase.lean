import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Polynomial Finset Real
namespace RheoOED

/-- `arcosh x = log (x + √(x² - 1))`. -/
noncomputable def arcosh (x : ℝ) : ℝ := Real.log (x + √(x ^ 2 - 1))

theorem cosh_arcosh {x : ℝ} (hx : 1 ≤ x) : cosh (arcosh x) = x := by
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have h2 : 0 < x + √(x ^ 2 - 1) := by have := sqrt_nonneg (x ^ 2 - 1); linarith
  have h3 := sq_sqrt h1
  rw [arcosh, cosh_eq, Real.exp_neg, Real.exp_log h2]
  field_simp
  nlinarith

theorem arcosh_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arcosh x :=
  Real.log_nonneg (by have := sqrt_nonneg (x ^ 2 - 1); linarith)

/-- The function `h` of the paper, equation (2). -/
noncomputable def h (a b w : ℝ) : ℝ :=
  arcosh ((a * √(b ^ 2 + w ^ 2) + b * √(a ^ 2 + w ^ 2)) / ((b - a) * w))

/-- The linear form `L` with `L² + k² (r-a)(b-r) = r² + w²`. -/
noncomputable def lin (a b w r : ℝ) : ℝ :=
  (√(a ^ 2 + w ^ 2) * (b - r) - √(b ^ 2 + w ^ 2) * (r - a)) / (b - a)

noncomputable def kap (a b w : ℝ) : ℝ :=
  √((√(a ^ 2 + w ^ 2) + √(b ^ 2 + w ^ 2)) ^ 2 - (b - a) ^ 2) / (b - a)

variable {a b w : ℝ}

theorem kap_arg (ha : 0 < a) : 
    0 ≤ (√(a ^ 2 + w ^ 2) + √(b ^ 2 + w ^ 2)) ^ 2 - (b - a) ^ 2 := by
  have h1 := sq_sqrt (show 0 ≤ a ^ 2 + w ^ 2 by positivity)
  have h2 := sq_sqrt (show 0 ≤ b ^ 2 + w ^ 2 by positivity)
  have h3 : |a| ≤ √(a ^ 2 + w ^ 2) := abs_le_sqrt (by nlinarith)
  have h4 : |b| ≤ √(b ^ 2 + w ^ 2) := abs_le_sqrt (by nlinarith)
  have : |b - a| ≤ √(a ^ 2 + w ^ 2) + √(b ^ 2 + w ^ 2) := by
    have := abs_sub b a; linarith
  have := sq_le_sq' (by have := abs_nonneg (b-a); linarith) this
  rw [sq_abs] at this; linarith

theorem lin_sq (ha : 0 < a) (hab : a < b) (r : ℝ) :
    lin a b w r ^ 2 + kap a b w ^ 2 * ((r - a) * (b - r)) = r ^ 2 + w ^ 2 := by
  have h1 := sq_sqrt (show 0 ≤ a ^ 2 + w ^ 2 by positivity)
  have h2 := sq_sqrt (show 0 ≤ b ^ 2 + w ^ 2 by positivity)
  have h3 : b - a ≠ 0 := by linarith
  rw [lin, kap, div_pow, div_pow, sq_sqrt (kap_arg ha)]
  field_simp
  set A := √(a ^ 2 + w ^ 2)
  set B := √(b ^ 2 + w ^ 2)
  linear_combination ((b - r) ^ 2 + (r - a) * (b - r)) * h1 + ((r - a) ^ 2 + (r - a) * (b - r)) * h2

theorem kap_nonneg (hab : a < b) : 0 ≤ kap a b w :=
  div_nonneg (sqrt_nonneg _) (by linarith)

theorem arg_ge_one (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    1 ≤ (a * √(b ^ 2 + w ^ 2) + b * √(a ^ 2 + w ^ 2)) / ((b - a) * w) := by
  rw [le_div_iff₀ (by have : 0 < b - a := by linarith
                      positivity)]
  have h1 : w ≤ √(a ^ 2 + w ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have h2 : w ≤ √(b ^ 2 + w ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  nlinarith

theorem lin_zero (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    lin a b w 0 = w * cosh (h a b w) := by
  rw [h, cosh_arcosh (arg_ge_one ha hab hw), lin]
  have : b - a ≠ 0 := by linarith
  field_simp; ring

theorem kap_sinh (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    √(a * b) * kap a b w = w * sinh (h a b w) := by
  have h0 : 0 ≤ sinh (h a b w) := Real.sinh_nonneg_iff.mpr (arcosh_nonneg (arg_ge_one ha hab hw))
  have hb : 0 < b := ha.trans hab
  refine (pow_left_inj₀ (mul_nonneg (sqrt_nonneg _) (kap_nonneg hab)) (by positivity) two_ne_zero).mp ?_
  have e := lin_sq (w := w) ha hab 0
  rw [lin_zero ha hab hw] at e
  have c := cosh_sq (h a b w)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  rw [mul_pow, c] at e
  linarith

/-- Phase of one frequency. -/
noncomputable def ph (a b w r : ℝ) : ℝ := Real.arccos (lin a b w r / √(r ^ 2 + w ^ 2))

theorem ph_cos (ha : 0 < a) (hab : a < b) (hw : 0 < w) {r : ℝ} (h1 : a ≤ r) (h2 : r ≤ b) :
    √(r ^ 2 + w ^ 2) * Real.cos (ph a b w r) = lin a b w r ∧
    √(r ^ 2 + w ^ 2) * Real.sin (ph a b w r) = kap a b w * √((r - a) * (b - r)) := by
  have hR : 0 < r ^ 2 + w ^ 2 := by positivity
  have hs : 0 < √(r ^ 2 + w ^ 2) := sqrt_pos.mpr hR
  have hD : 0 ≤ (r - a) * (b - r) := mul_nonneg (by linarith) (by linarith)
  have e := lin_sq (w := w) ha hab r
  have q : (lin a b w r / √(r ^ 2 + w ^ 2)) ^ 2 ≤ 1 := by
    rw [div_pow, sq_sqrt hR.le, div_le_one hR]
    nlinarith [mul_nonneg (sq_nonneg (kap a b w)) hD]
  obtain ⟨q1, q2⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp q)
  constructor
  · rw [ph, Real.cos_arccos q1 q2]; field_simp
  · rw [ph, Real.sin_arccos]
    refine (pow_left_inj₀ (by positivity) (mul_nonneg (kap_nonneg hab) (sqrt_nonneg _)) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, sq_sqrt hR.le, sq_sqrt (by linarith), sq_sqrt hD, div_pow, sq_sqrt hR.le]
    field_simp; linarith

theorem ph_a (hab : a < b) (hw : 0 < w) : ph a b w a = 0 := by
  have : 0 < √(a ^ 2 + w ^ 2) := by positivity
  have h3 : b - a ≠ 0 := by linarith
  rw [ph, lin, Real.arccos_eq_zero]; apply le_of_eq; field_simp

theorem ph_b (hab : a < b) (hw : 0 < w) : ph a b w b = π := by
  have : 0 < √(b ^ 2 + w ^ 2) := by positivity
  have h3 : b - a ≠ 0 := by linarith
  rw [ph, lin, Real.arccos_eq_pi]; apply le_of_eq; field_simp; ring

theorem ph_cont (hw : 0 < w) : Continuous (ph a b w) := by
  unfold ph lin
  refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun r => ?_)
  positivity

/-! ### Adding phases -/

variable {ι : Type*} [DecidableEq ι]

theorem lin_poly (a b w : ℝ) : ∃ L : ℝ[X], L.natDegree ≤ 1 ∧ ∀ r, L.eval r = lin a b w r := by
  refine ⟨C ((√(a ^ 2 + w ^ 2) * b + √(b ^ 2 + w ^ 2) * a) / (b - a)) -
    C ((√(a ^ 2 + w ^ 2) + √(b ^ 2 + w ^ 2)) / (b - a)) * X, by compute_degree, fun r => ?_⟩
  simp [lin]; ring

theorem exists_PQ (ha : 0 < a) (hab : a < b) (s : Finset ι) (ω : ι → ℝ) (hω : ∀ j ∈ s, 0 < ω j) :
    ∃ P Q : ℝ[X], P.natDegree ≤ s.card ∧ (Q = 0 ∨ Q.natDegree + 1 ≤ s.card) ∧
      (∀ r, a ≤ r → r ≤ b →
        P.eval r = (∏ j ∈ s, √(r ^ 2 + ω j ^ 2)) * Real.cos (∑ j ∈ s, ph a b (ω j) r) ∧
        √((r - a) * (b - r)) * Q.eval r =
          (∏ j ∈ s, √(r ^ 2 + ω j ^ 2)) * Real.sin (∑ j ∈ s, ph a b (ω j) r)) ∧
      P.eval 0 = (∏ j ∈ s, ω j) * Real.cosh (∑ j ∈ s, h a b (ω j)) ∧
      √(a * b) * Q.eval 0 = (∏ j ∈ s, ω j) * Real.sinh (∑ j ∈ s, h a b (ω j)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp, by simp, by simp, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, dP, dQ, hr, h0, h0'⟩ := ih fun j hj => hω j (mem_insert_of_mem hj)
    have hw : 0 < ω i := hω i (mem_insert_self _ _)
    obtain ⟨L, dL, hL⟩ := lin_poly a b (ω i)
    set k := kap a b (ω i) with hk
    refine ⟨P * L - C k * (Q * ((X - C a) * (C b - X))), Q * L + C k * P, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hi]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      rcases dQ with rfl | dQ
      · simp
      · refine natDegree_mul_le.trans ?_
        have : ((X - C a) * (C b - X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
        omega
    · right
      rw [card_insert_of_notMem hi]
      refine Nat.succ_le_succ ((natDegree_add_le _ _).trans (max_le ?_ ?_))
      · rcases dQ with rfl | dQ
        · simp
        · exact natDegree_mul_le.trans (by omega)
      · exact (natDegree_C_mul_le _ _).trans dP
    · intro r h1 h2
      obtain ⟨e1, e2⟩ := hr r h1 h2
      obtain ⟨c1, c2⟩ := ph_cos ha hab hw h1 h2
      have hD : √((r - a) * (b - r)) ^ 2 = (r - a) * (b - r) :=
        sq_sqrt (mul_nonneg (by linarith) (by linarith))
      rw [prod_insert hi, sum_insert hi, Real.cos_add, Real.sin_add]
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hL, ← c1]
      constructor
      · rw [e1]
        linear_combination (-(k * Q.eval r)) * hD.symm - √((r - a) * (b - r)) * k * e2 -
          (∏ j ∈ s, √(r ^ 2 + ω j ^ 2)) * Real.sin (∑ j ∈ s, ph a b (ω j) r) * -c2
      · rw [e1]
        linear_combination √(r ^ 2 + ω i ^ 2) * Real.cos (ph a b (ω i) r) * e2 -
          (∏ j ∈ s, √(r ^ 2 + ω j ^ 2)) * Real.cos (∑ j ∈ s, ph a b (ω j) r) * c2
    · have c1 := lin_zero ha hab hw
      have c2 := kap_sinh ha hab hw
      have hb : 0 < b := ha.trans hab
      have hD : √(a * b) ^ 2 = a * b := sq_sqrt (by positivity)
      rw [prod_insert hi, sum_insert hi, Real.cosh_add]
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hL, c1, h0]
      linear_combination (-(k * Q.eval 0)) * hD + √(a * b) * k * h0' +
          (∏ j ∈ s, ω j) * Real.sinh (∑ j ∈ s, h a b (ω j)) * c2
    · have c1 := lin_zero ha hab hw
      have c2 := kap_sinh ha hab hw
      rw [prod_insert hi, sum_insert hi, Real.sinh_add]
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hL, c1, h0]
      linear_combination ω i * Real.cosh (h a b (ω i)) * h0' +
          (∏ j ∈ s, ω j) * Real.cosh (∑ j ∈ s, h a b (ω j)) * c2

/-- The extremal function: `Ψ = P²/∏(r²+ω²)` is `cos²` of the total phase on `[a,b]` and
`cosh²` of the total `h` at `0`. -/
theorem exists_extremal (ha : 0 < a) (hab : a < b) (s : Finset ι) (ω : ι → ℝ)
    (hω : ∀ j ∈ s, 0 < ω j) : ∃ p : ℝ[X], p.natDegree ≤ 2 * s.card ∧
      (∀ r, a ≤ r → r ≤ b → p.eval r / ∏ j ∈ s, (r ^ 2 + ω j ^ 2) =
        Real.cos (∑ j ∈ s, ph a b (ω j) r) ^ 2) ∧
      p.eval 0 / ∏ j ∈ s, ((0 : ℝ) ^ 2 + ω j ^ 2) = Real.cosh (∑ j ∈ s, h a b (ω j)) ^ 2 := by
  obtain ⟨P, Q, dP, -, hr, h0, -⟩ := exists_PQ ha hab s ω hω
  refine ⟨P ^ 2, natDegree_pow_le.trans (by omega), fun r h1 h2 => ?_, ?_⟩
  · have hp : 0 < ∏ j ∈ s, (r ^ 2 + ω j ^ 2) :=
      prod_pos fun j hj => by have := hω j hj; positivity
    rw [eval_pow, (hr r h1 h2).1, mul_pow, ← prod_pow,
      prod_congr rfl fun j _ => sq_sqrt (show 0 ≤ r ^ 2 + ω j ^ 2 by positivity)]
    field_simp
  · have hp : 0 < ∏ j ∈ s, (ω j ^ 2) := prod_pos fun j hj => by have := hω j hj; positivity
    rw [eval_pow, h0, mul_pow, ← prod_pow]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    field_simp

/-- Equally spaced phase levels are attained at increasing points. -/
theorem exists_nodes {a b c : ℝ} (hc : 0 < c) (hab : a ≤ b) (F : ℝ → ℝ) (hF : Continuous F) (N : ℕ)
    (Fa : F a = 0) (Fb : F b = N * c) : ∃ y : ℕ → ℝ,
      (∀ k ≤ N, a ≤ y k ∧ y k ≤ b ∧ F (y k) = k * c) ∧ ∀ k < N, y k < y (k + 1) := by
  have key : ∀ m ≤ N, ∃ y : ℕ → ℝ,
      (∀ k ≤ m, a ≤ y k ∧ y k ≤ b ∧ F (y k) = k * c) ∧ ∀ k < m, y k < y (k + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => a, fun k hk => ?_, fun k hk => by omega⟩
      obtain rfl : k = 0 := by omega
      simp [Fa, hab]
    | succ m ih =>
      intro hm
      obtain ⟨y, h1, h2⟩ := ih (by omega)
      obtain ⟨m1, m2, m3⟩ := h1 m le_rfl
      have hNm : ((m : ℝ) + 1) * c ≤ N * c := by
        have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm
        push_cast at this; nlinarith
      obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Icc m2 hF.continuousOn
        (show ((m : ℝ) + 1) * c ∈ Set.Icc (F (y m)) (F b) by
          rw [m3, Fb]; exact ⟨by nlinarith, hNm⟩)
      have z4 : y m < z := lt_of_le_of_ne z1 fun e => by rw [← e, m3] at z3; nlinarith
      refine ⟨Function.update y (m + 1) z, fun k hk => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (m + 1) with q | q
        · rw [Function.update_of_ne (by omega)]; exact h1 k (by omega)
        · obtain rfl : k = m + 1 := by omega
          rw [Function.update_self]; exact ⟨m1.trans z1, z2, by rw [z3]; push_cast; ring⟩
      · rw [Function.update_of_ne (by omega)]
        rcases Nat.lt_or_ge k m with q | q
        · rw [Function.update_of_ne (by omega)]; exact h2 k q
        · obtain rfl : k = m := by omega
          rw [Function.update_self]; exact z4
  exact key N le_rfl

end RheoOED
