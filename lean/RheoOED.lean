/-
Machine-checked parts of "Can oscillatory rheometry distinguish a solid from a slow liquid?"

1. `readings_equal`, `solid_mass`, ... : two materials with identical readings at 1 and 2 rad/s,
   one keeping 2574/4831 of its stiffness and the other none.
2. `every_estimator_errs` : no estimator based on those readings errs by less than 1287/4831.
3. `three_frequency_bound`, `three_frequency_unique` : the 1 : 2 gap law for n = 3, with uniqueness.
4. `third_kind_identity`, `criticality` : the Chebyshev identity behind the law for every n.

Not formalised: the closed form of the noise-free ambiguity, the exact small-noise formula, and the
passage from the ambiguity to the first-order problem (Theorems 2, 4 and 6 of the paper).
-/
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Chebyshev

namespace RheoOED

/-! ### Two indistinguishable materials -/

/-- Storage reading at frequency `w` of a discrete material given as (rate, weight) pairs. -/
noncomputable def storage (m : List (ℝ × ℝ)) (w : ℝ) : ℝ :=
  (m.map fun p => p.2 * (w ^ 2 / (p.1 ^ 2 + w ^ 2))).sum

/-- Loss reading at frequency `w`. -/
noncomputable def loss (m : List (ℝ × ℝ)) (w : ℝ) : ℝ :=
  (m.map fun p => p.2 * (w * p.1 / (p.1 ^ 2 + w ^ 2))).sum

noncomputable def solid : List (ℝ × ℝ) :=
  [(0, 2574 / 4831), (2 / 5, 4901 / 14493), (4, 1870 / 14493)]

noncomputable def liquid : List (ℝ × ℝ) :=
  [(1 / 10, 81002 / 101451), (3 / 2, 76050 / 574889), (10, 17069 / 246381)]

theorem solid_mass : (solid.map Prod.snd).sum = 1 := by norm_num [solid]
theorem liquid_mass : (liquid.map Prod.snd).sum = 1 := by norm_num [liquid]
theorem solid_pos : ∀ p ∈ solid, 0 < p.2 := by simp [solid]
theorem liquid_pos : ∀ p ∈ liquid, 0 < p.2 := by simp [liquid]
theorem liquid_rates : ∀ p ∈ liquid, 1 / 10 ≤ p.1 ∧ p.1 ≤ 10 := by simp [liquid]; norm_num

theorem readings_equal :
    storage solid 1 = storage liquid 1 ∧ loss solid 1 = loss liquid 1 ∧
    storage solid 2 = storage liquid 2 ∧ loss solid 2 = loss liquid 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [storage, loss, solid, liquid]

/-- Whatever function of the four readings is used to estimate the permanent fraction
(2574/4831 for the solid, 0 for the liquid), one of the two errors is at least 1287/4831. -/
theorem every_estimator_errs (E : ℝ → ℝ → ℝ → ℝ → ℝ) :
    1287 / 4831 ≤ max
      |E (storage solid 1) (loss solid 1) (storage solid 2) (loss solid 2) - 2574 / 4831|
      |E (storage liquid 1) (loss liquid 1) (storage liquid 2) (loss liquid 2) - 0| := by
  obtain ⟨h1, h2, h3, h4⟩ := readings_equal
  rw [h1, h2, h3, h4]
  set e := E (storage liquid 1) (loss liquid 1) (storage liquid 2) (loss liquid 2)
  rcases le_total e (1287 / 4831) with h | h
  · exact le_max_of_le_left (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
  · exact le_max_of_le_right (le_trans (by linarith) (le_abs_self _))

/-! ### Three frequencies: gaps in ratio 1 : 2 -/

/-- First-order cost of the gaps `x`, `y`: `A (2x + y) + 2B/(xy)`. -/
noncomputable def cost (A B x y : ℝ) : ℝ := A * (2 * x + y) + 2 * B / (x * y)

theorem cost_sub (A s x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    cost A (A * s ^ 3 / 4) x y - 3 * A * s =
      A * ((2 * x) ^ 2 * y + 2 * x * y ^ 2 + s ^ 3 - 3 * s * (2 * x * y)) / (2 * x * y) := by
  unfold cost; field_simp; ring

/-- AM-GM in the form needed, with the equality case. -/
theorem amgm (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    0 ≤ a ^ 2 * b + a * b ^ 2 + s ^ 3 - 3 * s * (a * b) ∧
    (a ^ 2 * b + a * b ^ 2 + s ^ 3 - 3 * s * (a * b) = 0 → a = s ∧ b = s) := by
  -- with m = (a+b)/2: expression = (a b)(2m - 3s) + s^3 and a b = m^2 - ((a-b)/2)^2
  by_cases h : a + b ≤ 3 * s
  · have e : a ^ 2 * b + a * b ^ 2 + s ^ 3 - 3 * s * (a * b) =
        (3 * s - (a + b)) * ((a - b) / 2) ^ 2 + ((a + b) / 2 - s) ^ 2 * (a + b + s) := by ring
    have t1 : 0 ≤ (3 * s - (a + b)) * ((a - b) / 2) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have t2 : 0 ≤ ((a + b) / 2 - s) ^ 2 * (a + b + s) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    refine ⟨by rw [e]; linarith, fun h0 => ?_⟩
    rw [e] at h0
    have z2 : ((a + b) / 2 - s) ^ 2 * (a + b + s) = 0 := by linarith
    have z1 : (3 * s - (a + b)) * ((a - b) / 2) ^ 2 = 0 := by linarith
    have m : (a + b) / 2 - s = 0 := by
      rcases mul_eq_zero.mp z2 with q | q
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp q
      · linarith
    have d : (a - b) / 2 = 0 := by
      rcases mul_eq_zero.mp z1 with q | q
      · linarith
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp q
    constructor <;> linarith
  · push_neg at h
    have p : 0 < a * b * (a + b - 3 * s) := mul_pos (mul_pos ha hb) (by linarith)
    have q : 0 < s ^ 3 := by positivity
    have e : a ^ 2 * b + a * b ^ 2 + s ^ 3 - 3 * s * (a * b) = a * b * (a + b - 3 * s) + s ^ 3 := by
      ring
    exact ⟨by rw [e]; linarith, fun h0 => by rw [e] at h0; linarith⟩

/-- With `B = A s³/4`, i.e. `s = (4B/A)^(1/3)`, the cost is at least `3 A s`. -/
theorem three_frequency_bound (A s x y : ℝ) (hA : 0 < A) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    3 * A * s ≤ cost A (A * s ^ 3 / 4) x y := by
  have h := (amgm (2 * x) y s (by linarith) hy hs).1
  have := cost_sub A s x y hx hy
  have : 0 ≤ cost A (A * s ^ 3 / 4) x y - 3 * A * s := by
    rw [this]; exact div_nonneg (mul_nonneg hA.le h) (by positivity)
  linarith

/-- The bound is attained exactly at `x = s/2`, `y = s`; in particular `y = 2x`. -/
theorem three_frequency_unique (A s x y : ℝ) (hA : 0 < A) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    cost A (A * s ^ 3 / 4) x y = 3 * A * s ↔ x = s / 2 ∧ y = s := by
  have c := cost_sub A s x y hx hy
  constructor
  · intro h
    have h0 : A * ((2 * x) ^ 2 * y + 2 * x * y ^ 2 + s ^ 3 - 3 * s * (2 * x * y)) / (2 * x * y) = 0 := by
      rw [← c]; linarith
    have hne : (2 * x * y) ≠ 0 := by positivity
    have h1 : (2 * x) ^ 2 * y + 2 * x * y ^ 2 + s ^ 3 - 3 * s * (2 * x * y) = 0 := by
      rcases div_eq_zero_iff.mp h0 with q | q
      · exact (mul_eq_zero.mp q).resolve_left hA.ne'
      · exact absurd q hne
    obtain ⟨u, v⟩ := (amgm (2 * x) y s (by linarith) hy hs).2 h1
    exact ⟨by linarith, v⟩
  · rintro ⟨rfl, rfl⟩
    unfold cost; field_simp; ring

/-! ### Every n: the Chebyshev identity -/

open Polynomial Polynomial.Chebyshev

/-- The interpolant of alternating signs: `U_{n-1} - U_{n-2} = T_n - (X-1) U_{n-1}`. -/
theorem third_kind_identity (n : ℤ) :
    U ℝ (n - 1) - U ℝ (n - 2) = T ℝ n - (X - 1) * U ℝ (n - 1) := by
  have h1 := T_eq_U_sub_X_mul_U ℝ n
  have h2 := U_eq ℝ n
  rw [h1, h2]; ring

/-- At every zero `y` of `U_{n-1}` the derivatives of `P = U_{n-1} - U_{n-2}` and of
`(X-1) U_{n-1}` are opposite: this is the first-order condition of the optimal pattern. -/
theorem criticality (n : ℤ) (y : ℝ) (hy : (U ℝ (n - 1)).eval y = 0) :
    (derivative (U ℝ (n - 1) - U ℝ (n - 2))).eval y =
      -(derivative ((X - 1) * U ℝ (n - 1))).eval y := by
  rw [third_kind_identity, derivative_sub, T_derivative_eq_U]
  simp [hy]

end RheoOED
