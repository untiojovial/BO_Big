import Mathlib
/-!
# The reading of a rate as a sum of simple poles on the slit
-/
namespace RheoOED

/-- A simple pole at the point `(h-p)/(1-hp)` of the slit plane. -/
noncomputable def pole (h : ℝ) (p : ℂ) (t : ℝ) : ℂ := 1 / ((1 - h * p) * ((h - p) / (1 - h * p) - t))

/-- The weight. -/
noncomputable def wt (h t : ℝ) : ℝ :=
  ((h - t) / (1 - h * t)) * (1 - ((h - t) / (1 - h * t)) ^ 2) / (1 + ((h - t) / (1 - h * t)) ^ 2) *
    (1 - h * t)

theorem pole_eq {h t : ℝ} (hd : 1 - h * t ≠ 0) (hh : 1 - h ^ 2 ≠ 0) {p : ℂ} (hp : 1 - h * p ≠ 0) :
    (1 - h * t : ℂ) * pole h p t = -(1 / (p - ((h - t) / (1 - h * t) : ℝ))) := by
  have d : (1 : ℂ) - h * t ≠ 0 := by exact_mod_cast hd
  have e1 : (1 - h * p) * ((h - p) / (1 - h * p) - t) = h - p - t + h * p * t := by field_simp; ring
  have e2 : p - (((h - t) / (1 - h * t) : ℝ) : ℂ) = -(h - p - t + h * p * t) / (1 - h * t) := by
    push_cast; field_simp; ring
  rw [pole, e1, e2, neg_div, div_neg, one_div_div, neg_neg, mul_one_div]

theorem kernel_alg {p q : ℂ} (p0 : p ≠ 0) (r1 : p - q ≠ 0) (r2 : 1 + p * q ≠ 0) (a1 : 1 - q ≠ 0)
    (a2 : 1 + q ≠ 0) (a3 : 1 + q ^ 2 ≠ 0) :
    1 - p * (1 - q ^ 2) / ((p - q) * (1 + p * q)) = q * (1 - q ^ 2) / (1 + q ^ 2) *
      (-(1 / (p - q)) + -(1 / (-p⁻¹ - q)) - -(1 / (1 - q)) - -(1 / (-1 - q))) := by
  have t1 : 1 / (-p⁻¹ - q) = -(p / (1 + p * q)) := by
    rw [show -p⁻¹ - q = -((1 + p * q) / p) by field_simp; ring, div_neg, one_div_div]
  have t2 : 1 / (-1 - q) = -(1 / (1 + q)) := by rw [show -1 - q = -(1 + q) by ring, div_neg]
  have S : -(1 / (p - q)) + -(1 / (-p⁻¹ - q)) - -(1 / (1 - q)) - -(1 / (-1 - q)) =
      (p ^ 2 - 1) * (1 + q ^ 2) / ((p - q) * (1 + p * q) * ((1 - q) * (1 + q))) := by
    rw [t1, t2]; field_simp; ring
  rw [S]; field_simp; ring

/-- One minus the reading, for `p` on the circle. -/
theorem one_sub_reading {h t : ℝ} (hd : 1 - h * t ≠ 0) (hh : 1 - h ^ 2 ≠ 0) (h1 : 1 - h ≠ 0) (h2 : 1 + h ≠ 0)
    {p : ℂ} (p0 : p ≠ 0) (hp : 1 - h * p ≠ 0) (hp' : 1 - h * (-p⁻¹) ≠ 0)
    (q1 : 1 - (h - t) / (1 - h * t) ≠ 0) (q2 : 0 < (h - t) / (1 - h * t))
    (r1 : p - ((h - t) / (1 - h * t) : ℝ) ≠ 0) (r2 : 1 + p * ((h - t) / (1 - h * t) : ℝ) ≠ 0) :
    1 - p * (1 - ((h - t) / (1 - h * t) : ℝ) ^ 2) / ((p - ((h - t) / (1 - h * t) : ℝ)) *
        (1 + p * ((h - t) / (1 - h * t) : ℝ))) =
      wt h t * (pole h p t + pole h (-p⁻¹) t - pole h 1 t - pole h (-1) t) := by
  have e1 := pole_eq hd hh hp
  have e2 := pole_eq hd hh hp'
  have e3 := pole_eq hd hh (p := 1) (by rw [mul_one]; exact_mod_cast h1)
  have e4 := pole_eq hd hh (p := -1) (by rw [mul_neg_one, sub_neg_eq_add]; exact_mod_cast h2)
  have w : (wt h t : ℂ) * (pole h p t + pole h (-p⁻¹) t - pole h 1 t - pole h (-1) t) =
      (((h - t) / (1 - h * t) : ℝ) * (1 - ((h - t) / (1 - h * t) : ℝ) ^ 2) /
        (1 + ((h - t) / (1 - h * t) : ℝ) ^ 2) : ℂ) *
        ((1 - h * t : ℂ) * pole h p t + (1 - h * t : ℂ) * pole h (-p⁻¹) t -
          (1 - h * t : ℂ) * pole h 1 t - (1 - h * t : ℂ) * pole h (-1) t) := by
    rw [wt]; push_cast; ring
  rw [w, e1, e2, e3, e4]
  generalize (h - t) / (1 - h * t) = q at *
  have a1 : (1 : ℂ) - q ≠ 0 := by exact_mod_cast q1
  have a2 : (1 : ℂ) + q ≠ 0 := by exact_mod_cast (by linarith : 1 + q ≠ 0)
  have a3 : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + q ^ 2 ≠ 0)
  exact kernel_alg p0 r1 r2 a1 a2 a3

/-- The case `p = 0`. -/
theorem one_eq_poles {h t : ℝ} (hd : 1 - h * t ≠ 0) (hh : 1 - h ^ 2 ≠ 0) (h1 : 1 - h ≠ 0) (h2 : 1 + h ≠ 0)
    (q1 : 1 - (h - t) / (1 - h * t) ≠ 0) (q2 : 0 < (h - t) / (1 - h * t)) :
    (1 : ℂ) = wt h t * (pole h 0 t - pole h 1 t - pole h (-1) t) := by
  have e1 := pole_eq hd hh (p := 0) (by simp)
  have e3 := pole_eq hd hh (p := 1) (by rw [mul_one]; exact_mod_cast h1)
  have e4 := pole_eq hd hh (p := -1) (by rw [mul_neg_one, sub_neg_eq_add]; exact_mod_cast h2)
  have w : (wt h t : ℂ) * (pole h 0 t - pole h 1 t - pole h (-1) t) =
      (((h - t) / (1 - h * t) : ℝ) * (1 - ((h - t) / (1 - h * t) : ℝ) ^ 2) /
        (1 + ((h - t) / (1 - h * t) : ℝ) ^ 2) : ℂ) *
        ((1 - h * t : ℂ) * pole h 0 t - (1 - h * t : ℂ) * pole h 1 t - (1 - h * t : ℂ) * pole h (-1) t) := by
    rw [wt]; push_cast; ring
  rw [w, e1, e3, e4]
  generalize (h - t) / (1 - h * t) = q at *
  have a0 : (q : ℂ) ≠ 0 := by exact_mod_cast q2.ne'
  have a1 : (1 : ℂ) - q ≠ 0 := by exact_mod_cast q1
  have a2 : (1 : ℂ) + q ≠ 0 := by exact_mod_cast (by linarith : 1 + q ≠ 0)
  have a3 : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + q ^ 2 ≠ 0)
  have b2 : (-1 : ℂ) - q = -(1 + q) := by ring
  rw [b2, div_neg, zero_sub, div_neg]
  field_simp; ring
end RheoOED
