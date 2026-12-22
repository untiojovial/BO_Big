import Mathlib
/-!
# Standard error of a rule with repeated readings

The `j`-th setting is measured `N_j` times, `M = Σ N_j`; all errors are pairwise independent with variance `ς²`.
The standard error of `Σ g_{aj} (mean reading)` is `ς M^{-1/2} (Σ_j |g_j|² / p_j)^{1/2}` with `p_j = N_j / M`.
-/
open Finset MeasureTheory ProbabilityTheory
namespace RheoOED

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {n : ℕ}

theorem rule_variance {N : Fin n → ℕ} (hN : ∀ j, 0 < N j) {Z : (Σ _ : ι, Σ j : Fin n, Fin (N j)) → Ω → ℝ} (h2 : ∀ i, MemLp (Z i) 2 P)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) P) {ς : ℝ} (hv : ∀ i, variance (Z i) P = ς ^ 2) (g : ι → Fin n → ℝ) :
    variance (fun o => ∑ a, ∑ j, g a j * ((∑ i, Z ⟨a, j, i⟩ o) / N j)) P = ς ^ 2 * ∑ j, (∑ a, g a j ^ 2) / N j := by
  have e : (fun o => ∑ a, ∑ j, g a j * ((∑ i, Z ⟨a, j, i⟩ o) / N j)) =
      ∑ q : (Σ _ : ι, Σ j : Fin n, Fin (N j)), fun o => g q.1 q.2.1 / N q.2.1 * Z q o := by
    funext o
    rw [Finset.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e, IndepFun.variance_sum (fun q _ => (h2 q).const_mul _) fun q _ q' _ hq =>
    (hi hq).comp (φ := fun x => g q.1 q.2.1 / N q.2.1 * x) (ψ := fun x => g q'.1 q'.2.1 / N q'.2.1 * x)
      (measurable_const_mul _) (measurable_const_mul _)]
  simp only [variance_mul, hv]
  rw [Fintype.sum_sigma, mul_sum]
  simp only [sum_div, mul_sum]
  rw [sum_comm (f := fun j a => ς ^ 2 * (g a j ^ 2 / N j))]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  have : (N j : ℝ) ≠ 0 := by have := hN j; positivity
  show ∑ _y : Fin (N j), (g a j / N j) ^ 2 * ς ^ 2 = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

/-- `z` standard errors, in terms of the total number `M` of repetitions and the fractions `N_j / M`. -/
theorem rule_error {N : Fin n → ℕ} (hN : ∀ j, 0 < N j) {Z : (Σ _ : ι, Σ j : Fin n, Fin (N j)) → Ω → ℝ} (h2 : ∀ i, MemLp (Z i) 2 P)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) P) {ς : ℝ} (hς : 0 ≤ ς) (hv : ∀ i, variance (Z i) P = ς ^ 2)
    (g : ι → Fin n → ℝ) {M : ℕ} (hM : 0 < M) (z : ℝ) :
    z * √(variance (fun o => ∑ a, ∑ j, g a j * ((∑ i, Z ⟨a, j, i⟩ o) / N j)) P) =
      z * ς / √M * √(∑ j, (∑ a, g a j ^ 2) / ((N j : ℝ) / M)) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ∑ j, (∑ a, g a j ^ 2) / ((N j : ℝ) / M) = M * ∑ j, (∑ a, g a j ^ 2) / N j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [div_div_eq_mul_div]; ring
  have := (Real.sqrt_pos.2 M0).ne'
  rw [rule_variance hN h2 hi hv, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hς, Real.sqrt_mul M0.le]; field_simp; ring
end RheoOED
