import RheoOED.SlitNorm
/-!
# Values of the products of steps on the slit, on the circle and at a real point
-/
open Finset
namespace RheoOED

variable {c : ℝ}

/-- On the slit the rational function is at most one. -/
theorem slit_value (h0 : 0 < c) (h1 : c < 1) {u : ℝ} (hu : u ∈ Set.Icc (-c) c) (s : Finset ℕ) :
    ∃ σ : ℂ, σ ^ 2 = (u : ℂ) ^ 2 - c ^ 2 ∧ ‖jk (∏ i ∈ s, Xseq c (((u : ℂ) + σ) / c) i)‖ ≤ 1 := by
  have nu : ‖(u : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2]
  have q : 0 ≤ c ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have sq := Real.sq_sqrt q
  set y := √(c ^ 2 - u ^ 2)
  have hσ : ((y : ℂ) * Complex.I) ^ 2 = (u : ℂ) ^ 2 - c ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    have : (y : ℂ) ^ 2 = (c : ℂ) ^ 2 - u ^ 2 := by exact_mod_cast sq
    rw [this]; ring
  have X1 : ‖((u : ℂ) + y * Complex.I) / c‖ = 1 := by
    have : ‖(u : ℂ) + y * Complex.I‖ = c := by
      rw [Complex.norm_add_mul_I, show u ^ 2 + y ^ 2 = c ^ 2 by linarith, Real.sqrt_sq h0.le]
    rw [norm_div, this, Complex.norm_real, Real.norm_of_nonneg h0.le, div_self h0.ne']
  refine ⟨_, hσ, ?_⟩
  have n1 : ‖∏ i ∈ s, Xseq c (((u : ℂ) + y * Complex.I) / c) i‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun i _ => le_antisymm (Xseq_le h0 h1 X1.le i) (Xseq_ge h0 h1 nu hσ X1.ge i).1
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [jk, norm_div, n2]
  have := norm_add_le (∏ i ∈ s, Xseq c (((u : ℂ) + y * Complex.I) / c) i)
    (∏ i ∈ s, Xseq c (((u : ℂ) + y * Complex.I) / c) i)⁻¹
  rw [norm_inv, n1, inv_one] at this
  linarith

/-- The value at a real point outside the slit. -/
theorem point_value (h0 : 0 < c) (h1 : c < 1) {v : ℝ} (hv : c < v) (hv1 : v < 1) (s : Finset ℕ) :
    ∃ σ : ℂ, σ ^ 2 = (v : ℂ) ^ 2 - c ^ 2 ∧
      Real.exp (∑ i ∈ s, slitA (slitSeq c i) (posSeq c v i)) / 2 ≤
        ‖jk (∏ i ∈ s, Xseq c (((v : ℂ) + σ) / c) i)‖ := by
  have q0 : 0 < v ^ 2 - c ^ 2 := by nlinarith
  refine ⟨((√(v ^ 2 - c ^ 2) : ℝ) : ℂ), by exact_mod_cast Real.sq_sqrt q0.le, ?_⟩
  set A := ∑ i ∈ s, slitA (slitSeq c i) (posSeq c v i) with hA
  have e1 : ∏ i ∈ s, Xseq c (((v : ℂ) + (√(v ^ 2 - c ^ 2) : ℝ)) / c) i = (Real.exp A : ℝ) := by
    rw [prod_congr rfl fun i _ => Xseq_real h0 h1 hv hv1 i, hA, Real.exp_sum]; push_cast; rfl
  have e2 : jk ((Real.exp A : ℝ) : ℂ) = (((Real.exp A + (Real.exp A)⁻¹) / 2 : ℝ) : ℂ) := by
    rw [jk]; push_cast; rfl
  have p : 0 < (Real.exp A)⁻¹ := inv_pos.2 (Real.exp_pos A)
  have p2 := Real.exp_pos A
  rw [e1, e2, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith
end RheoOED
