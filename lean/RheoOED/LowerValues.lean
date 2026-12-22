import RheoOED.SlitNorm
/-!
# The product of steps inside the unit disc
-/
open Finset
namespace RheoOED

variable {c : ℝ}

theorem Xseq_diff (h0 : 0 < c) (h1 : c < 1) (i : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (fun z => Xseq c z i) z := by
  induction i with
  | zero => exact differentiableAt_id
  | succ i ih =>
    obtain ⟨e0, e1, -, -⟩ := slitE_spec h0 h1 i
    have n := Xseq_le h0 h1 hz i
    simp only [Xseq, mob]
    refine ((ih.pow 2).sub_const _).div (((ih.pow 2).const_mul _).const_sub _) fun h => ?_
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg e0.le, norm_pow] at this
    have := pow_le_one₀ (n := 2) (norm_nonneg _) n
    nlinarith

theorem Xseq_conj (i : ℕ) (z : ℂ) : Xseq c ((starRingEnd ℂ) z) i = (starRingEnd ℂ) (Xseq c z i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Xseq, mob, ih]; simp

/-- The product of the steps of a set. -/
noncomputable def Gs (c : ℝ) (s : Finset ℕ) (z : ℂ) : ℂ := ∏ i ∈ s, Xseq c z i

theorem Gs_diff (h0 : 0 < c) (h1 : c < 1) (s : Finset ℕ) :
    DiffContOnCl ℂ (Gs c s) (Metric.ball 0 1) := by
  refine DifferentiableOn.diffContOnCl fun z hz => ?_
  rw [closure_ball _ one_ne_zero] at hz
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  exact (DifferentiableAt.finset_prod fun i _ => Xseq_diff h0 h1 i hz').differentiableWithinAt

theorem Gs_conj (s : Finset ℕ) (z : ℂ) : Gs c s ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Gs c s z) := by
  simp only [Gs, Xseq_conj, map_prod]

theorem Gs_le (h0 : 0 < c) (h1 : c < 1) (s : Finset ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Gs c s z‖ ≤ 1 := by
  rw [Gs, norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => Xseq_le h0 h1 hz i

/-- The two choices of the square root give inverse values. -/
theorem Xseq_inv (h0 : 0 < c) (h1 : c < 1) {u σ : ℂ} (hu : ‖u‖ ≤ 1) (hσ : σ ^ 2 = u ^ 2 - c ^ 2) (i : ℕ) :
    Xseq c ((u - σ) / c) i = (Xseq c ((u + σ) / c) i)⁻¹ := by
  obtain ⟨x, y, d, -, -, -, H⟩ := step_poly h0 h1 i
  have R := (H u σ hu hσ).1
  have R' := (H u (-σ) hu (by rw [neg_sq, hσ])).1
  rw [← sub_eq_add_neg] at R'
  refine eq_inv_of_mul_eq_one_right ?_
  have h1 := R'.pos
  have h2 := R.neg
  apply mul_left_cancel₀ R.ne
  linear_combination h2 - Xseq c ((u + σ) / c) i * h1

theorem Gs_inv (h0 : 0 < c) (h1 : c < 1) {u σ : ℂ} (hu : ‖u‖ ≤ 1) (hσ : σ ^ 2 = u ^ 2 - c ^ 2)
    (s : Finset ℕ) : Gs c s ((u - σ) / c) = (∏ i ∈ s, Xseq c ((u + σ) / c) i)⁻¹ := by
  rw [Gs, prod_congr rfl fun i _ => Xseq_inv h0 h1 hu hσ i, prod_inv_distrib]

/-- On the circle the product is at most `exp (-∑ slitA)`. -/
theorem Gs_circle (h0 : 0 < c) (h1 : c < 1) {t : ℂ} (ht : ‖t‖ = 1) (s : Finset ℕ) :
    ∃ σ : ℂ, σ ^ 2 = t ^ 2 - c ^ 2 ∧ ‖(t - σ) / c‖ < 1 ∧ (∀ x : ℝ, |x| ≤ c → t - x ≠ 0) ∧
      ‖Gs c s ((t - σ) / c) / σ‖ ≤
        Real.exp (-∑ i ∈ s, slitA (slitSeq c i) 1) / √(1 - c ^ 2) := by
  have off : ∀ x : ℝ, |x| ≤ c → t - x ≠ 0 := fun x hx h => by
    have := congrArg norm (sub_eq_zero.1 h)
    rw [ht, Complex.norm_real, Real.norm_eq_abs] at this; linarith
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨σ, hσ, g, alt⟩ := exists_root h0 t
  have g' : 1 < ‖(t + σ) / c‖ := by
    rcases alt with h | ⟨x, hx, e⟩
    · exact h
    · exact absurd (sub_eq_zero.2 e) (off x (abs_le.2 hx))
  have q : 0 < 1 - c ^ 2 := by nlinarith
  have sn : √(1 - c ^ 2) ≤ ‖σ‖ := by
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [← norm_pow, hσ]
    have := norm_sub_norm_le (t ^ 2) ((c : ℂ) ^ 2)
    rw [norm_pow, norm_pow, ht, Complex.norm_real, Real.norm_of_nonneg h0.le] at this
    linarith
  refine ⟨σ, hσ, ?_, off, ?_⟩
  · have AB : (t + σ) / c * ((t - σ) / c) = 1 := by field_simp; linear_combination -hσ
    have := congrArg norm AB
    rw [norm_mul, norm_one] at this
    by_contra h; push_neg at h
    nlinarith
  · rw [norm_div, Gs_inv h0 h1 ht.le hσ, norm_inv, norm_prod]
    have B := Xseq_circle h0 h1 ht hσ g
    have G := fun i => (Xseq_ge h0 h1 ht.le hσ g i).1
    have lo : Real.exp (∑ i ∈ s, slitA (slitSeq c i) 1) ≤ ∏ i ∈ s, ‖Xseq c ((t + σ) / c) i‖ := by
      rw [Real.exp_sum]
      refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
      rw [← Real.exp_log (lt_of_lt_of_le one_pos (G i))]
      exact Real.exp_le_exp.2 (B i).2.1
    rw [Real.exp_neg]
    exact div_le_div₀ (by positivity) (inv_anti₀ (Real.exp_pos _) lo) (Real.sqrt_pos.2 q) sn

/-- At a real point the product is `exp (-∑ slitA)`. -/
theorem Gs_point (h0 : 0 < c) (h1 : c < 1) {v : ℝ} (hv : c < v) (hv1 : v < 1) (s : Finset ℕ) :
    ((√(v ^ 2 - c ^ 2) : ℝ) : ℂ) ^ 2 = (v : ℂ) ^ 2 - c ^ 2 ∧
    ‖((v : ℂ) - (√(v ^ 2 - c ^ 2) : ℝ)) / c‖ < 1 ∧ (∀ x : ℝ, |x| ≤ c → (v : ℂ) - x ≠ 0) ∧
      Gs c s (((v : ℂ) - (√(v ^ 2 - c ^ 2) : ℝ)) / c) =
        (Real.exp (-∑ i ∈ s, slitA (slitSeq c i) (posSeq c v i)) : ℝ) := by
  have v0 := h0.trans hv
  have q0 : 0 < v ^ 2 - c ^ 2 := by nlinarith
  have sq := Real.sq_sqrt q0.le
  have s0 := Real.sqrt_pos.2 q0
  have hσ : ((√(v ^ 2 - c ^ 2) : ℝ) : ℂ) ^ 2 = (v : ℂ) ^ 2 - c ^ 2 := by exact_mod_cast sq
  have hu : ‖(v : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg v0.le]; exact hv1.le
  refine ⟨hσ, ?_, fun x hx h => ?_, ?_⟩
  · rw [← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have : √(v ^ 2 - c ^ 2) < v := by rw [Real.sqrt_lt' v0]; nlinarith
    constructor
    · exact lt_of_lt_of_le (by norm_num) (div_nonneg (by linarith) h0.le)
    · rw [div_lt_one h0]
      nlinarith
  · have : v = x := by exact_mod_cast sub_eq_zero.1 h
    rw [← this, abs_of_pos v0] at hx; linarith
  · rw [Gs_inv h0 h1 hu hσ, prod_congr rfl fun i _ => Xseq_real h0 h1 hv hv1 i,
      ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.ofReal_inv, ← Real.exp_neg]
end RheoOED
