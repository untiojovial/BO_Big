import RheoOED.Divided
/-!
# Weights that annihilate all polynomials of degree `≤ M` over a positive denominator
-/
open Polynomial Finset
namespace RheoOED

/-- The weights of the divided difference at increasing nodes alternate in sign. -/
theorem prod_inv_sign {N : ℕ} {r : Fin N → ℝ} (hr : StrictMono r) (i : Fin N) :
    0 < (-1 : ℝ) ^ (N - 1 - i.val) * ∏ l ∈ univ.erase i, (r i - r l)⁻¹ := by
  classical
  have e : (-1 : ℝ) ^ (N - 1 - i.val) = ∏ l ∈ univ.erase i, (if i < l then (-1 : ℝ) else 1) := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 1
    have : (univ.erase i).filter (fun l => i < l) = Finset.Ioi i := by
      ext l; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
    rw [this, Fin.card_Ioi]
  rw [e, ← prod_mul_distrib]
  refine prod_pos fun l hl => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hl) with h | h
  · rw [if_neg h.asymm, one_mul]; exact inv_pos.2 (sub_pos.2 (hr h))
  · rw [if_pos h, neg_one_mul]; exact neg_pos.2 (inv_lt_zero.2 (sub_neg.2 (hr h)))

theorem annihilator {M : ℕ} {r : Fin (M + 2) → ℝ} (hr : StrictMono r) {v : ℝ → ℝ} (hv : ∀ x, 0 < v x) :
    ∃ σ : Fin (M + 2) → ℝ, (∀ q : ℝ[X], q.natDegree ≤ M → ∑ i, σ i * (q.eval (r i) / v (r i)) = 0) ∧
      (∀ i, 0 < (-1) ^ i.val * σ i) ∧ ∑ i, |σ i| = 2 ∧
      ∀ τ : Fin (M + 2) → ℝ, (∀ q : ℝ[X], q.natDegree ≤ M → ∑ i, τ i * (q.eval (r i) / v (r i)) = 0) →
        ∃ t, ∀ i, τ i = t * σ i := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Fin (M + 2) → ℝ, p = fun i => ∏ l ∈ univ.erase i, (r i - r l)⁻¹ := ⟨_, rfl⟩
  have ps : ∀ i, 0 < (-1 : ℝ) ^ (M + 1 - i.val) * p i := fun i => by rw [hp]; exact prod_inv_sign hr i
  have p0 : ∀ i, p i ≠ 0 := fun i h => by have := ps i; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have an : ∀ q : ℝ[X], q.natDegree ≤ M → ∑ i, p i * q.eval (r i) = 0 := fun q hq => by
    have := dd_poly (n := M + 2) q (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : q.natDegree < M + 2))) hr.injective
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at this
    rw [← this, hp]; unfold dd; exact sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, |v (r i) * p i| := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]; exact sum_pos (fun i _ => abs_pos.2 (mul_ne_zero (hv _).ne' (p0 i))) univ_nonempty
  have sq : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; norm_num
  refine ⟨fun i => 2 * (-1) ^ (M + 1) / S * (v (r i) * p i), fun q hq => ?_, fun i => ?_, ?_, fun τ hτ => ?_⟩
  · have : ∀ i, 2 * (-1) ^ (M + 1) / S * (v (r i) * p i) * (q.eval (r i) / v (r i)) =
        2 * (-1) ^ (M + 1) / S * (p i * q.eval (r i)) := fun i => by
      have := (hv (r i)).ne'; field_simp; ring
    simp only [this]; rw [← mul_sum, an q hq, mul_zero]
  · have e : (-1 : ℝ) ^ (M + 1) = (-1) ^ i.val * (-1) ^ (M + 1 - i.val) := by
      rw [← pow_add]; congr 1; omega
    have : (-1 : ℝ) ^ i.val * (2 * (-1) ^ (M + 1) / S * (v (r i) * p i)) =
        2 / S * v (r i) * ((-1) ^ (M + 1 - i.val) * p i) * ((-1 : ℝ) ^ i.val * (-1) ^ i.val) := by rw [e]; ring
    rw [this, sq, mul_one]
    have := hv (r i); have := ps i; positivity
  · simp only [abs_mul (2 * (-1) ^ (M + 1) / S)]
    rw [← mul_sum, ← hS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos S0]
    field_simp
  · -- uniqueness
    obtain ⟨u, hu⟩ : ∃ u : Fin (M + 2) → ℝ, u = fun i => τ i / v (r i) - τ 0 / v (r 0) / p 0 * p i := ⟨_, rfl⟩
    have u0 : u 0 = 0 := by rw [hu]; have := p0 0; show τ 0 / v (r 0) - τ 0 / v (r 0) / p 0 * p 0 = 0; rw [div_mul_cancel₀ _ this, sub_self]
    have ua : ∀ q : ℝ[X], q.natDegree ≤ M → ∑ i, u i * q.eval (r i) = 0 := fun q hq => by
      have : ∀ i, u i * q.eval (r i) = τ i * (q.eval (r i) / v (r i)) - τ 0 / v (r 0) / p 0 * (p i * q.eval (r i)) :=
        fun i => by rw [hu]; ring
      simp only [this]; rw [sum_sub_distrib, hτ q hq, ← mul_sum, an q hq, mul_zero, sub_zero]
    have uz : ∀ i, u i = 0 := fun i => by
      by_cases hi : i = 0
      · rw [hi, u0]
      have cs : ((univ.erase (0 : Fin (M + 2))).erase i).card = M := by
        rw [card_erase_of_mem (by simp [hi]), card_erase_of_mem (mem_univ _)]; simp
      have := ua (∏ l ∈ (univ.erase 0).erase i, (X - C (r l))) (by
        rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]; simp [cs])
      rw [sum_eq_single i] at this
      · refine (mul_eq_zero.1 this).resolve_right ?_
        rw [eval_prod]; refine prod_ne_zero_iff.2 ?_
        intro l hl; simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.2 fun h => (ne_of_mem_erase hl) (hr.injective h).symm
      · intro j _ hj
        by_cases j0 : j = 0
        · rw [j0, u0, zero_mul]
        · rw [eval_prod, prod_eq_zero (i := j) (by simp [hj, j0]) (by simp), mul_zero]
      · simp
    refine ⟨τ 0 / v (r 0) / p 0 * S / (2 * (-1) ^ (M + 1)), fun i => ?_⟩
    have h1 := uz i
    rw [hu] at h1
    have h2 : τ i = τ 0 / v (r 0) / p 0 * p i * v (r i) := by
      have := (hv (r i)).ne'; rw [← sub_eq_zero.1 h1]; field_simp
    rw [h2]
    generalize τ 0 / v (r 0) / p 0 = z
    have : ((-1 : ℝ)) ^ (M + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp; ring
end RheoOED
