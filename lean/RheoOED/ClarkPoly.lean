import Mathlib
/-!
# The nodes of the optimal design

For `s_i ∈ (0,1)`, an even number of them, the equation `x ∏ (x-s_i)/(1-s_i x) = 1` with `x = σ²` has all
its solutions on the unit circle, all of them simple. The weights `1/L σ` of the solutions are positive
and add up to one.
-/
open Polynomial Finset Complex
namespace RheoOED

variable {ι : Type*} [Fintype ι] (s : ι → ℝ)

noncomputable def cU : ℂ[X] := X ^ 2 * ∏ i, (X ^ 2 - C (s i : ℂ))
noncomputable def cW : ℂ[X] := ∏ i, (1 - C (s i : ℂ) * X ^ 2)
noncomputable def cP : ℂ[X] := cU s - cW s

theorem cU_monic : (cU s).Monic :=
  (monic_X_pow 2).mul (monic_prod_of_monic _ _ fun i _ => by monicity!)

theorem cU_deg : (cU s).natDegree = 2 * Fintype.card ι + 2 := by
  have h1 : (∏ i, (X ^ 2 - C (s i : ℂ))).Monic := monic_prod_of_monic _ _ fun i _ => by monicity!
  rw [cU, (monic_X_pow 2).natDegree_mul h1, natDegree_prod_of_monic _ _ fun i _ => by monicity!]
  have : ∀ i ∈ (univ : Finset ι), (X ^ 2 - C (s i : ℂ)).natDegree = 2 := fun i _ => by compute_degree!
  rw [sum_congr rfl this]; simp; ring

theorem cW_deg : (cW s).natDegree ≤ 2 * Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _i : ι, 2 := sum_le_sum fun i _ => by compute_degree
    _ = _ := by simp; ring

theorem cP_deg : (cP s).natDegree = 2 * Fintype.card ι + 2 := by
  rw [cP, natDegree_sub_eq_left_of_natDegree_lt, cU_deg]
  have := cW_deg s; rw [cU_deg]; omega

theorem cP_monic : (cP s).Monic := by
  refine (cU_monic s).sub_of_left (degree_lt_degree ?_)
  have := cW_deg s; rw [cU_deg]; omega

theorem cP_eval (σ : ℂ) : (cP s).eval σ =
    σ ^ 2 * ∏ i, (σ ^ 2 - s i) - ∏ i, (1 - s i * σ ^ 2) := by
  simp [cP, cU, cW, eval_prod]

theorem norm_factor (x : ℂ) (t : ℝ) :
    ‖1 - t * x‖ ^ 2 - ‖x - t‖ ^ 2 = (1 - t ^ 2) * (1 - ‖x‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply]
  simp; ring

variable {s} (hs : ∀ i, 0 < s i ∧ s i < 1)
include hs

theorem cP_root_norm {σ : ℂ} (h : (cP s).eval σ = 0) : ‖σ‖ = 1 := by
  rw [cP_eval, sub_eq_zero] at h
  have h' := congrArg norm h
  rw [norm_mul, norm_prod, norm_prod, norm_pow] at h'
  have key := fun i => norm_factor (σ ^ 2) (s i)
  simp only [norm_pow] at key
  have sq1 : ∀ i, 0 < 1 - s i ^ 2 := fun i => by nlinarith [(hs i).1, (hs i).2]
  have n0 := norm_nonneg σ
  rcases lt_trichotomy ‖σ‖ 1 with hl | he | hg
  · exfalso
    have x1 : ‖σ‖ ^ 2 < 1 := pow_lt_one₀ n0 hl two_ne_zero
    have x2 : 0 < 1 - (‖σ‖ ^ 2) ^ 2 := sub_pos.2 (pow_lt_one₀ (by positivity) x1 two_ne_zero)
    have le : ∀ i ∈ (univ : Finset ι), ‖σ ^ 2 - s i‖ ≤ ‖1 - s i * σ ^ 2‖ := fun i _ => by
      have := key i; have := mul_pos (sq1 i) x2
      exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
    have pos : 0 < ∏ i, ‖1 - s i * σ ^ 2‖ := prod_pos fun i _ => by
      have k := key i; have := mul_pos (sq1 i) x2
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0] at k; linarith [sq_nonneg ‖σ ^ 2 - s i‖]
    have := prod_le_prod (fun i _ => norm_nonneg _) le
    nlinarith [sq_nonneg ‖σ‖]
  · exact he
  · exfalso
    have x1 : 1 < ‖σ‖ ^ 2 := one_lt_pow₀ hg two_ne_zero
    have x2 : 0 < (‖σ‖ ^ 2) ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ x1 two_ne_zero)
    have le : ∀ i ∈ (univ : Finset ι), ‖1 - s i * σ ^ 2‖ ≤ ‖σ ^ 2 - s i‖ := fun i _ => by
      have := key i; have := mul_pos (sq1 i) x2
      exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
    have pos : 0 < ∏ i, ‖σ ^ 2 - s i‖ := prod_pos fun i _ => by
      have k := key i; have := mul_pos (sq1 i) x2
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0] at k; linarith [sq_nonneg ‖1 - s i * σ ^ 2‖]
    have := prod_le_prod (fun i _ => norm_nonneg _) le
    nlinarith

omit hs in
/-- The logarithmic derivative of `x∏(x-s_i)/(1-s_i x)`, `x = σ²`, at a point of the circle. -/
noncomputable def cL (s : ι → ℝ) (σ : ℂ) : ℝ := 2 + ∑ i, 2 * (1 - s i ^ 2) / ‖1 - s i * σ ^ 2‖ ^ 2

theorem cL_ge (σ : ℂ) : 2 ≤ cL s σ := by
  unfold cL
  have : 0 ≤ ∑ i, 2 * (1 - s i ^ 2) / ‖1 - s i * σ ^ 2‖ ^ 2 := sum_nonneg fun i _ => by
    have : 0 < 1 - s i ^ 2 := by nlinarith [(hs i).1, (hs i).2]
    positivity
  linarith

omit [Fintype ι] in
theorem fac_ne {σ : ℂ} (hσ : ‖σ‖ = 1) (i : ι) : 1 - s i * σ ^ 2 ≠ 0 ∧ σ ^ 2 - s i ≠ 0 := by
  constructor <;> intro h
  · have := congrArg norm (sub_eq_zero.1 h)
    simp [hσ, abs_of_pos (hs i).1] at this
    linarith [(hs i).2]
  · have := congrArg norm (sub_eq_zero.1 h)
    simp [hσ, abs_of_pos (hs i).1] at this
    linarith [(hs i).2]

omit [Fintype ι] in
theorem poisson_term {σ : ℂ} (hσ : ‖σ‖ = 1) (i : ι) :
    2 * σ ^ 2 / (σ ^ 2 - s i) + 2 * s i * σ ^ 2 / (1 - s i * σ ^ 2) =
      ((2 * (1 - s i ^ 2) / ‖1 - s i * σ ^ 2‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := fac_ne hs hσ i
  set x := σ ^ 2 with hx
  have xn : ‖x‖ = 1 := by rw [hx, norm_pow, hσ, one_pow]
  have x0 : x ≠ 0 := by intro h; rw [h] at xn; simp at xn
  have xc : (starRingEnd ℂ) x = x⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, xn]; simp
  have e : ((‖1 - s i * x‖ ^ 2 : ℝ) : ℂ) = (1 - s i * x) * (1 - s i * x⁻¹) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp [xc]
  push_cast at e ⊢
  rw [e]
  have h3 : 1 - (s i : ℂ) * x⁻¹ ≠ 0 := by
    intro h; apply h2; field_simp at h; exact h
  have h4 : x - (s i : ℂ) ≠ 0 := h2
  have : 1 - (s i : ℂ) * x⁻¹ = (x - s i) / x := by field_simp
  rw [this]
  field_simp; ring

theorem cP_deriv {σ : ℂ} (h : (cP s).eval σ = 0) :
    σ * (derivative (cP s)).eval σ = (cW s).eval σ * cL s σ := by
  have hσ := cP_root_norm hs h
  have s0 : σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  have hf := fun i => fac_ne hs hσ i
  have h' : (cU s).eval σ = (cW s).eval σ := by rw [cP, eval_sub, sub_eq_zero] at h; exact h
  have dU : σ * (derivative (cU s)).eval σ = (cU s).eval σ * (2 + ∑ i, 2 * σ ^ 2 / (σ ^ 2 - s i)) := by
    have l1 : logDeriv (fun x : ℂ => x ^ 2 * ∏ i, (x ^ 2 - (s i : ℂ))) σ =
        2 / σ + ∑ i, 2 * σ / (σ ^ 2 - s i) := by
      rw [logDeriv_mul (f := fun x : ℂ => x ^ 2) (g := fun x : ℂ => ∏ i, (x ^ 2 - (s i : ℂ))) σ
        (pow_ne_zero 2 s0) (prod_ne_zero_iff.2 fun i _ => (hf i).2) (by fun_prop) (by fun_prop)]
      rw [logDeriv_prod _ _ _ (fun i _ => (hf i).2) (fun i _ => by fun_prop)]
      congr 1
      · simp [logDeriv_apply]; field_simp; ring
      · refine sum_congr rfl fun i _ => ?_
        simp [logDeriv_apply]
    have e : (fun x : ℂ => (cU s).eval x) = fun x : ℂ => x ^ 2 * ∏ i, (x ^ 2 - (s i : ℂ)) := by
      ext x; simp [cU, eval_prod]
    have u0 : (cU s).eval σ ≠ 0 := by
      rw [show (cU s).eval σ = _ from congrFun e σ]
      exact mul_ne_zero (pow_ne_zero 2 s0) (prod_ne_zero_iff.2 fun i _ => (hf i).2)
    rw [← e, logDeriv_apply, Polynomial.deriv, div_eq_iff u0] at l1
    rw [l1, mul_comm _ (eval σ (cU s)), mul_left_comm, mul_add, mul_sum]
    congr 2
    · field_simp
    · exact sum_congr rfl fun i _ => by ring
  have dW : σ * (derivative (cW s)).eval σ = (cW s).eval σ * (-∑ i, 2 * s i * σ ^ 2 / (1 - s i * σ ^ 2)) := by
    have l1 : logDeriv (fun x : ℂ => ∏ i, (1 - (s i : ℂ) * x ^ 2)) σ =
        ∑ i, -(2 * s i * σ) / (1 - s i * σ ^ 2) := by
      rw [logDeriv_prod _ _ _ (fun i _ => (hf i).1) (fun i _ => by fun_prop)]
      refine sum_congr rfl fun i _ => ?_
      simp [logDeriv_apply, deriv_const_sub]; ring
    have e : (fun x : ℂ => (cW s).eval x) = fun x : ℂ => ∏ i, (1 - (s i : ℂ) * x ^ 2) := by
      ext x; simp [cW, eval_prod]
    have u0 : (cW s).eval σ ≠ 0 := by
      rw [show (cW s).eval σ = _ from congrFun e σ]
      exact prod_ne_zero_iff.2 fun i _ => (hf i).1
    rw [← e, logDeriv_apply, Polynomial.deriv, div_eq_iff u0] at l1
    rw [l1, mul_comm _ (eval σ (cW s)), mul_left_comm, mul_sum, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [cP, derivative_sub, eval_sub, mul_sub, dU, dW, h', cL]
  push_cast
  have : ∀ i, (2 * (1 - (s i : ℂ) ^ 2) / (‖1 - s i * σ ^ 2‖ : ℂ) ^ 2) =
      2 * σ ^ 2 / (σ ^ 2 - s i) + 2 * s i * σ ^ 2 / (1 - s i * σ ^ 2) := fun i => by
    rw [poisson_term hs hσ i]; push_cast; rfl
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib]; ring

omit hs in
/-- The set of nodes. -/
noncomputable def cN (s : ι → ℝ) : Finset ℂ := (cP s).roots.toFinset

omit hs in
theorem mem_cN {σ : ℂ} : σ ∈ cN s ↔ (cP s).eval σ = 0 := by
  rw [cN, Multiset.mem_toFinset, mem_roots (cP_monic s).ne_zero, IsRoot.def]

theorem cW_ne {σ : ℂ} (hσ : ‖σ‖ = 1) : (cW s).eval σ ≠ 0 := by
  rw [cW, eval_prod]; exact prod_ne_zero_iff.2 fun i _ => by simpa using (fac_ne hs hσ i).1

theorem cP_deriv_ne {σ : ℂ} (h : (cP s).eval σ = 0) : (derivative (cP s)).eval σ ≠ 0 := by
  intro h0
  have := cP_deriv hs h
  rw [h0, mul_zero] at this
  have l : (cL s σ : ℂ) ≠ 0 := by
    have := cL_ge hs σ; exact_mod_cast (by linarith : cL s σ ≠ 0)
  exact mul_ne_zero (cW_ne hs (cP_root_norm hs h)) l this.symm

theorem cP_nodal : Lagrange.nodal (cN s) id = cP s := by
  have nd : (cP s).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro σ
    rw [count_roots]
    by_contra h
    push_neg at h
    have := (one_lt_rootMultiplicity_iff_isRoot (cP_monic s).ne_zero).1 h
    exact cP_deriv_ne hs this.1 this.2
  have e := eq_prod_roots_of_monic_of_splits_id (cP_monic s) (IsAlgClosed.splits (cP s))
  conv_rhs => rw [e]
  rw [Lagrange.nodal, prod_eq_multiset_prod, cN, Multiset.toFinset_val, nd.dedup]
  rfl

theorem cN_card : (cN s).card = 2 * Fintype.card ι + 2 := by
  have := congrArg natDegree (cP_nodal hs)
  rw [Lagrange.natDegree_nodal, cP_deg] at this
  exact this

/-- Partial fractions with the nodes as poles. -/
theorem cP_fractions (H : ℂ[X]) (hH : H.natDegree < 2 * Fintype.card ι + 2) {p : ℂ}
    (hp : (cP s).eval p ≠ 0) :
    H.eval p / (cP s).eval p =
      ∑ σ ∈ cN s, H.eval σ / ((derivative (cP s)).eval σ * (p - σ)) := by
  have hx : ∀ σ ∈ cN s, p ≠ id σ := fun σ hσ h => hp (by rw [h]; exact (mem_cN).1 hσ)
  have dl : H.degree < (cN s).card := by
    rw [cN_card hs]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hH)
  have e := Lagrange.eq_interpolate (v := id) (s := cN s) Function.injective_id.injOn dl
  have e' := congrArg (eval p) e
  rw [Lagrange.eval_interpolate_not_at_node _ hx, cP_nodal hs] at e'
  rw [e', mul_div_cancel_left₀ _ hp]
  refine sum_congr rfl fun σ hσ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_derative hσ, cP_nodal hs]
  simp only [id]
  rw [div_eq_mul_inv, mul_inv]; ring

/-- The weights add up to one. -/
theorem cL_sum : ∑ σ ∈ cN s, 1 / cL s σ = 1 := by
  have p0 : (cP s).eval 0 = -1 := by rw [cP_eval]; simp
  have h := cP_fractions hs (cW s) (by have := cW_deg s; omega) (p := 0) (by rw [p0]; norm_num)
  have w0 : (cW s).eval 0 = 1 := by simp [cW, eval_prod]
  rw [p0, w0] at h
  have : ∀ σ ∈ cN s, (cW s).eval σ / ((derivative (cP s)).eval σ * (0 - σ)) =
      -((1 / cL s σ : ℝ) : ℂ) := fun σ hσ => by
    have r := mem_cN.1 hσ
    have d := cP_deriv hs r
    have w := cW_ne hs (cP_root_norm hs r)
    have l : (cL s σ : ℂ) ≠ 0 := by
      have := cL_ge hs σ; exact_mod_cast (by linarith : cL s σ ≠ 0)
    rw [show eval σ (derivative (cP s)) * (0 - σ) = -(σ * eval σ (derivative (cP s))) by ring, d]
    push_cast; field_simp
  rw [sum_congr rfl this, sum_neg_distrib] at h
  have h2 : ((∑ σ ∈ cN s, 1 / cL s σ : ℝ) : ℂ) = 1 := by
    push_cast at h ⊢; linear_combination h
  exact_mod_cast h2
end RheoOED
