import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Order.Interval.Finset.Fin

/-!
# The optimal pattern for every number of frequencies (Lemma 5 of the paper)

`F(δ) = A Σ δ_j + B Σ_j ∏_{k≠j} 1/|δ_j - δ_k|` on `0 ≤ δ_0 < ... < δ_{n-1}` has the unique minimiser
`δ_j = s (1 - cos(jπ/n))` with `sⁿ = 2ⁿ⁻¹ B / A`, and the minimum is `n A s`.
-/

open Polynomial Finset
namespace RheoOED

variable {n : ℕ}

/-- `m_j = ∏_{k≠j} 1/|δ_j - δ_k|`. -/
noncomputable def nodeWeight (δ : Fin n → ℝ) (j : Fin n) : ℝ := ∏ k ∈ univ.erase j, |δ j - δ k|⁻¹

/-- First-order cost of the offsets `δ`. -/
noncomputable def patternCost (A B : ℝ) (δ : Fin n → ℝ) : ℝ := A * ∑ j, δ j + B * ∑ j, nodeWeight δ j

/-! ### Tangent bound -/

theorem inv_ge_exp {u : ℝ} (hu : 0 < u) : Real.exp (1 - u) ≤ u⁻¹ := by
  have h1 := Real.add_one_le_exp (u - 1)
  rw [show 1 - u = -(u - 1) by ring, Real.exp_neg]
  exact inv_anti₀ hu (by linarith)

theorem inv_gt_exp {u : ℝ} (hu : 0 < u) (h : u ≠ 1) : Real.exp (1 - u) < u⁻¹ := by
  have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr h)
  rw [show 1 - u = -(u - 1) by ring, Real.exp_neg]
  exact inv_strictAnti₀ hu (by linarith)

theorem prod_inv_ge {κ : Type*} (s : Finset κ) (u : κ → ℝ) (hu : ∀ i ∈ s, 0 < u i) :
    1 + ∑ i ∈ s, (1 - u i) ≤ ∏ i ∈ s, (u i)⁻¹ ∧
      (∏ i ∈ s, (u i)⁻¹ = 1 + ∑ i ∈ s, (1 - u i) → ∀ i ∈ s, u i = 1) := by
  have h1 : Real.exp (∑ i ∈ s, (1 - u i)) ≤ ∏ i ∈ s, (u i)⁻¹ := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i hi => inv_ge_exp (hu i hi)
  have h2 := Real.add_one_le_exp (∑ i ∈ s, (1 - u i))
  refine ⟨by linarith, fun e i hi => ?_⟩
  by_contra q
  have : Real.exp (∑ i ∈ s, (1 - u i)) < ∏ i ∈ s, (u i)⁻¹ := by
    rw [Real.exp_sum]
    exact prod_lt_prod (fun i _ => Real.exp_pos _) (fun i hi => inv_ge_exp (hu i hi))
      ⟨i, hi, inv_gt_exp (hu i hi) q⟩
  linarith

theorem ratio_pos {δ δ' : Fin n → ℝ} (h : StrictMono δ) (h' : StrictMono δ') {j k : Fin n}
    (hk : k ≠ j) : 0 < (δ j - δ k) / (δ' j - δ' k) := by
  rcases lt_or_gt_of_ne hk with q | q
  · exact div_pos (sub_pos.mpr (h q)) (sub_pos.mpr (h' q))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (h q)) (sub_neg.mpr (h' q))

theorem nodeWeight_pos {δ : Fin n → ℝ} (h : StrictMono δ) (j : Fin n) : 0 < nodeWeight δ j :=
  prod_pos fun _ hk => inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr
    fun e => (ne_of_mem_erase hk) (h.injective e).symm))

theorem nodeWeight_ratio {δ δ' : Fin n → ℝ} (h : StrictMono δ) (h' : StrictMono δ') (j : Fin n) :
    nodeWeight δ j = nodeWeight δ' j * ∏ k ∈ univ.erase j, ((δ j - δ k) / (δ' j - δ' k))⁻¹ := by
  unfold nodeWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  have hk' := ne_of_mem_erase hk
  have h1 : δ' j - δ' k ≠ 0 := sub_ne_zero.mpr fun e => hk' (h'.injective e).symm
  have h2 : δ j - δ k ≠ 0 := sub_ne_zero.mpr fun e => hk' (h.injective e).symm
  have h3 := abs_of_pos (ratio_pos h h' hk')
  rw [← h3, abs_div]
  have := abs_pos.mpr h1
  have := abs_pos.mpr h2
  field_simp

/-- Coefficient of `δ_k` in the tangent bound. -/
noncomputable def slope (δ' : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j, (nodeWeight δ' j + nodeWeight δ' k) / (δ' k - δ' j)

theorem slope_sum (δ' : Fin n → ℝ) : ∑ k, slope δ' k = 0 := by
  have : ∑ k, slope δ' k = -∑ k, slope δ' k := by
    conv_lhs => unfold slope; rw [sum_comm]
    unfold slope
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← neg_sub (δ' k) (δ' j), div_neg, add_comm]
  linarith

theorem tangent_key (δ δ' : Fin n → ℝ) :
    n * ∑ j, nodeWeight δ' j - ∑ k, δ k * slope δ' k = ∑ j, nodeWeight δ' j *
      (1 + ∑ k ∈ univ.erase j, (1 - (δ j - δ k) / (δ' j - δ' k))) := by
  set u : Fin n → Fin n → ℝ := fun j k => (δ j - δ k) / (δ' j - δ' k) with hu
  show _ = ∑ j, nodeWeight δ' j * (1 + ∑ k ∈ univ.erase j, (1 - u j k))
  have e1 : ∀ j, ∑ k ∈ univ.erase j, (1 - u j k) = (n - 1 : ℝ) - ∑ k, u j k := by
    intro j
    rw [sum_sub_distrib]
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos j)
    have a1 : ∑ _k ∈ univ.erase j, (1 : ℝ) = n - 1 := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hn]; simp
    have a2 : ∑ k ∈ univ.erase j, u j k = ∑ k, u j k := by
      rw [← add_sum_erase univ _ (mem_univ j)]; simp [hu]
    rw [a1, a2]
  have e2 : ∑ k, δ k * slope δ' k = ∑ j, nodeWeight δ' j * ∑ k, u j k := by
    have s1 : ∑ k, δ k * slope δ' k =
        (∑ k, ∑ j, nodeWeight δ' j * δ k / (δ' k - δ' j)) +
        ∑ k, ∑ j, nodeWeight δ' k * δ k / (δ' k - δ' j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold slope
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [s1, sum_comm (s := univ) (t := univ) (f := fun k j => nodeWeight δ' j * δ k / (δ' k - δ' j)),
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hu, ← neg_sub (δ' j) (δ' k), div_neg]; ring
  rw [e2, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [e1]; ring

theorem tangent {δ δ' : Fin n → ℝ} (h : StrictMono δ) (h' : StrictMono δ') :
    n * ∑ j, nodeWeight δ' j - ∑ k, δ k * slope δ' k ≤ ∑ j, nodeWeight δ j ∧
      (∑ j, nodeWeight δ j = n * ∑ j, nodeWeight δ' j - ∑ k, δ k * slope δ' k →
        ∀ j k, k ≠ j → δ j - δ k = δ' j - δ' k) := by
  set u : Fin n → Fin n → ℝ := fun j k => (δ j - δ k) / (δ' j - δ' k) with hu
  have up : ∀ j, ∀ k ∈ univ.erase j, 0 < u j k := fun j k hk => ratio_pos h h' (ne_of_mem_erase hk)
  have key := tangent_key δ δ'
  have term : ∀ j, nodeWeight δ' j * (1 + ∑ k ∈ univ.erase j, (1 - u j k)) ≤ nodeWeight δ j :=
    fun j => by
      rw [nodeWeight_ratio h h' j]
      exact mul_le_mul_of_nonneg_left (prod_inv_ge _ _ (up j)).1 (nodeWeight_pos h' j).le
  refine ⟨by rw [key]; exact sum_le_sum fun j _ => term j, fun e j k hk => ?_⟩
  rw [key] at e
  have e' := (sum_eq_sum_iff_of_le fun j _ => term j).mp e.symm j (mem_univ _)
  rw [nodeWeight_ratio h h' j] at e'
  have e'' := mul_left_cancel₀ (nodeWeight_pos h' j).ne' e'
  have := (prod_inv_ge _ _ (up j)).2 e''.symm k (mem_erase.mpr ⟨hk, mem_univ _⟩)
  have h1 : δ' j - δ' k ≠ 0 := sub_ne_zero.mpr fun e => hk (h'.injective e).symm
  exact (div_eq_one_iff_eq h1).mp this

/-! ### The Chebyshev nodes -/

theorem U_top (k : ℕ) : (Chebyshev.U ℝ k).natDegree ≤ k ∧ (Chebyshev.U ℝ k).coeff k = 2 ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    constructor
    · simp only [Nat.cast_one, Chebyshev.U_one]; compute_degree
    · simp only [Nat.cast_one, Chebyshev.U_one]
      rw [show (2 * X : ℝ[X]) = C 2 * X by simp [map_ofNat], coeff_C_mul, coeff_X_one]; norm_num
  | more k ih1 ih2 =>
    have e : Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
        C 2 * (X * Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)) - Chebyshev.U ℝ (k : ℤ) := by
      push_cast; rw [Chebyshev.U_add_two, map_ofNat]; ring
    rw [e]
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      rw [natDegree_X]; omega
    · rw [coeff_sub, coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, ih2.2,
        coeff_eq_zero_of_natDegree_lt (show (Chebyshev.U ℝ (k : ℤ)).natDegree < k + 1 + 1 by omega)]
      ring

/-- `y_j = cos(jπ/n)`. -/
noncomputable def node (n : ℕ) (j : Fin n) : ℝ := Real.cos (j * Real.pi / n)

theorem node_anti (n : ℕ) : StrictAnti (node n) := by
  intro i j hij
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hi : (i : ℝ) < j := by exact_mod_cast hij
  have hj : (j : ℝ) ≤ n := by exact_mod_cast j.2.le
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hi Real.pi_pos) hn

theorem U_node (j : Fin n) (hj : j.val ≠ 0) : (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (node n j) = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have e := Chebyshev.U_real_cos (j * Real.pi / n) ((n : ℤ) - 1)
  have j0 : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have jn : (j : ℝ) < n := by exact_mod_cast j.2
  have s0 : 0 < Real.sin (j * Real.pi / n) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  have : (((n : ℤ) - 1 : ℤ) + 1 : ℝ) * (j * Real.pi / n) = (j : ℕ) * Real.pi := by
    push_cast; field_simp
  rw [this, Real.sin_nat_mul_pi] at e
  exact (mul_eq_zero.mp e).resolve_right s0.ne'

theorem P_node (j : Fin n) :
    (Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2)).eval (node n j) = (-1) ^ j.val := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have id : Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2) =
      Chebyshev.T ℝ n - (X - 1) * Chebyshev.U ℝ ((n : ℤ) - 1) := by
    rw [Chebyshev.T_eq_U_sub_X_mul_U ℝ n, Chebyshev.U_eq ℝ n]; ring
  have T : (Chebyshev.T ℝ n).eval (node n j) = (-1) ^ j.val := by
    unfold node
    rw [Chebyshev.T_real_cos]
    have : ((n : ℤ) : ℝ) * (j * Real.pi / n) = (j : ℕ) * Real.pi := by push_cast; field_simp
    rw [this]
    have := Real.cos_nat_mul_pi_sub 0 j
    simpa using this
  rw [id, eval_sub, eval_mul, T]
  by_cases hj : j.val = 0
  · have : node n j = 1 := by simp [node, hj]
    simp [this]
  · rw [U_node j hj]; simp

theorem prod_abs_sign (j : Fin n) :
    ∏ k ∈ univ.erase j, |node n j - node n k| =
      (-1) ^ j.val * ∏ k ∈ univ.erase j, (node n j - node n k) := by
  have h1 : ∀ k ∈ univ.erase j, |node n j - node n k| =
      (if k < j then -1 else 1) * (node n j - node n k) := by
    intro k hk
    rcases lt_or_gt_of_ne (ne_of_mem_erase hk) with q | q
    · rw [if_pos q, abs_of_neg (sub_neg.mpr (node_anti n q))]; ring
    · rw [if_neg (not_lt.mpr q.le), abs_of_pos (sub_pos.mpr (node_anti n q))]; ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
  congr 2
  have : (univ.erase j).filter (fun k => k < j) = Iio j := by
    ext k; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  rw [this, Fin.card_Iio]

theorem weight_eq (j : Fin n) :
    nodeWeight (node n) j * ∏ k ∈ univ.erase j, (node n j - node n k) = (-1) ^ j.val := by
  have h0 : ∏ k ∈ univ.erase j, |node n j - node n k| ≠ 0 := prod_ne_zero_iff.mpr fun k hk =>
    abs_ne_zero.mpr (sub_ne_zero.mpr fun e => (ne_of_mem_erase hk) ((node_anti n).injective e).symm)
  have e := prod_abs_sign j
  have s : ((-1 : ℝ) ^ j.val) * (-1) ^ j.val = 1 := by rw [← mul_pow]; simp
  unfold nodeWeight
  rw [prod_inv_distrib, inv_mul_eq_div, div_eq_iff h0, e, ← mul_assoc, s, one_mul]

/-- The polynomial with alternating values, as a positive combination of monic products. -/
theorem P_expand (hn : 0 < n) :
    Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2) =
      ∑ j, C (nodeWeight (node n) j) * ∏ k ∈ univ.erase j, (X - C (node n k)) := by
  have deg1 : (Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2)).degree <
      (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have d1 : (Chebyshev.U ℝ (((m + 1 : ℕ) : ℤ) - 1)).natDegree ≤ m := by
      have := (U_top m).1; rwa [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring]
    have d2 : (Chebyshev.U ℝ (((m + 1 : ℕ) : ℤ) - 2)).natDegree ≤ m := by
      rcases m with _ | m
      · simp [show (((0 + 1 : ℕ) : ℤ) - 2) = -1 by norm_num]
      · have := (U_top m).1
        rw [show (((m + 1 + 1 : ℕ) : ℤ) - 2) = (m : ℤ) by push_cast; ring]; omega
    have := (natDegree_sub_le _ _).trans (max_le d1 d2)
    exact_mod_cast Nat.lt_succ_of_le this
  have deg2 : (∑ j, C (nodeWeight (node n) j) * ∏ k ∈ univ.erase j, (X - C (node n k))).degree <
      (univ : Finset (Fin n)).card := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    intro j _
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have : (C (nodeWeight (node n) j) * ∏ k ∈ univ.erase j, (X - C (node n k))).natDegree ≤ n - 1 := by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : (C (nodeWeight (node n) j) *
      ∏ k ∈ univ.erase j, (X - C (node n k))).natDegree < n)
  refine eq_of_degrees_lt_of_eval_index_eq univ (node_anti n).injective.injOn deg1 deg2 ?_
  intro i _
  rw [P_node, eval_finset_sum, sum_eq_single i]
  · rw [eval_mul, eval_C, eval_prod, ← weight_eq i]; simp
  · intro j _ hj
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hj.symm, mem_univ i⟩) (by simp), mul_zero]
  · simp

theorem weight_sum (hn : 0 < n) : ∑ j, nodeWeight (node n) j = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e := congrArg (fun p => p.coeff m) (P_expand hn)
  simp only [finset_sum_coeff, coeff_C_mul, coeff_sub] at e
  have mon : ∀ j : Fin (m + 1), (∏ k ∈ univ.erase j, (X - C (node (m + 1) k))).coeff m = 1 := by
    intro j
    have h1 := monic_prod_of_monic (univ.erase j) (fun k => X - C (node (m + 1) k))
      fun k _ => monic_X_sub_C _
    have h2 : (∏ k ∈ univ.erase j, (X - C (node (m + 1) k))).natDegree = m := by
      rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
    have := h1.coeff_natDegree; rwa [h2] at this
  have c1 : (Chebyshev.U ℝ (((m + 1 : ℕ) : ℤ) - 1)).coeff m = 2 ^ m := by
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring]; exact (U_top m).2
  have c2 : (Chebyshev.U ℝ (((m + 1 : ℕ) : ℤ) - 2)).coeff m = 0 := by
    rcases m with _ | m
    · simp [show (((0 + 1 : ℕ) : ℤ) - 2) = -1 by norm_num]
    · rw [show (((m + 1 + 1 : ℕ) : ℤ) - 2) = (m : ℤ) by push_cast; ring]
      exact coeff_eq_zero_of_natDegree_lt (by have := (U_top m).1; omega)
  simp only [Nat.succ_eq_add_one] at e ⊢
  rw [c1, c2, sum_congr rfl fun j _ => by rw [mon j, mul_one]] at e
  simpa using e.symm

/-- `(X-1) U_{n-1} = 2ⁿ⁻¹ ∏ (X - y_j)`. -/
theorem nodal_eq_U (hn : 0 < n) :
    (X - 1) * Chebyshev.U ℝ ((n : ℤ) - 1) = C (2 ^ (n - 1)) * ∏ j, (X - C (node n j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hU : Chebyshev.U ℝ (((m + 1 : ℕ) : ℤ) - 1) = Chebyshev.U ℝ (m : ℤ) := by
    congr 1; push_cast; ring
  have mon := monic_prod_of_monic univ (fun k => X - C (node (m + 1) k)) fun k _ => monic_X_sub_C _
  have nd : (∏ j, (X - C (node (m + 1) j))).natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
  have top : (∏ j, (X - C (node (m + 1) j))).coeff (m + 1) = 1 := by
    have := mon.coeff_natDegree; rwa [nd] at this
  refine eq_of_degree_sub_lt_of_eval_index_eq univ (node_anti (m + 1)).injective.injOn ?_ ?_
  · rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
    intro k hk
    rw [hU, coeff_sub, coeff_C_mul, sub_mul, one_mul, coeff_sub]
    obtain ⟨u1, u2⟩ := U_top m
    rcases Nat.lt_or_ge (m + 1) k with q | q
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_eq_add_one, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · obtain rfl : k = m + 1 := by omega
      rw [coeff_X_mul, u2, coeff_eq_zero_of_natDegree_lt (by omega), top]; ring
  · intro j _
    rw [eval_mul, eval_mul, eval_prod, prod_eq_zero (mem_univ j) (by simp), mul_zero]
    by_cases hj : j.val = 0
    · have : node (m + 1) j = 1 := by simp [node, hj]
      simp [this]
    · rw [U_node j hj, mul_zero]

theorem deriv_finset_prod {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → ℝ[X]) :
    derivative (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ l ∈ s.erase i, f l) * derivative (f i) :=
  derivative_prod (s := s.val) (f := f)

theorem deriv_prod_eval (y : Fin n → ℝ) (hy : Function.Injective y) (j k : Fin n) :
    (derivative (∏ i ∈ univ.erase j, (X - C (y i)))).eval (y k) =
      if k = j then ∑ i, (∏ l ∈ univ.erase k, (y k - y l)) / (y k - y i)
      else (∏ l ∈ univ.erase k, (y k - y l)) / (y k - y j) := by
  have ne : ∀ i, i ≠ k → y k - y i ≠ 0 := fun i hi => sub_ne_zero.mpr fun e => hi (hy e).symm
  rw [deriv_finset_prod, eval_finset_sum]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  split_ifs with q
  · subst q
    rw [← add_sum_erase univ (fun i => (∏ l ∈ univ.erase k, (y k - y l)) / (y k - y i)) (mem_univ k)]
    simp only [sub_self, div_zero, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [eq_div_iff (ne i (ne_of_mem_erase hi)), mul_comm]
    exact mul_prod_erase _ (fun l => y k - y l) hi
  · rw [sum_eq_single k]
    · rw [eq_div_iff (ne j fun e => q e.symm), mul_comm, erase_right_comm]
      exact mul_prod_erase _ (fun l => y k - y l) (mem_erase.mpr ⟨fun e => q e.symm, mem_univ j⟩)
    · intro i _ hik
      exact prod_eq_zero (mem_erase.mpr ⟨hik.symm, mem_erase.mpr ⟨q, mem_univ k⟩⟩) (sub_self _)
    · intro hk; exact absurd (mem_erase.mpr ⟨q, mem_univ k⟩) hk

/-- First-order condition: the slope is the same at every node but the first. -/
theorem slope_node (k : Fin n) (hk : k.val ≠ 0) : slope (node n) k = -2 ^ (n - 1) := by
  have hn : 0 < n := Fin.pos k
  have inj := (node_anti n).injective
  set Ω : ℝ := ∏ l ∈ univ.erase k, (node n k - node n l) with hΩ
  have Ω0 : Ω ≠ 0 := prod_ne_zero_iff.mpr fun l hl =>
    sub_ne_zero.mpr fun e => (ne_of_mem_erase hl) (inj e).symm
  have id : Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2) =
      Chebyshev.T ℝ n - (X - 1) * Chebyshev.U ℝ ((n : ℤ) - 1) := by
    rw [Chebyshev.T_eq_U_sub_X_mul_U ℝ n, Chebyshev.U_eq ℝ n]; ring
  have d1 : (derivative (Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2))).eval (node n k) =
      -(2 ^ (n - 1) * Ω) := by
    rw [id, derivative_sub, Chebyshev.T_derivative_eq_U, nodal_eq_U hn, derivative_C_mul, eval_sub,
      eval_mul, U_node k hk, eval_mul, eval_C, deriv_finset_prod, eval_finset_sum, sum_eq_single k]
    · simp [eval_prod, hΩ]
    · intro i _ hi
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ k⟩) (by simp), zero_mul]
    · simp
  have d2 : (derivative (Chebyshev.U ℝ ((n : ℤ) - 1) - Chebyshev.U ℝ ((n : ℤ) - 2))).eval (node n k) =
      Ω * slope (node n) k := by
    rw [P_expand hn, derivative_sum, eval_finset_sum]
    simp only [derivative_C_mul, eval_mul, eval_C, deriv_prod_eval (node n) inj]
    have e : ∀ j ∈ (univ : Finset (Fin n)), nodeWeight (node n) j *
        (if k = j then ∑ i, Ω / (node n k - node n i) else Ω / (node n k - node n j)) =
        (if k = j then nodeWeight (node n) k * ∑ i, Ω / (node n k - node n i) else 0) +
          Ω * (nodeWeight (node n) j / (node n k - node n j)) := by
      intro j _
      split_ifs with q
      · subst q; simp
      · ring
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq univ k, if_pos (mem_univ k)]
    unfold slope
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have := d1.symm.trans d2
  apply mul_left_cancel₀ Ω0
  linarith

/-! ### The optimal pattern -/

/-- `δ_j = s (1 - cos(jπ/n))`. -/
noncomputable def pattern (n : ℕ) (s : ℝ) (j : Fin n) : ℝ := s * (1 - Real.cos (j * Real.pi / n))

theorem pattern_mono {s : ℝ} (hs : 0 < s) : StrictMono (pattern n s) := fun i j hij => by
  have := node_anti n hij
  unfold node at this; unfold pattern
  exact mul_lt_mul_of_pos_left (by linarith) hs

theorem pattern_sub (s : ℝ) (j k : Fin n) :
    pattern n s j - pattern n s k = -s * (node n j - node n k) := by
  unfold pattern node; ring

theorem pattern_weight {s : ℝ} (hs : 0 < s) (j : Fin n) :
    nodeWeight (pattern n s) j = (s ^ (n - 1))⁻¹ * nodeWeight (node n) j := by
  unfold nodeWeight
  have : ∀ k ∈ univ.erase j, |pattern n s j - pattern n s k|⁻¹ = s⁻¹ * |node n j - node n k|⁻¹ :=
    fun k _ => by rw [pattern_sub, abs_mul, abs_neg, abs_of_pos hs, mul_inv]
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, inv_pow]

theorem pattern_slope {s : ℝ} (hs : 0 < s) (k : Fin n) :
    slope (pattern n s) k = -(s ^ n)⁻¹ * slope (node n) k := by
  have hn : 0 < n := Fin.pos k
  unfold slope
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pattern_weight hs, pattern_weight hs, pattern_sub, ← mul_add, neg_mul, div_neg, mul_div_mul_comm]
  have : (s ^ (n - 1))⁻¹ / s = (s ^ n)⁻¹ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [this]; ring

/-- **Lemma 5.** With `A sⁿ = 2ⁿ⁻¹ B`, the cost of any offsets `0 ≤ δ_0 < ... < δ_{n-1}` is at least
`n A s`, with equality exactly for `δ_j = s (1 - cos(jπ/n)) = 2 s sin²(jπ/2n)`. -/
theorem optimal_pattern (hn : 0 < n) {A B s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hAB : A * s ^ n = 2 ^ (n - 1) * B) (δ : Fin n → ℝ) (hδ : StrictMono δ) (h0 : 0 ≤ δ ⟨0, hn⟩) :
    n * A * s ≤ patternCost A B δ ∧
      (patternCost A B δ = n * A * s ↔ ∀ j : Fin n, δ j = s * (1 - Real.cos (j * Real.pi / n))) := by
  have hB : 0 < B := by
    have : 0 < 2 ^ (n - 1) * B := by rw [← hAB]; positivity
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  have hp := pattern_mono (n := n) hs
  have sl : ∀ k : Fin n, k ≠ ⟨0, hn⟩ → B * slope (pattern n s) k = A := by
    intro k hk
    rw [pattern_slope hs, slope_node k fun e => hk (Fin.ext e)]
    have : s ^ n ≠ 0 := by positivity
    field_simp; linarith
  have sl0 : B * slope (pattern n s) ⟨0, hn⟩ = -((n : ℝ) - 1) * A := by
    have e := slope_sum (pattern n s)
    rw [← add_sum_erase univ _ (mem_univ ⟨0, hn⟩)] at e
    have e' : B * ∑ k ∈ univ.erase (⟨0, hn⟩ : Fin n), slope (pattern n s) k = (n - 1) * A := by
      rw [mul_sum, sum_congr rfl fun k hk => sl k (ne_of_mem_erase hk), sum_const,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.succ_le_of_lt hn)]; simp
    linear_combination B * e - e'
  have tot : B * ∑ j, nodeWeight (pattern n s) j = A * s := by
    rw [sum_congr rfl fun j _ => pattern_weight hs j, ← mul_sum, weight_sum hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ] at hAB ⊢
    have : s ^ m ≠ 0 := by positivity
    field_simp; linarith
  have lin : ∀ e : Fin n → ℝ, B * ∑ k, e k * slope (pattern n s) k =
      A * ∑ k, e k - n * A * e ⟨0, hn⟩ := by
    intro e
    rw [← add_sum_erase univ _ (mem_univ ⟨0, hn⟩), ← add_sum_erase univ e (mem_univ ⟨0, hn⟩), mul_add,
      mul_sum]
    have : ∀ k ∈ univ.erase (⟨0, hn⟩ : Fin n), B * (e k * slope (pattern n s) k) = A * e k :=
      fun k hk => by rw [mul_left_comm, sl k (ne_of_mem_erase hk), mul_comm]
    rw [sum_congr rfl this, ← mul_sum]
    linear_combination e ⟨0, hn⟩ * sl0
  have t := tangent hδ hp
  have t1 := mul_le_mul_of_nonneg_left t.1 hB.le
  rw [mul_sub, mul_left_comm, tot, lin] at t1
  have nA : 0 ≤ n * A * δ ⟨0, hn⟩ := by positivity
  have ge : n * A * s + n * A * δ ⟨0, hn⟩ ≤ patternCost A B δ := by
    unfold patternCost; linarith
  refine ⟨by linarith, fun e => ?_, fun e => ?_⟩
  · have z : δ ⟨0, hn⟩ = 0 := by
      have : n * A * δ ⟨0, hn⟩ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have eq : ∑ j, nodeWeight δ j =
        n * ∑ j, nodeWeight (pattern n s) j - ∑ k, δ k * slope (pattern n s) k := by
      apply mul_left_cancel₀ hB.ne'
      rw [mul_sub, mul_left_comm, tot, lin, z]
      unfold patternCost at e; linarith
    intro j
    by_cases q : (⟨0, hn⟩ : Fin n) = j
    · rw [← q, z]; simp
    · have := t.2 eq j ⟨0, hn⟩ q
      rw [z] at this
      have p0 : pattern n s ⟨0, hn⟩ = 0 := by simp [pattern]
      rw [p0, sub_zero, sub_zero] at this
      exact this
  · have : δ = pattern n s := funext e
    subst this
    have k := tangent_key (pattern n s) (pattern n s)
    have one : ∀ j ∈ (univ : Finset (Fin n)), nodeWeight (pattern n s) j * (1 + ∑ k ∈ univ.erase j,
        (1 - (pattern n s j - pattern n s k) / (pattern n s j - pattern n s k))) =
        nodeWeight (pattern n s) j := by
      intro j _
      rw [sum_eq_zero, add_zero, mul_one]
      intro k hk
      rw [div_self, sub_self]
      exact sub_ne_zero.mpr fun e => (ne_of_mem_erase hk) (hp.injective e).symm
    rw [sum_congr rfl one] at k
    have k' := congrArg (fun z => B * z) k
    simp only [mul_sub] at k'
    rw [mul_left_comm, tot, lin] at k'
    have p0 : pattern n s ⟨0, hn⟩ = 0 := by simp [pattern]
    rw [p0] at k'
    unfold patternCost; linarith

end RheoOED
