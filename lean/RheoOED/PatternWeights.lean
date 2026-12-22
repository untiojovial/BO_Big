import RheoOED.Law
/-!
# The weights of the optimal pattern

At `δ_j = s (1 - cos (jπ/n))` the numbers `∏_{k≠j} |δ_j - δ_k|⁻¹` are proportional to `1/n` for `j = 0` and
`(2/n) cos² (jπ/2n)` for `j ≥ 1`. These are the optimal fractions of repetitions.
-/
open Polynomial Finset
namespace RheoOED

variable {n : ℕ}

/-- Optimal fraction of the readings spent at the `j`-th setting. -/
noncomputable def optWeight (n : ℕ) (j : Fin n) : ℝ :=
  if j.val = 0 then 1 / n else 2 / n * Real.cos (j * Real.pi / (2 * n)) ^ 2

theorem U_deriv_node (hn : 0 < n) (j : Fin n) : (n : ℝ) * (-1) ^ j.val =
    node n j * (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (node n j) -
      (1 - node n j ^ 2) * (derivative (Chebyshev.U ℝ ((n : ℤ) - 1))).eval (node n j) := by
  have e := congrArg (Polynomial.eval (node n j)) (Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) ((n : ℤ) - 1))
  have T : (Chebyshev.T ℝ n).eval (node n j) = (-1) ^ j.val := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    unfold node
    rw [Chebyshev.T_real_cos, show ((n : ℤ) : ℝ) * (j * Real.pi / n) = j * Real.pi by push_cast; field_simp]
    simpa using Real.cos_nat_mul_pi_sub 0 j.val
  rw [sub_add_cancel] at e
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_add, T] at e
  rw [← e]; simp

theorem nodal_deriv (hn : 0 < n) (j : Fin n) : (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (node n j) +
    (node n j - 1) * (derivative (Chebyshev.U ℝ ((n : ℤ) - 1))).eval (node n j) =
      2 ^ (n - 1) * ∏ k ∈ univ.erase j, (node n j - node n k) := by
  have e := congrArg (fun p => (derivative p).eval (node n j)) (nodal_eq_U hn)
  have l := Lagrange.eval_nodal_derivative_eval_node_eq (v := node n) (mem_univ j)
  unfold Lagrange.nodal at l
  simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, derivative_one, eval_add, eval_mul, eval_sub,
    eval_X, eval_one, eval_C, zero_mul, zero_add, sub_zero, one_mul, l] at e
  rw [e, eval_prod]; simp

theorem node_weight (hn : 0 < n) (j : Fin n) : nodeWeight (node n) j = 2 ^ (n - 1) * optWeight n j := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have h1 := U_deriv_node hn j
  have h2 := nodal_deriv hn j
  have h3 := weight_eq j
  have sq : ((-1 : ℝ) ^ j.val) * (-1) ^ j.val = 1 := by rw [← mul_pow]; simp
  have p2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  generalize ∏ k ∈ univ.erase j, (node n j - node n k) = Q at *
  generalize (derivative (Chebyshev.U ℝ ((n : ℤ) - 1))).eval (node n j) = D at *
  unfold optWeight
  by_cases hj : j.val = 0
  · have y : node n j = 1 := by unfold node; simp [hj]
    rw [y] at h1 h2
    rw [if_pos hj]
    rw [hj] at h1 h3
    have hQ : 2 ^ (n - 1) * Q = n := by rw [← h2]; linarith
    have : nodeWeight (node n) j * (2 ^ (n - 1) * Q) = 2 ^ (n - 1) := by linear_combination 2 ^ (n - 1) * h3
    rw [hQ] at this; rw [← this]; field_simp
  · rw [U_node j hj] at h1 h2
    rw [if_neg hj]
    have c2 : 2 * Real.cos (j * Real.pi / (2 * n)) ^ 2 = 1 + node n j := by
      unfold node
      rw [show (j : ℝ) * Real.pi / n = 2 * (j * Real.pi / (2 * n)) by field_simp; ring, Real.cos_two_mul]; ring
    have e : nodeWeight (node n) j * (n * (-1) ^ j.val) = 2 ^ (n - 1) * (1 + node n j) * (-1) ^ j.val := by
      linear_combination nodeWeight (node n) j * h1 + (1 + node n j) * nodeWeight (node n) j * h2 +
        (1 + node n j) * 2 ^ (n - 1) * h3
    have e' : nodeWeight (node n) j * n = 2 ^ (n - 1) * (1 + node n j) := by
      linear_combination (-1) ^ j.val * e + (2 ^ (n - 1) * (1 + node n j) - nodeWeight (node n) j * n) * sq
    rw [← c2] at e'
    rw [eq_comm, ← mul_right_cancel_iff_of_pos (show (0:ℝ) < n by positivity), e']; field_simp

theorem optWeight_sum (hn : 0 < n) : ∑ j, optWeight n j = 1 := by
  have := weight_sum hn
  simp only [node_weight hn] at this
  rw [← mul_sum] at this
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (n - 1) ≠ 0) (this.trans (mul_one _).symm)

theorem nodeWeight_pos' (j : Fin n) : 0 < nodeWeight (node n) j :=
  prod_pos fun _ hk => inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr
    fun e => (ne_of_mem_erase hk) ((node_anti n).injective e).symm))

theorem optWeight_pos (hn : 0 < n) (j : Fin n) : 0 < optWeight n j := by
  have := nodeWeight_pos' (n := n) j
  rw [node_weight hn] at this
  exact (pos_iff_pos_of_mul_pos this).1 (by positivity)

/-- **Lemma 5, weights.** At the optimal pattern the shares are `optWeight`. -/
theorem pattern_shares (hn : 0 < n) {s : ℝ} (hs : 0 < s) (j : Fin n) :
    nodeWeight (pattern n s) j / ∑ i, nodeWeight (pattern n s) i = optWeight n j := by
  simp only [pattern_weight hs]
  rw [← mul_sum, weight_sum hn, node_weight hn]; field_simp
end RheoOED
