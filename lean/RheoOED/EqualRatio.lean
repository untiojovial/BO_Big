import Mathlib
/-!
# The loss factor of equal gaps

`R_n = (n/2) (2/n!)^{1/n}` stays below `e/2` and tends to `e/2`.
-/
open Filter Topology Real
namespace RheoOED

noncomputable def equalRatio (n : ℕ) : ℝ := n / 2 * (2 / n.factorial) ^ (1 / (n : ℝ))

theorem equalRatio_pos {n : ℕ} (hn : 0 < n) : 0 < equalRatio n := by unfold equalRatio; positivity

theorem equalRatio_pow {n : ℕ} (hn : 0 < n) : equalRatio n ^ n = (n / 2) ^ n * (2 / n.factorial) := by
  unfold equalRatio
  rw [mul_pow, one_div, rpow_inv_natCast_pow (by positivity) hn.ne']

/-- `R_n = (e/2) x_n^{1/n}` with `x_n = 2 / (√(2n) S_n)`, `S_n` Stirling's sequence. -/
theorem equalRatio_eq {n : ℕ} (hn : 0 < n) :
    equalRatio n = exp 1 / 2 * (2 / (√(2 * n) * Stirling.stirlingSeq n)) ^ (1 / (n : ℝ)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (pow_left_inj₀ (equalRatio_pos hn).le (by unfold Stirling.stirlingSeq; positivity) hn.ne').1 ?_
  rw [equalRatio_pow hn, mul_pow, one_div, rpow_inv_natCast_pow (by unfold Stirling.stirlingSeq; positivity) hn.ne']
  unfold Stirling.stirlingSeq
  have : √(2 * (n : ℝ)) ≠ 0 := by positivity
  have := exp_pos 1
  rw [div_pow, div_pow, div_pow]; field_simp; ring

theorem stirling_ge {n : ℕ} (hn : 0 < n) : √π ≤ Stirling.stirlingSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Stirling.stirlingSeq'_antitone.le_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).2 Stirling.tendsto_stirlingSeq_sqrt_pi) m

theorem equalRatio_lt {n : ℕ} (hn : 0 < n) : equalRatio n < exp 1 / 2 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have s := stirling_ge hn
  have p : 0 < √π := by positivity
  rw [equalRatio_eq hn]
  refine mul_lt_of_lt_one_right (by positivity) (rpow_lt_one (by have := p.trans_le s; positivity) ?_ (by positivity))
  rw [div_lt_one (by have := p.trans_le s; positivity)]
  have h1 : (2 : ℝ) < √(2 * n) * √π := by
    rw [← sqrt_mul (by positivity)]
    refine lt_sqrt_of_sq_lt ?_
    nlinarith [pi_gt_three]
  exact h1.trans_le (mul_le_mul_of_nonneg_left s (sqrt_nonneg _))

theorem equalRatio_tendsto : Tendsto equalRatio atTop (𝓝 (exp 1 / 2)) := by
  have l1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / (n : ℝ)))⁻¹) atTop (𝓝 1) := by
    have := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).inv₀ one_ne_zero
    rw [inv_one] at this; exact this
  have l2 := l1.const_mul (exp 1 / 2)
  rw [mul_one] at l2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l2 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have n0 : 0 < n := by omega
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have s0 : 0 < Stirling.stirlingSeq n := (by positivity : 0 < √π).trans_le (stirling_ge n0)
    rw [equalRatio_eq n0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← inv_rpow (by positivity)]
    refine rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    -- `√(2n) S_n ≤ √(2n) S_1 = e √n ≤ 2 n`
    have a : Stirling.stirlingSeq n ≤ exp 1 / √2 := by
      rw [← Stirling.stirlingSeq_one]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    refine (mul_le_mul_of_nonneg_left a (sqrt_nonneg _)).trans ?_
    rw [sqrt_mul zero_le_two]
    have s2 : √2 ≠ 0 := by positivity
    have e : √2 * √(n : ℝ) * (exp 1 / √2) = exp 1 * √n := by field_simp; ring
    rw [e]
    have sn := sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have : exp 1 ≤ 2 * √n := by
      have h1 : (1.4 : ℝ) ≤ √n := le_sqrt_of_sq_le (by norm_num; linarith)
      have := exp_one_lt_d9; linarith
    nlinarith [sqrt_nonneg (n : ℝ)]
  · filter_upwards [eventually_ge_atTop 1] with n hn using (equalRatio_lt hn).le

/-- The values quoted in the paper: `1.040`, `1.075`, `1.102`. -/
theorem equalRatio_values : |equalRatio 3 - 1.040| < 0.0005 ∧ |equalRatio 4 - 1.075| < 0.0005 ∧
    |equalRatio 5 - 1.102| < 0.0005 := by
  have key : ∀ (n : ℕ) (x q : ℝ), 0 < n → equalRatio n ^ n = q → (x - 0.0005) ^ n < q → q < (x + 0.0005) ^ n →
      0 < x → |equalRatio n - x| < 0.0005 := by
    intro n x q hn hq h1 h2 hx
    rw [← hq] at h1 h2
    have a := lt_of_pow_lt_pow_left₀ n (equalRatio_pos hn).le h1
    have b := lt_of_pow_lt_pow_left₀ n (by linarith) h2
    rw [abs_lt]; constructor <;> linarith
  refine ⟨key 3 _ _ (by norm_num) (equalRatio_pow (by norm_num)) ?_ ?_ (by norm_num),
    key 4 _ _ (by norm_num) (equalRatio_pow (by norm_num)) ?_ ?_ (by norm_num),
    key 5 _ _ (by norm_num) (equalRatio_pow (by norm_num)) ?_ ?_ (by norm_num)⟩ <;>
  norm_num [Nat.factorial]
end RheoOED
