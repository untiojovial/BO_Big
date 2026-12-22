import RheoOED.Modulus
/-!
# The error of `2^i V` as an approximation of `log (2/c_i)`
-/
open Real Set
namespace RheoOED

variable {c u : ℝ}

theorem slitA_one_le (h0 : 0 < c) (h1 : c < 1) : slitA c 1 ≤ 2 * √(2 / c) := by
  have s1 : √(1 ^ 2 - c ^ 2) ≤ 1 := by rw [sqrt_le_one]; nlinarith
  have s0 := sqrt_nonneg ((1 : ℝ) ^ 2 - c ^ 2)
  have a : slitA c 1 ≤ log (2 / c) := by
    unfold slitA
    refine log_le_log (by positivity) ?_
    gcongr; linarith
  have p : 0 < √(2 / c) := sqrt_pos.2 (by positivity)
  have b : log (2 / c) = 2 * log √(2 / c) := by
    conv_lhs => rw [← sq_sqrt (show 0 ≤ 2 / c by positivity), log_pow]
    norm_num
  have := log_le_sub_one_of_pos p
  linarith

/-- `log((1+√(1-c_i²))/c_i)` is `2^i V` and `slitA c_i u_i` is `γ 2^i V`, up to a summable error. -/
theorem modulus_error (h0 : 0 < c) (h1 : c < 1) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ i, |slitA (slitSeq c i) 1 - 2 ^ i * slitV c| ≤ C * √c ^ i) ∧
    ∀ u, c < u → u < 1 → ∀ i,
      |slitA (slitSeq c i) (posSeq c u i) - slitG c u * (2 ^ i * slitV c)| ≤ C * √c ^ i := by
  set w := √(1 - c ^ 2) with hw
  have w0 : 0 < w := sqrt_pos.2 (by nlinarith)
  have main : ∀ i, ∃ J K : ℝ, 0 ≤ J ∧ 0 ≤ K ∧ K ≤ 1 ∧ 4 * K * J ≤ 16 / w * √c ^ i ∧
      J = slitF (slitSeq c i) 1 ∧ K = slitSeq c i := by
    intro i
    obtain ⟨a, b, d⟩ := slitSeq_mem h0 h1 i
    refine ⟨_, _, (slitF_one_pos a b).le, a.le, b.le, ?_, rfl, rfl⟩
    set k := slitSeq c i
    have kc : k ≤ c := d.trans (pow_le_of_le_one h0.le h1.le (by omega))
    have wk : w ≤ √(1 - k ^ 2) := sqrt_le_sqrt (by nlinarith)
    have J0 := slitF_one_pos a b
    have b2 := (slitF_bounds a b (u := 1) ⟨b.le, le_rfl⟩).2
    have b3 : w * slitF k 1 ≤ 2 * √(2 / k) :=
      (mul_le_mul_of_nonneg_right wk J0.le).trans (b2.trans (slitA_one_le a b))
    have sk : √k ≤ √c ^ i := by
      have : √k ≤ √(c ^ (i + 1)) := sqrt_le_sqrt d
      have e : √(c ^ (i + 1)) = √c ^ (i + 1) := by
        rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm (i + 1), pow_mul,
          sq_sqrt h0.le]
      rw [e, pow_succ] at this
      have c1 : √c ≤ 1 := by rw [sqrt_le_one]; exact h1.le
      exact this.trans (mul_le_of_le_one_right (by positivity) c1)
    have e : k * √(2 / k) = √2 * √k := by
      rw [sqrt_div (by norm_num)]
      have := (sqrt_pos.2 a).ne'
      field_simp
      rw [mul_assoc, mul_self_sqrt a.le, mul_comm]
    have s2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have : w * (4 * k * slitF k 1) ≤ 16 * √c ^ i := by
      calc w * (4 * k * slitF k 1) = 4 * k * (w * slitF k 1) := by ring
        _ ≤ 4 * k * (2 * √(2 / k)) := mul_le_mul_of_nonneg_left b3 (by positivity)
        _ = 8 * (√2 * √k) := by rw [← e]; ring
        _ ≤ 8 * (2 * √c ^ i) := by gcongr
        _ = _ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ w0]; linarith
  refine ⟨16 / w, by positivity, fun i => ?_, fun u hu hu1 i => ?_⟩
  · obtain ⟨J, K, J0, K0, K1, hJK, hJ, hK⟩ := main i
    refine le_trans ?_ hJK
    obtain ⟨a, b, d⟩ := slitSeq_mem h0 h1 i
    obtain ⟨b1, b2⟩ := slitF_bounds a b (u := 1) ⟨b.le, le_rfl⟩
    obtain ⟨v1, v2⟩ := slitV_bounds a b
    rw [slitV_seq h0 h1] at v1 v2
    rw [← hJ, ← hK] at b1 b2 v1 v2
    have s : 1 - K ≤ √(1 - K ^ 2) := by
      apply le_sqrt_of_sq_le; nlinarith
    have b3 := mul_le_mul_of_nonneg_right s J0
    rw [← hK, abs_le]
    have t1 : K ^ 2 * J ≤ K * J := mul_le_mul_of_nonneg_right (by nlinarith) J0
    have t2 : 0 ≤ K ^ 2 * J := by positivity
    have t3 : 0 ≤ K * J := by positivity
    ring_nf at v1 v2 b1 b2 b3 t1 t2 t3 ⊢
    constructor <;> linarith
  · obtain ⟨J, K, J0, K0, K1, hJK, hJ, hK⟩ := main i
    refine le_trans ?_ hJK
    obtain ⟨g0, g1⟩ := slitG_mem h0 h1 hu hu1
    set g := slitG c u
    obtain ⟨a, b, d⟩ := slitSeq_mem h0 h1 i
    obtain ⟨p, q⟩ := posSeq_mem h0 h1 hu hu1 i
    obtain ⟨b1, b2⟩ := slitF_bounds a b (u := posSeq c u i) ⟨p.le, q.le⟩
    obtain ⟨v1, v2⟩ := slitV_bounds a b
    rw [slitV_seq h0 h1] at v1 v2
    rw [slitF_seq h0 h1 hu hu1] at b1 b2
    rw [← hJ, ← hK] at b1 b2 v1 v2
    have s : 1 - K ≤ √(1 - K ^ 2) := by
      apply le_sqrt_of_sq_le; nlinarith
    have gJ : 0 ≤ g * J := by positivity
    have b3 := mul_le_mul_of_nonneg_right s gJ
    have v3 := mul_le_mul_of_nonneg_left v1 g0.le
    have v4 := mul_le_mul_of_nonneg_left v2 g0.le
    rw [← hK, abs_le]
    have t1 : K ^ 2 * (g * J) ≤ K * (g * J) := mul_le_mul_of_nonneg_right (by nlinarith) gJ
    have t2 : 0 ≤ K ^ 2 * (g * J) := by positivity
    have t3 : K * (g * J) ≤ K * J := by
      have : g * J ≤ J := mul_le_of_le_one_left J0 g1
      exact mul_le_mul_of_nonneg_left this K0
    have t4 : 0 ≤ K * (g * J) := by positivity
    generalize slitA K (posSeq c u i) = A at *
    generalize √(1 - K ^ 2) = R at *
    generalize 2 ^ i * slitV c = V at *
    ring_nf at v3 v4 b1 b2 b3 t1 t2 t3 t4 ⊢
    constructor <;> linarith

/-- Sums over a set of steps. -/
theorem modulus_sum (h0 : 0 < c) (h1 : c < 1) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ s : Finset ℕ, |∑ i ∈ s, slitA (slitSeq c i) 1 - (∑ i ∈ s, 2 ^ i : ℕ) * slitV c| ≤ C) ∧
    ∀ u, c < u → u < 1 → ∀ s : Finset ℕ,
      |∑ i ∈ s, slitA (slitSeq c i) (posSeq c u i) - slitG c u * ((∑ i ∈ s, 2 ^ i : ℕ) * slitV c)|
        ≤ C := by
  obtain ⟨C, C0, H1, H2⟩ := modulus_error h0 h1
  have r0 : 0 ≤ √c := sqrt_nonneg c
  have r1 : √c < 1 := by rw [sqrt_lt' one_pos]; linarith
  have geo : ∀ s : Finset ℕ, ∑ i ∈ s, C * √c ^ i ≤ C * (1 - √c)⁻¹ := fun s => by
    rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one r0 r1]
    exact mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one r0 r1).sum_le_tsum s fun i _ => by positivity) C0
  refine ⟨C * (1 - √c)⁻¹, mul_nonneg C0 (inv_nonneg.2 (by linarith)), fun s => ?_,
    fun u hu hu1 s => ?_⟩
  · refine le_trans ?_ (geo s)
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => H1 i)
  · refine le_trans ?_ (geo s)
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => H2 u hu hu1 i)
end RheoOED
