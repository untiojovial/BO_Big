import RheoOED.ClarkRule
/-!
# The ambiguity of the optimal design
-/
open Finset
namespace RheoOED

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

theorem blR_abs (hp : ∀ i, 0 < p i ∧ p i < 1) {q : ℝ} (h1 : -1 < q) (h2 : q < 1) : |blR p q| ≤ 1 := by
  rw [blR, abs_prod]
  refine prod_le_one (fun i _ => abs_nonneg _) fun i _ => ?_
  obtain ⟨a, b⟩ := hp i
  have : 0 < 1 - p i * q := by nlinarith
  rw [abs_div, abs_of_pos this, div_le_one this, abs_le]
  constructor <;> nlinarith

/-- The rate `r > 0` is `2wq/(1-q²)` for one `q ∈ (0,1)`. -/
noncomputable def halfTan (w r : ℝ) : ℝ := (√(r ^ 2 + w ^ 2) - w) / r

theorem halfTan_spec {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    0 < halfTan w r ∧ halfTan w r < 1 ∧ 2 * w * halfTan w r / (1 - halfTan w r ^ 2) = r := by
  have s := Real.sq_sqrt (show 0 ≤ r ^ 2 + w ^ 2 by positivity)
  have s0 := Real.sqrt_nonneg (r ^ 2 + w ^ 2)
  set R := √(r ^ 2 + w ^ 2)
  have h1 : w < R := by nlinarith
  have h2 : R < w + r := by nlinarith
  have p0 : 0 < halfTan w r := div_pos (by linarith) hr
  have p1 : halfTan w r < 1 := by unfold halfTan; rw [div_lt_one hr]; linarith
  refine ⟨p0, p1, ?_⟩
  have h3 : 0 < 1 - halfTan w r ^ 2 := by nlinarith
  rw [div_eq_iff h3.ne']
  have e : halfTan w r = (R - w) / r := rfl
  rw [e]; clear_value R
  field_simp
  linear_combination r ^ 2 * s

/-- **The design bound.** If `|∏ (p_i-q)/(1-p_i q)| ≤ E` on the band, then `m` frequencies above `w`
have ambiguity at most `(2E+4ε)/∏ p_i`. -/
theorem design_bound (hp : ∀ i, 0 < p i ∧ p i < 1) {a b w E : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hE : 0 < E) {m n : ℕ} (hm : Fintype.card ι = 2 * m) (hn : m ≤ n)
    (H : ∀ r, a ≤ r → r ≤ b → |blR p (halfTan w r)| ≤ E) :
    ∃ ω : Fin n → ℝ, (∀ j, w ≤ ω j) ∧ ∀ ε, 0 ≤ ε → ∀ d ∈ ambiguitySet a b ω ε,
      (∏ i, p i) * d ≤ 2 * E + 4 * ε := by
  obtain ⟨ω, c, α, β, h1, h2, h3⟩ := design_rule hp hw hm hn
  refine ⟨ω, h1, fun ε hε d hd => ?_⟩
  have hω : ∀ j, 0 < ω j := fun j => hw.trans_le (h1 j)
  have z : comb ω c α β 0 = ∏ i, p i := by
    have := h3 0 le_rfl one_pos
    simpa [blR] using this
  have bd : ∀ r, a ≤ r → r ≤ b → |comb ω c α β r| ≤ E := fun r r1 r2 => by
    obtain ⟨q0, q1, e⟩ := halfTan_spec hw (ha.trans_le r1)
    have := H r r1 r2
    have k := h3 _ q0.le q1
    rw [e] at k
    set q := halfTan w r
    have b1 := blR_abs hp (q := q) (by linarith) q1
    have b2 := blR_abs hp (q := -q) (by linarith) (by linarith)
    have b3 : blR p q * blR p (-q) ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_one₀ b1 (abs_nonneg _) b2
    have q2 : 0 < 1 - q ^ 2 := by nlinarith
    have q3 : 1 - q ^ 2 ≤ 1 - q ^ 2 * (blR p q * blR p (-q)) := by nlinarith [sq_nonneg q]
    rw [k, abs_div, abs_mul, abs_of_pos q2, abs_of_pos (q2.trans_le q3), div_le_iff₀ (q2.trans_le q3)]
    calc (1 - q ^ 2) * |blR p q| ≤ (1 - q ^ 2) * E := mul_le_mul_of_nonneg_left this q2.le
      _ ≤ E * _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left q3 hE.le
  have k : ∀ r, comb ω (1 / 2 + 1 / (2 * E) * c) (fun j => 1 / (2 * E) * α j)
      (fun j => 1 / (2 * E) * β j) r = 1 / 2 + 1 / (2 * E) * comb ω c α β r := fun r => by
    unfold comb; rw [mul_add, mul_sum, add_assoc]; congr 2
    exact sum_congr rfl fun j _ => by ring
  have u := ambiguity_upper ha ω hω (1 / 2 + 1 / (2 * E) * c) (1 / 2 + 1 / (2 * E) * ∏ i, p i) ε
    (fun j => 1 / (2 * E) * α j) (fun j => 1 / (2 * E) * β j) (by rw [k, z]) (fun r r1 r2 => by
      rw [k]
      have := abs_le.1 (bd r r1 r2)
      have e1 : 1 / (2 * E) * comb ω c α β r = comb ω c α β r / (2 * E) := by ring
      rw [e1]
      have l1 : -(1 / 2) ≤ comb ω c α β r / (2 * E) := by rw [le_div_iff₀ (by positivity)]; linarith
      have l2 : comb ω c α β r / (2 * E) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      constructor <;> linarith) hd
  have e2 : ∑ j, (|1 / (2 * E) * α j| + |1 / (2 * E) * β j|) = 1 / (2 * E) * ∑ j, (|α j| + |β j|) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / (2 * E) by positivity)]; ring
  rw [e2] at u
  rcases le_or_lt 0 d with hd0 | hd0
  · have u1 : 1 / (2 * E) * ((∏ i, p i) * d) ≤ 1 / (2 * E) * (2 * E + 4 * ε) := by
      have t : 2 * ε * (1 / (2 * E) * ∑ j, (|α j| + |β j|)) ≤ 2 * ε * (1 / (2 * E) * 2) := by gcongr
      have t2 : 1 / (2 * E) * (2 * E) = 1 := by field_simp
      nlinarith
    exact le_of_mul_le_mul_left u1 (by positivity)
  · have : 0 < ∏ i, p i := prod_pos fun i _ => (hp i).1
    nlinarith
end RheoOED
