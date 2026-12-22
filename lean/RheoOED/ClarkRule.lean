import RheoOED.ClarkSym
import RheoOED.Material
/-!
# The rule of the optimal design

For an even number `2m` of points `p_i ∈ (0,1)`, there are `m` frequencies and a rule on them whose
coefficients add up to at most two and which equals `∏ p_i` at the zero rate and at most
`∏ |p_i-q|/(1-p_i q)` at the rate `2wq/(1-q²)`.
-/
open Polynomial Finset Complex ComplexConjugate
namespace RheoOED

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- The real product. -/
noncomputable def blR (p : ι → ℝ) (q : ℝ) : ℝ := ∏ i, (p i - q) / (1 - p i * q)

theorem bl_ofReal (q : ℝ) : bl p (q : ℂ) = (blR p q : ℝ) := by simp [bl, blR]

/-- The sum over the four nodes of one frequency. -/
theorem quad_sum {σ e : ℂ} (hσ : ‖σ‖ = 1) (hi : 0 < σ.im) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    {w : ℝ} (hw : 0 < w) :
    (e / (σ - q) + conj e / (σ + q)) + (conj e / (conj σ - q) + e / (conj σ + q)) =
      ((4 * σ.re / (1 - q ^ 2) * (e.re * ((w / σ.im) ^ 2 / ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / σ.im) ^ 2)) +
        e.im * ((w / σ.im) * (2 * w * q / (1 - q ^ 2)) /
          ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / σ.im) ^ 2))) : ℝ) : ℂ) := by
  have xy : σ.re ^ 2 + σ.im ^ 2 = 1 := by
    have := Complex.sq_norm σ; rw [hσ, normSq_apply] at this; nlinarith
  set x := σ.re
  set y := σ.im
  have hq : 0 < 1 - q ^ 2 := by nlinarith
  have e1 : conj e / (conj σ - q) + e / (conj σ + q) = conj (e / (σ - q) + conj e / (σ + q)) := by
    simp
  rw [e1, Complex.add_conj]
  congr 1
  have n1 : 0 < (x - q) ^ 2 + y ^ 2 := by positivity
  have n2 : 0 < (x + q) ^ 2 + y ^ 2 := by positivity
  have r1 : (e / (σ - q)).re = (e.re * (x - q) + e.im * y) / ((x - q) ^ 2 + y ^ 2) := by
    rw [Complex.div_re, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    rw [← add_div]; congr 1; ring
  have r2 : (conj e / (σ + q)).re = (e.re * (x + q) - e.im * y) / ((x + q) ^ 2 + y ^ 2) := by
    rw [Complex.div_re, normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero, conj_re, conj_im]
    rw [← add_div]; congr 1
    · ring
    · ring
  have D : ((x - q) ^ 2 + y ^ 2) * ((x + q) ^ 2 + y ^ 2) = (1 - q ^ 2) ^ 2 + 4 * q ^ 2 * y ^ 2 := by
    have : x ^ 2 = 1 - y ^ 2 := by linarith
    linear_combination (x ^ 2 + y ^ 2 + 1 + 2 * q ^ 2 - 4 * q ^ 2) * xy
  have D0 : 0 < (1 - q ^ 2) ^ 2 + 4 * q ^ 2 * y ^ 2 := by positivity
  have k1 : (w / y) ^ 2 / ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / y) ^ 2) =
      (1 - q ^ 2) ^ 2 / ((1 - q ^ 2) ^ 2 + 4 * q ^ 2 * y ^ 2) := by
    rw [div_eq_div_iff (by positivity) D0.ne']
    field_simp; ring
  have k2 : (w / y) * (2 * w * q / (1 - q ^ 2)) / ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / y) ^ 2) =
      2 * q * y * (1 - q ^ 2) / ((1 - q ^ 2) ^ 2 + 4 * q ^ 2 * y ^ 2) := by
    rw [div_eq_div_iff (by positivity) D0.ne']
    field_simp; ring
  have num : (e.re * (x - q) + e.im * y) * ((x + q) ^ 2 + y ^ 2) +
      ((x - q) ^ 2 + y ^ 2) * (e.re * (x + q) - e.im * y) =
      2 * e.re * x * (1 - q ^ 2) + 4 * e.im * x * y * q := by
    linear_combination (2 * e.re * x) * xy
  rw [add_re, r1, r2, k1, k2, div_add_div _ _ n1.ne' n2.ne', D, num]
  field_simp; ring

theorem pad_sum {k n : ℕ} (hk : k ≤ n) (g : Fin k → ℝ) :
    ∑ j : Fin n, (if h : (j : ℕ) < k then g ⟨j, h⟩ else 0) = ∑ j, g j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.sum_univ_add]
  simp

variable (hp : ∀ i, 0 < p i ∧ p i < 1)
include hp

/-- The partial fractions of the rule. -/
theorem rule_fractions (he : Even (Fintype.card ι)) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    (((1 - q ^ 2) * blR p q / (1 - q ^ 2 * (blR p q * blR p (-q))) : ℝ) : ℂ) =
      ∑ σ ∈ cN (fun i => p i ^ 2),
        ((1 - q ^ 2) / cL (fun i => p i ^ 2) σ : ℝ) * (σ * bl p σ / (σ - q)) := by
  have nq : ‖(q : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg q0]; exact q1.le
  have hs := sq_mem hp
  have Pq : (cP fun i => p i ^ 2).eval (q : ℂ) ≠ 0 := fun h => by
    have := cP_root_norm hs h
    rw [Complex.norm_real, Real.norm_of_nonneg q0] at this; linarith
  have Wq : (cW fun i => p i ^ 2).eval (q : ℂ) ≠ 0 := by
    rw [cW, eval_prod]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    have : ‖(q : ℂ) ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nq
    simpa using (lin_ne (hs i) this).1
  have e := bl_mul_neg hp he nq
  have f := cP_fractions hs (cG p) (by have := cG_deg (p := p); omega) Pq
  rw [cG_eval hp nq] at f
  have l : (((1 - q ^ 2) * blR p q / (1 - q ^ 2 * (blR p q * blR p (-q))) : ℝ) : ℂ) =
      -(1 - q ^ 2) * (bl p q * (cW fun i => p i ^ 2).eval (q : ℂ) / (cP fun i => p i ^ 2).eval (q : ℂ)) := by
    have b2 : bl p (-(q : ℂ)) = (blR p (-q) : ℝ) := by rw [← bl_ofReal]; simp
    rw [e] at Pq ⊢
    have h2 := (mul_ne_zero_iff.1 Pq).2
    rw [bl_ofReal, b2] at *
    push_cast
    have h3 : 1 - (q : ℂ) ^ 2 * ((blR p q : ℂ) * (blR p (-q) : ℂ)) ≠ 0 := by
      intro h; apply h2; linear_combination -h
    field_simp; ring
  rw [l, f, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have r := mem_cN.1 hσ
  have n := cP_root_norm hs r
  have s0 : σ ≠ 0 := by intro h; rw [h] at n; simp at n
  have d := cP_deriv hs r
  have w := cW_ne hs n
  have L : (cL (fun i => p i ^ 2) σ : ℂ) ≠ 0 := by
    have := cL_ge hs σ; exact_mod_cast (by linarith : cL (fun i => p i ^ 2) σ ≠ 0)
  have sq : σ - q ≠ 0 := by
    intro h; rw [sub_eq_zero.1 h] at r; exact Pq r
  have sq' : (q : ℂ) - σ ≠ 0 := by intro h; apply sq; linear_combination -h
  have d' : eval σ (derivative (cP fun i => p i ^ 2)) =
      eval σ (cW fun i => p i ^ 2) * cL (fun i => p i ^ 2) σ / σ := by
    rw [eq_div_iff s0, mul_comm]; exact d
  rw [cG_eval hp n.le, d']
  push_cast
  rw [show (q : ℂ) - σ = -(σ - q) by ring]
  field_simp; ring

theorem design_rule {w : ℝ} (hw : 0 < w) {m n : ℕ} (hm : Fintype.card ι = 2 * m) (hn : m ≤ n) :
    ∃ (ω : Fin n → ℝ) (c : ℝ) (α β : Fin n → ℝ), (∀ j, w ≤ ω j) ∧
      ∑ j, (|α j| + |β j|) ≤ 2 ∧
      ∀ q, 0 ≤ q → q < 1 → comb ω c α β (2 * w * q / (1 - q ^ 2)) =
        (1 - q ^ 2) * blR p q / (1 - q ^ 2 * (blR p q * blR p (-q))) := by
  have he : Even (Fintype.card ι) := ⟨m, by omega⟩
  have hs := sq_mem hp
  set s := fun i => p i ^ 2 with hs'
  have hk : (cQ s).card ≤ n := by
    have : 2 * (cQ s).card = Fintype.card ι := cQ_card hp he
    omega
  let E := (cQ s).equivFin.symm
  let ω : Fin n → ℝ := fun j => if h : (j : ℕ) < (cQ s).card then w / (E ⟨j, h⟩ : ℂ).im else w
  let α : Fin n → ℝ := fun j => if h : (j : ℕ) < (cQ s).card then
    4 / cL s (E ⟨j, h⟩) * ((E ⟨j, h⟩ : ℂ).re * ((E ⟨j, h⟩ : ℂ) * bl p (E ⟨j, h⟩)).re) else 0
  let β : Fin n → ℝ := fun j => if h : (j : ℕ) < (cQ s).card then
    4 / cL s (E ⟨j, h⟩) * ((E ⟨j, h⟩ : ℂ).re * ((E ⟨j, h⟩ : ℂ) * bl p (E ⟨j, h⟩)).im) else 0
  have hQ : ∀ σ ∈ cQ s, σ ∈ cN s ∧ 0 < σ.re ∧ 0 < σ.im ∧ ‖σ‖ = 1 := fun σ h => by
    rw [cQ, mem_filter] at h
    exact ⟨h.1, h.2.1, h.2.2, (bl_node hp he h.1).1⟩
  have transfer : ∀ g : ℂ → ℝ, ∑ j : Fin (cQ s).card, g (E j) = ∑ σ ∈ cQ s, g σ := fun g => by
    rw [← sum_coe_sort (cQ s) g]
    exact Equiv.sum_comp E fun σ : cQ s => g σ
  refine ⟨ω, 2 / cL s 1, α, β, fun j => ?_, ?_, fun q q0 q1 => ?_⟩
  · simp only [ω]
    split_ifs with h
    · obtain ⟨-, -, h3, h4⟩ := hQ _ (E ⟨j, h⟩).2
      rw [le_div_iff₀ h3]
      have := Complex.abs_im_le_norm (E ⟨j, h⟩ : ℂ)
      rw [h4, abs_of_pos h3] at this
      nlinarith
    · exact le_rfl
  · have : ∀ j : Fin n, |α j| + |β j| ≤ if h : (j : ℕ) < (cQ s).card then 2 * (4 / cL s (E ⟨j, h⟩)) else 0 := by
      intro j
      simp only [α, β]
      split_ifs with h
      · obtain ⟨h1, h2, h3, h4⟩ := hQ _ (E ⟨j, h⟩).2
        set σ : ℂ := ((E ⟨(j : ℕ), h⟩ : cQ s) : ℂ)
        have L := cL_ge hs σ
        have L0 : 0 < 4 / cL s σ := by positivity
        have ne : ‖σ * bl p σ‖ = 1 := by rw [norm_mul, h4, bl_norm hp h4, one_mul]
        have a1 := Complex.abs_re_le_norm (σ * bl p σ)
        have a2 := Complex.abs_im_le_norm (σ * bl p σ)
        have a3 := Complex.abs_re_le_norm σ
        rw [ne] at a1 a2; rw [h4] at a3
        have b1 : |σ.re * (σ * bl p σ).re| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ a3 (abs_nonneg _) a1
        have b2 : |σ.re * (σ * bl p σ).im| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ a3 (abs_nonneg _) a2
        rw [abs_mul (4 / cL s σ), abs_mul (4 / cL s σ), abs_of_pos L0]
        linarith [mul_le_mul_of_nonneg_left b1 L0.le, mul_le_mul_of_nonneg_left b2 L0.le]
      · simp
    refine (sum_le_sum fun j _ => this j).trans ?_
    rw [pad_sum hk (fun j => 2 * (4 / cL s (E j))), ← mul_sum, transfer fun σ => 4 / cL s σ]
    linarith [cQ_weight hp he]
  · have hq : 0 < 1 - q ^ 2 := by nlinarith
    have key := rule_fractions hp he q0 q1
    rw [node_sum hp he] at key
    have one : bl p 1 = 1 := by
      rw [bl]
      have : ∀ i ∈ (univ : Finset ι), ((p i : ℂ) - 1) / (1 - p i * 1) = -1 := fun i _ => by
        have := (lin_ne (hp i) (z := 1) (by simp)).1
        rw [div_eq_iff this]; ring
      rw [prod_congr rfl this, prod_const, card_univ, he.neg_one_pow]
    have mone : bl p (-1) = 1 := by
      rw [bl]
      refine prod_eq_one fun i _ => ?_
      have := (lin_ne (hp i) (z := 1) (by simp)).2
      have e : (1 : ℂ) - p i * -1 = 1 + p i * 1 := by ring
      rw [e, div_eq_one_iff_eq this]; ring
    have q2 : (1 : ℂ) - q ≠ 0 := by
      have : (1 : ℝ) - q ≠ 0 := by linarith
      exact_mod_cast this
    have q3 : (1 : ℂ) + q ≠ 0 := by
      have : (1 : ℝ) + q ≠ 0 := by linarith
      exact_mod_cast this
    have ends : (((1 - q ^ 2) / cL s 1 : ℝ) : ℂ) * (1 * bl p 1 / (1 - q)) +
        (((1 - q ^ 2) / cL s (-1) : ℝ) : ℂ) * (-1 * bl p (-1) / (-1 - q)) = ((2 / cL s 1 : ℝ) : ℂ) := by
      rw [cL_neg, one, mone]
      have L : (cL s 1 : ℂ) ≠ 0 := by
        have := cL_ge hs 1; exact_mod_cast (by linarith : cL s 1 ≠ 0)
      rw [show (-1 : ℂ) * 1 / (-1 - q) = 1 / (1 + q) by
        rw [show (-1 : ℂ) - q = -(1 + q) by ring, mul_one, neg_div_neg_eq]]
      push_cast; field_simp; ring
    rw [ends] at key
    have quads : ∀ σ ∈ cQ s,
        (((1 - q ^ 2) / cL s σ : ℝ) : ℂ) * (σ * bl p σ / (σ - q)) +
          (((1 - q ^ 2) / cL s (-σ) : ℝ) : ℂ) * (-σ * bl p (-σ) / (-σ - q)) +
        ((((1 - q ^ 2) / cL s (conj σ) : ℝ) : ℂ) * (conj σ * bl p (conj σ) / (conj σ - q)) +
          (((1 - q ^ 2) / cL s (-conj σ) : ℝ) : ℂ) * (-conj σ * bl p (-conj σ) / (-conj σ - q))) =
        ((4 / cL s σ * (σ.re * (σ * bl p σ).re) * ((w / σ.im) ^ 2 /
            ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / σ.im) ^ 2)) +
          4 / cL s σ * (σ.re * (σ * bl p σ).im) * ((w / σ.im) * (2 * w * q / (1 - q ^ 2)) /
            ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / σ.im) ^ 2)) : ℝ) : ℂ) := by
      intro σ hσ
      obtain ⟨h1, h2, h3, h4⟩ := hQ σ hσ
      have Q := quad_sum (e := σ * bl p σ) h4 h3 q0 q1 hw
      have nd := (bl_node hp he h1).2
      have ne : ‖σ * bl p σ‖ = 1 := by rw [norm_mul, h4, bl_norm hp h4, one_mul]
      have c1 : (σ * bl p σ) * conj (σ * bl p σ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ne]; simp
      have e0 : σ * bl p σ ≠ 0 := by intro h; rw [h] at ne; simp at ne
      have c2 : -σ * bl p (-σ) = -conj (σ * bl p σ) := by
        apply mul_left_cancel₀ e0
        linear_combination -nd + c1
      have c3 : conj σ * bl p (conj σ) = conj (σ * bl p σ) := by rw [bl_conj, map_mul]
      have c4 : -conj σ * bl p (-conj σ) = -(σ * bl p σ) := by
        have := congrArg conj c2
        rw [map_mul, ← bl_conj] at this
        simpa using this
      rw [cL_neg, cL_neg, cL_conj, c2, c3, c4]
      set e := σ * bl p σ
      have L := cL_ge hs σ
      have L' : cL s σ ≠ 0 := by linarith
      have q4 : 1 - q ^ 2 ≠ 0 := hq.ne'
      have f1 : -conj e / (-σ - q) = conj e / (σ + q) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
      have f2 : -e / (-conj σ - q) = e / (conj σ + q) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [f1, f2, ← mul_add, ← mul_add, ← mul_add, Q, ← Complex.ofReal_mul]
      congr 1
      field_simp; ring
    rw [sum_congr rfl quads, ← Complex.ofReal_sum, ← Complex.ofReal_add] at key
    have key' := Complex.ofReal_injective key
    rw [key', comb]
    congr 1
    rw [← transfer fun σ => 4 / cL s σ * (σ.re * (σ * bl p σ).re) * ((w / σ.im) ^ 2 /
            ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / σ.im) ^ 2)) +
          4 / cL s σ * (σ.re * (σ * bl p σ).im) * ((w / σ.im) * (2 * w * q / (1 - q ^ 2)) /
            ((2 * w * q / (1 - q ^ 2)) ^ 2 + (w / σ.im) ^ 2)), ← pad_sum hk]
    refine sum_congr rfl fun j _ => ?_
    simp only [ω, α, β]
    split_ifs with h
    · rfl
    · simp
end RheoOED
