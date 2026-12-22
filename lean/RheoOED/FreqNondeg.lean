import RheoOED.FreqCert
/-!
# Hypothesis (N) for `G', G''` when all the frequencies merge at `w`
-/
open Polynomial Finset
namespace RheoOED

variable {a b w : ℝ}

theorem freq_nondegenerate (ha : 0 < a) (hab : a < b) (hw : 0 < w) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (c₀ : ℝ) (c : Bool → Fin (m + 1) → ℝ) (r : Fin (2 * (m + 1) + 2) → rates a b) (σ : Fin (2 * (m + 1) + 2) → ℝ),
      Nondegenerate η (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2)) (fun x : rates a b => ind x) (kg a b w) c₀ c r σ ∧
      noiseB c = freqB a b w (m + 1) ∧ 2 * √(∑ s, c s (Fin.last m) ^ 2) = freqC a b w (m + 1) := by
  obtain ⟨q, dq, q1, q0, qz⟩ := merged_poly ha hab hw m
  obtain ⟨c₀, κ, e, v⟩ := jet_rep hw m q dq
  rw [qz] at v
  obtain ⟨r, rm, r0, rk⟩ := merged_nodes ha hab hw m
  have vp : ∀ x : ℝ, 0 < (x ^ 2 + w ^ 2) ^ (m + 1) := fun x => by positivity
  obtain ⟨σ, an, ss, tv, un⟩ := annihilator rm vp
  have nB := And.intro (noiseB_ruleOf (a := a) (b := b) hw v) (noiseC_ruleOf (a := a) (b := b) hw v)
  have Ch := Real.cosh_pos ((m + 1 : ℕ) * h a b w)
  have E1 : 1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2) * (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2) = 1 := by
    field_simp
  have E0 : 0 < 1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2) := by positivity
  have c2 : Real.cosh ((m + 1) * (2 * h a b w)) = 2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2 - 1 := by
    rw [show ((m : ℝ) + 1) * (2 * h a b w) = 2 * ((m + 1 : ℕ) * h a b w) by push_cast; ring, Real.cosh_two_mul, Real.sinh_sq]; ring
  generalize 1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2) = E at *
  have rI : ∀ i, r i ∈ rates a b := Fin.cases (by rw [r0]; exact Or.inl rfl) fun k => Or.inr (rk k).1
  have R : ∀ x : rates a b, limitRule (E * c₀) (ruleOf (m := m) E κ) (kg a b w) x =
      E * (q.eval (x : ℝ) / ((x : ℝ) ^ 2 + w ^ 2) ^ (m + 1)) := fun x => by rw [limitRule_ruleOf, ← e]
  have v0 : ind 0 - E * (q.eval 0 / ((0 : ℝ) ^ 2 + w ^ 2) ^ (m + 1)) = E := by
    rw [q0, c2, ind_zero]; linear_combination -E1
  have vI : ∀ x ∈ Set.Icc a b, ind x - E * (q.eval x / (x ^ 2 + w ^ 2) ^ (m + 1)) =
      -(E * Real.cos ((m + 1) * (2 * ph a b w x))) := fun x hx => by
    rw [q1 x hx.1 hx.2, ind_ne (ha.trans_le hx.1).ne', zero_sub]
  have vr : ∀ i, ind (r i) - E * (q.eval (r i) / (r i ^ 2 + w ^ 2) ^ (m + 1)) = (-1) ^ i.val * E := by
    refine Fin.cases ?_ fun k => ?_
    · rw [r0, v0]; simp
    · rw [vI _ (rk k).1, (rk k).2]
      have : ((m : ℝ) + 1) * (2 * (k.val * (Real.pi / (2 * (m + 1))))) = k.val * Real.pi := by field_simp; ring
      rw [this, show Real.cos (k.val * Real.pi) = (-1) ^ k.val by simpa using Real.cos_nat_mul_pi_sub 0 k.val, Fin.val_succ, pow_succ]; ring
  have sa : ∀ i, |σ i| = (-1) ^ i.val * σ i := fun i => by
    have := abs_of_pos (ss i)
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
  have T := target_ind ha hab one_pos
  refine ⟨E * c₀, ruleOf E κ, fun i => ⟨r i, rI i⟩, σ, ?_, nB⟩
  exact
  { η0 := hη
    hf := T.cont
    hk := fun s l _ => kg_cont hw s l
    hd := fun s x l _ z hz => kg_deriv hw s x l hz.1.le
    E0 := E0
    err := by
      rintro ⟨x, hx⟩
      rw [R]
      rcases hx with hx | hx
      · obtain rfl : x = 0 := hx
        show |ind 0 - _| ≤ E
        rw [v0, abs_of_pos E0]
      · show |ind x - _| ≤ E
        rw [vI x hx, abs_neg, abs_mul, abs_of_pos E0]
        exact mul_le_of_le_one_right E0.le (Real.abs_cos_le_one _)
    ext := by
      rintro ⟨x, hx⟩ he
      rw [R] at he
      rcases hx with hx | hx
      · obtain rfl : x = 0 := hx
        exact ⟨0, Subtype.ext r0⟩
      · change |ind x - E * (q.eval x / (x ^ 2 + w ^ 2) ^ (m + 1))| = E at he
        rw [vI x hx, abs_neg, abs_mul, abs_of_pos E0] at he
        have h1 : |Real.cos ((m + 1) * (2 * ph a b w x))| = 1 := mul_left_cancel₀ E0.ne' (he.trans (mul_one E).symm)
        have h2 : Real.sin ((m + 1) * (2 * ph a b w x)) = 0 := by
          have := Real.sin_sq_add_cos_sq ((m + 1) * (2 * ph a b w x))
          rw [← sq_abs (Real.cos _), h1] at this
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h2
        have p0 : 0 ≤ ph a b w x := Real.arccos_nonneg _
        have p1 : ph a b w x ≤ Real.pi := Real.arccos_le_pi _
        have pi := Real.pi_pos
        have m0 : (0 : ℝ) < m + 1 := by positivity
        have n0 : (0 : ℤ) ≤ n := by
          have : (0 : ℝ) ≤ n := by
            refine le_of_mul_le_mul_right ?_ pi
            rw [hn, zero_mul]; positivity
          exact_mod_cast this
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le n0
        have hk : k < 2 * (m + 1) + 1 := by
          have : (k : ℝ) * Real.pi ≤ (2 * (m + 1)) * Real.pi := by
            have e1 : (k : ℝ) * Real.pi = (m + 1) * (2 * ph a b w x) := by exact_mod_cast hn
            rw [e1]; nlinarith [mul_le_mul_of_nonneg_left p1 m0.le]
          have : (k : ℝ) ≤ 2 * (m + 1) := le_of_mul_le_mul_right this pi
          have : k ≤ 2 * (m + 1) := by exact_mod_cast this
          omega
        refine ⟨Fin.succ ⟨k, hk⟩, Subtype.ext ?_⟩
        refine ph_injOn ha hab hw (rk ⟨k, hk⟩).1 hx ?_
        rw [(rk ⟨k, hk⟩).2]
        have e1 : (k : ℝ) * Real.pi = (m + 1) * (2 * ph a b w x) := by exact_mod_cast hn
        show (k : ℝ) * (Real.pi / (2 * (m + 1))) = _
        rw [← mul_div_assoc, e1]; field_simp; ring
    card := by simp
    nz := fun i h => by have := ss i; rw [h, mul_zero] at this; exact lt_irrefl _ this
    tv := tv
    mass := by
      rw [← an ((X ^ 2 + C (w ^ 2)) ^ (m + 1)) (by
        have : (X ^ 2 + C (w ^ 2) : ℝ[X]).natDegree ≤ 2 := by compute_degree
        have := (natDegree_pow_le (p := (X ^ 2 + C (w ^ 2) : ℝ[X])) (n := m + 1)).trans (Nat.mul_le_mul_left _ this)
        omega)]
      refine sum_congr rfl fun i _ => ?_
      simp only [eval_pow, eval_add, eval_X, eval_C]
      rw [div_self (vp _).ne', mul_one]
    ann := fun s l hl => by
      obtain ⟨p, dp, ep⟩ := kg_poly (a := a) (b := b) hw s hl
      simp only [ep]; exact an p dp
    val := by
      have : ∀ i, σ i * ind (r i) = E * (σ i * (q.eval (r i) / (r i ^ 2 + w ^ 2) ^ (m + 1))) + E * |σ i| := fun i => by
        rw [sa]; linear_combination σ i * vr i
      show ∑ i, σ i * ind (r i) = 2 * E
      simp only [this, sum_add_distrib]
      rw [← mul_sum, ← mul_sum, an q dq, tv]; ring
    uniq := fun τ h0 h1 => un τ fun p dp => by
      obtain ⟨d₀, μ, ep, -⟩ := jet_rep hw m p dp
      have := rule_pair (c₀ := 1 * d₀) (c := ruleOf (m := m) 1 μ) (k := kg a b w) (r := fun i => (⟨r i, rI i⟩ : rates a b)) τ
      have L : ∀ i, limitRule (1 * d₀) (ruleOf (m := m) 1 μ) (kg a b w) (⟨r i, rI i⟩ : rates a b) =
          p.eval (r i) / (r i ^ 2 + w ^ 2) ^ (m + 1) := fun i => by rw [limitRule_ruleOf, ← ep, one_mul]
      simp only [L, h0] at this
      rw [this, mul_zero, zero_add]
      exact sum_eq_zero fun s _ => sum_eq_zero fun l _ => by rw [h1 s l (by omega), zero_div, mul_zero] }
end RheoOED
