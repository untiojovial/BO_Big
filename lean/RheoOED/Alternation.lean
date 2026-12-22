import RheoOED.PartialFractions

open Polynomial Finset
namespace RheoOED

variable {n : ℕ}

/-- A signed combination of nodes that annihilates constants and all kernels has weights of
strictly alternating signs: consecutive weights are negative multiples of each other. -/
theorem weights_alternate (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j) (inj : Function.Injective ω)
    (x : ℕ → ℝ) (hx : ∀ i < 2 * n + 1, x i < x (i + 1)) (d : ℕ → ℝ)
    (h0 : ∑ i ∈ range (2 * n + 2), d i = 0)
    (h1 : ∀ j, ∑ i ∈ range (2 * n + 2), d i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2)) = 0)
    (h2 : ∀ j, ∑ i ∈ range (2 * n + 2), d i * (ω j * x i / (x i ^ 2 + ω j ^ 2)) = 0)
    (k : ℕ) (hk : k < 2 * n + 1) : ∃ C : ℝ, 0 < C ∧ d (k + 1) = -C * d k := by
  have mono : ∀ i j, i < j → j < 2 * n + 2 → x i < x j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; exact hx i (by omega)
    | succ j hj ih => intro hj'; exact (ih (by omega)).trans (hx j (by omega))
  set s : Finset ℕ := ((range (2 * n + 2)).erase k).erase (k + 1) with hs
  have cs : s.card = 2 * n := by
    rw [hs, card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega), card_range]
    omega
  set p : ℝ[X] := ∏ i ∈ s, (X - C (x i)) with hp
  have pd : p.natDegree ≤ 2 * (univ : Finset (Fin n)).card := by
    rw [hp, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [cs]
  obtain ⟨c, α, β, e⟩ := partial_fractions univ ω (fun j _ => hω j) inj.injOn p pd
  set q : ℝ → ℝ := fun r => ∏ j, (r ^ 2 + ω j ^ 2) with hq
  have qpos : ∀ r, 0 < q r := fun r => prod_pos fun j _ => by have := hω j; positivity
  have S0 : ∑ i ∈ range (2 * n + 2), d i * (p.eval (x i) / q (x i)) = 0 := by
    have : ∀ i ∈ range (2 * n + 2), d i * (p.eval (x i) / q (x i)) = c * d i +
        ∑ j, (α j * (d i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2))) +
          β j * (d i * (ω j * x i / (x i ^ 2 + ω j ^ 2)))) := by
      intro i _
      rw [show p.eval (x i) / q (x i) = _ from e (x i), mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, h0, mul_zero, zero_add, sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1 j, h2 j]; ring
  have p0 : ∀ i ∈ s, p.eval (x i) = 0 := fun i hi => by
    rw [hp, eval_prod]; exact prod_eq_zero hi (by simp)
  have two : d k * (p.eval (x k) / q (x k)) + d (k + 1) * (p.eval (x (k + 1)) / q (x (k + 1))) = 0 := by
    rw [← S0, ← add_sum_erase (range (2 * n + 2)) _ (show k ∈ range (2 * n + 2) by simp; omega),
      ← add_sum_erase ((range (2 * n + 2)).erase k) _
        (show k + 1 ∈ (range (2 * n + 2)).erase k by simp; omega),
      sum_eq_zero (s := s) fun i hi => by rw [p0 i hi]; simp]
    ring
  have sg : 0 < p.eval (x k) * p.eval (x (k + 1)) := by
    rw [hp, eval_prod, eval_prod, ← prod_mul_distrib]
    refine prod_pos fun i hi => ?_
    simp only [hs, mem_erase, mem_range] at hi
    simp only [eval_sub, eval_X, eval_C]
    rcases Nat.lt_or_ge i k with g | g
    · have g1 := mono i k g (by omega)
      have g2 := mono i (k + 1) (by omega) (by omega)
      exact mul_pos (by linarith) (by linarith)
    · have g1 := mono k i (by omega) (by omega)
      have g2 := mono (k + 1) i (by omega) (by omega)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have q1 := qpos (x k)
  have q2 := qpos (x (k + 1))
  have n2 : p.eval (x (k + 1)) ≠ 0 := fun z => by rw [z] at sg; simp at sg
  refine ⟨p.eval (x k) * p.eval (x (k + 1)) * q (x (k + 1)) / (q (x k) * p.eval (x (k + 1)) ^ 2),
    by positivity, ?_⟩
  field_simp at two ⊢
  linear_combination (p.eval (x (k + 1))) * two

/-- Hence all weights are determined, up to a common factor, with alternating signs. -/
theorem weights_sign {N : ℕ} (d : ℕ → ℝ) (hd : ∀ k < N, ∃ C : ℝ, 0 < C ∧ d (k + 1) = -C * d k) :
    ∀ k ≤ N, ∃ C : ℝ, 0 < C ∧ d k = (-1) ^ k * C * d 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, one_pos, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨C, hC, e⟩ := ih (by omega)
    obtain ⟨C', hC', e'⟩ := hd k (by omega)
    exact ⟨C' * C, mul_pos hC' hC, by rw [e', e]; ring⟩

end RheoOED
