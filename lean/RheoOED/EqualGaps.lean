import RheoOED.EqualRatio
import RheoOED.Universality
/-!
# Equal gaps

Among designs `u + j d` with equal gaps the least excess is `R_n` times that of the optimal pattern.
-/
set_option linter.unusedSectionVars false
open Finset MeasureTheory
namespace RheoOED

theorem prod_dist (m : ℕ) (j : Fin (m + 1)) :
    ∏ k ∈ univ.erase j, |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| = j.val.factorial * (m - j.val).factorial := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k => if k = j then 1 else |(j : ℝ) - k| := ⟨_, rfl⟩
  have e1 : ∏ k ∈ univ.erase (⟨j, hj⟩ : Fin (m + 1)), |(j : ℝ) - ((k : ℕ) : ℝ)| = ∏ k : Fin (m + 1), F k := by
    rw [← mul_prod_erase univ (fun k : Fin (m + 1) => F k) (mem_univ ⟨j, hj⟩)]
    simp only [hF, if_true, one_mul]
    exact prod_congr rfl fun k hk => (if_neg fun h => (ne_of_mem_erase hk) (Fin.ext h)).symm
  show ∏ k ∈ univ.erase (⟨j, hj⟩ : Fin (m + 1)), |(j : ℝ) - ((k : ℕ) : ℝ)| = j.factorial * (m - j).factorial
  rw [e1, ← Finset.prod_range fun k => F k]
  rw [show m + 1 = j + 1 + (m - j) by omega, prod_range_add, prod_range_succ]
  have a1 : ∏ k ∈ range j, F k = j.factorial := by
    rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial]
    push_cast
    refine prod_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    simp only [hF]
    rw [if_neg (by omega), show j - 1 - k = j - (k + 1) by omega, Nat.cast_sub (by omega)]
    push_cast; rw [abs_of_nonneg] <;> ring_nf; positivity
  have a2 : F j = 1 := by simp [hF]
  have a3 : ∏ k ∈ range (m - j), F (j + 1 + k) = (m - j).factorial := by
    rw [← prod_range_add_one_eq_factorial]
    push_cast
    refine prod_congr rfl fun k _ => ?_
    simp only [hF]
    rw [if_neg (by omega), abs_sub_comm]
    push_cast; rw [abs_of_nonneg] <;> ring_nf; positivity
  rw [a1, a2, a3, mul_one]

theorem equal_weights {d : ℝ} (hd : 0 < d) (u : ℝ) (m : ℕ) :
    ∑ j, nodeWeight (fun j : Fin (m + 1) => u + j.val * d) j = 2 ^ m / m.factorial * (d ^ m)⁻¹ := by
  have e : ∀ j, nodeWeight (fun j : Fin (m + 1) => u + j.val * d) j =
      (d ^ m)⁻¹ * ((m.choose j.val : ℝ) / m.factorial) := by
    intro j
    have a : nodeWeight (fun j : Fin (m + 1) => u + j.val * d) j = nodeWeight (fun i : Fin (m + 1) => d * ((i : ℕ) : ℝ)) j := by
      unfold nodeWeight
      exact prod_congr rfl fun k _ => by congr 2; ring
    rw [a, nodeWeight_smul hd, Nat.add_sub_cancel, weight_prod, prod_dist, Nat.cast_choose ℝ (Nat.lt_succ_iff.1 j.2)]
    congr 1
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [e]
  rw [← mul_sum, ← sum_div, ← Finset.sum_range fun i => (m.choose i : ℝ)]
  have := Nat.sum_range_choose m
  rw [show ∑ i ∈ range (m + 1), (m.choose i : ℝ) = 2 ^ m by exact_mod_cast this]; ring

theorem equal_sum (u d : ℝ) (m : ℕ) : ∑ j : Fin (m + 1), (u + j.val * d) = (m + 1) * u + (m + 1) * m / 2 * d := by
  rw [sum_add_distrib, ← sum_mul, ← Finset.sum_range fun i => (i : ℝ)]
  have : ∑ i ∈ range (m + 1), (i : ℝ) = (m + 1) * m / 2 := by
    have := Finset.sum_range_id_mul_two (m + 1)
    rw [Nat.add_sub_cancel] at this
    have h : (∑ i ∈ range (m + 1), (i : ℝ)) * 2 = ((m + 1) * m : ℕ) := by rw [← this]; push_cast; rfl
    push_cast at h
    linarith
  rw [this]; simp

/-- Cost of equal gaps: at least `R_n` times the optimal one, with equality at `u = 0`, `d = s (2/n!)^{1/n}`. -/
theorem equal_cost {A B s : ℝ} (hA : 0 < A) (hs : 0 < s) (m : ℕ) (hAB : A * s ^ (m + 1) = 2 ^ m * B) :
    (∀ u d, 0 ≤ u → 0 < d → (m + 1) * A * s * equalRatio (m + 1) ≤ patternCost A B fun j : Fin (m + 1) => u + j.val * d) ∧
    patternCost A B (fun j : Fin (m + 1) => 0 + j.val * (s * (2 / (m + 1).factorial) ^ (1 / ((m + 1 : ℕ) : ℝ)))) =
      (m + 1) * A * s * equalRatio (m + 1) := by
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = s * (2 / (m + 1).factorial) ^ (1 / ((m + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have d0 : 0 < d₀ := by rw [hd₀]; positivity
  have dp : d₀ ^ (m + 1) = s ^ (m + 1) * (2 / (m + 1).factorial) := by
    rw [hd₀, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero m)]
  have f0 : (m.factorial : ℝ) ≠ 0 := by positivity
  have v : (m + 1) * A * s * equalRatio (m + 1) = A * (m + 1) / 2 * ((m + 1) * d₀) := by
    unfold equalRatio; rw [hd₀]; push_cast; ring
  have cost : ∀ u d, 0 < d → patternCost A B (fun j : Fin (m + 1) => u + j.val * d) =
      A * (m + 1) / 2 * (2 * u + m * d + d₀ ^ (m + 1) * (d ^ m)⁻¹) := by
    intro u d hd
    unfold patternCost
    rw [equal_weights hd, equal_sum, dp]
    have : B * (2 ^ m / m.factorial * (d ^ m)⁻¹) = A * s ^ (m + 1) / m.factorial * (d ^ m)⁻¹ := by rw [hAB]; ring
    rw [this, Nat.factorial_succ]; push_cast; field_simp; ring
  rw [← hd₀]
  refine ⟨fun u d hu hd => ?_, ?_⟩
  · rw [cost u d hd, v]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have b := one_add_mul_le_pow (a := d₀ / d - 1) (by have : 0 < d₀ / d := by positivity
                                                       linarith) (m + 1)
    rw [add_sub_cancel, div_pow] at b
    have : d * (d₀ ^ (m + 1) / d ^ (m + 1)) = d₀ ^ (m + 1) * (d ^ m)⁻¹ := by rw [pow_succ d]; field_simp; ring
    have b' := mul_le_mul_of_nonneg_left b hd.le
    rw [this] at b'
    have e : d * (1 + ((m + 1 : ℕ) : ℝ) * (d₀ / d - 1)) = (m + 1) * d₀ - m * d := by push_cast; field_simp; ring
    rw [e] at b'; linarith
  · rw [cost 0 d₀ d0, v]
    congr 1
    rw [pow_succ, mul_right_comm, mul_inv_cancel₀ (by positivity)]; ring

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

theorem equal_gaps_law (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let s := lawScale (slopeA k c r σ) (noiseB c) (m + 1) ε
      (∀ u d : ℝ, 0 < d → (∀ j : Fin (m + 1), u + j.val * d ∈ Set.Icc 0 η) →
        2 * E + (m + 1) * slopeA k c r σ * s * equalRatio (m + 1) * (1 - τ) ≤
          ambiguity f (fun a x => k a x 0) (fun j : Fin (m + 1) => u + j.val * d) ε) ∧
      ∃ d : ℝ, 0 < d ∧ (∀ j : Fin (m + 1), 0 + j.val * d ∈ Set.Icc 0 η) ∧
        ambiguity f (fun a x => k a x 0) (fun j : Fin (m + 1) => 0 + j.val * d) ε ≤
          2 * E + (m + 1) * slopeA k c r σ * s * equalRatio (m + 1) * (1 + τ) := by
  have hB := noiseB_pos hA
  have Rp := equalRatio_pos (Nat.succ_pos m)
  rw [Nat.succ_eq_add_one] at Rp
  obtain ⟨ρ₁, ρ0, g, g0, all⟩ := all_designs h hM hA (θ := min τ (1 / 2)) (by positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  set A := slopeA k c r σ with hAA
  set B := noiseB c with hBB
  set R := equalRatio (m + 1) with hR
  set β := A / (2 ^ m * B) with hβ
  have β0 : 0 < β := by positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 / (m + 1).factorial) ^ (1 / ((m + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have ym : StrictMono fun j : Fin (m + 1) => 0 + (j.val : ℝ) * (1 * κ) := fun i j hij => by
    have : (i.val : ℝ) < j.val := by exact_mod_cast hij
    show 0 + (i.val : ℝ) * (1 * κ) < 0 + (j.val : ℝ) * (1 * κ)
    rw [zero_add, zero_add]; exact mul_lt_mul_of_pos_right this (by positivity)
  have opt := (equal_cost (B := B * β) hA one_pos m (by rw [one_pow, mul_one, hβ]; field_simp; ring)).2
  rw [← hκ] at opt
  obtain ⟨s₁, s10, up⟩ := upper_law h ym (fun j => by positivity) β0.le (θ := (m + 1) * A * R * τ) (by positivity)
  obtain ⟨ε₀, e0, small⟩ := lawScale_small hA hB (Nat.succ_pos m)
    (u := min (min s₁ (η / ((m + 1) * κ))) (g / ((m + 1) * A * R)))
    (by have := h.η0; positivity)
  refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
  intro s
  have s0 : 0 < s := lawScale_pos hA hB hε
  have sp : A * s ^ (m + 1) = 2 ^ m * B * ε := lawScale_pow hA hB (Nat.succ_pos m) hε.le
  have sm := small ε hε hεε
  have sa : s ≤ s₁ := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sb : s * ((m + 1) * κ) ≤ η := by
    have := sm.trans ((min_le_left _ _).trans (min_le_right _ _)); rwa [le_div_iff₀ (by positivity)] at this
  have sc : s * ((m + 1) * A * R) ≤ g := by
    have := sm.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have M0 : 0 < (m + 1) * A * s * R := by positivity
  refine ⟨fun u d hd hW => ?_, s * κ, by positivity, fun j => ?_, ?_⟩
  · have sW : StrictMono fun j : Fin (m + 1) => u + (j.val : ℝ) * d := fun i j hij => by
      have : (i.val : ℝ) < j.val := by exact_mod_cast hij
      exact add_lt_add_left (mul_lt_mul_of_pos_right this hd) u
    have u0 : 0 ≤ u := by simpa using (hW 0).1
    rcases all ε hε.le _ hW with b | ⟨W', w1, w2, w3, w4, b⟩
    · nlinarith
    · have eq := eq_of_sorted sW w1 w3
      rw [← eq] at b
      have := (equal_cost (B := B * ε) hA s0 m (by rw [sp]; ring)).1 u d u0 hd
      have t1 : (0:ℝ) < 1 - min τ (1 / 2) := by linarith [min_le_right τ (1 / 2)]
      have := mul_le_mul_of_nonneg_left this t1.le
      nlinarith [min_le_left τ (1 / 2)]
  · have : (j.val : ℝ) ≤ m + 1 := by exact_mod_cast j.2.le
    rw [zero_add]
    refine ⟨by positivity, le_trans ?_ sb⟩
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ s * κ)
    linarith
  · have := up s s0 sa
    have e1 : β * s ^ (m + 1) = ε := by rw [hβ, div_mul_eq_mul_div, sp]; field_simp
    unfold patternCost at opt
    rw [← mul_assoc B, opt, e1] at this
    have e2 : (fun j : Fin (m + 1) => s * (0 + (j.val : ℝ) * (1 * κ))) = fun j => 0 + (j.val : ℝ) * (s * κ) := by
      funext j; ring
    rw [e2] at this
    refine this.trans (le_of_eq ?_); ring
end RheoOED
