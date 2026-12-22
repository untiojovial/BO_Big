import RheoOED.RandomErrors
/-!
# Optimal settings and repetitions under random errors
-/
set_option linter.unusedSectionVars false
open Finset MeasureTheory Filter Topology
namespace RheoOED

/-- The unit pattern has weights `2ᵐ optWeight`. -/
theorem unit_weight (m : ℕ) (j : Fin (m + 1)) :
    nodeWeight (fun j : Fin (m + 1) => 1 - Real.cos (j * Real.pi / (m + 1))) j = 2 ^ m * optWeight (m + 1) j := by
  have e : (fun j : Fin (m + 1) => 1 - Real.cos (j * Real.pi / (m + 1))) = pattern (m + 1) 1 := by
    funext j; unfold pattern; push_cast; ring
  rw [e, pattern_weight one_pos, node_weight (Nat.succ_pos m), Nat.add_sub_cancel]; simp

theorem unit_mono (m : ℕ) : StrictMono fun j : Fin (m + 1) => 1 - Real.cos (j * Real.pi / (m + 1)) := by
  have := pattern_mono (n := m + 1) (s := 1) one_pos
  intro i j hij
  have := this hij
  simp only [pattern, one_mul] at this; push_cast at this; exact this

theorem unit_sum (m : ℕ) : ∑ j : Fin (m + 1), (1 - Real.cos (j * Real.pi / (m + 1))) = m := by
  have := (optimal_pattern (n := m + 1) (Nat.succ_pos m) (A := 1) (s := 1) (B := (2 ^ m)⁻¹) one_pos one_pos (by
    rw [Nat.add_sub_cancel]; field_simp) _ (unit_mono m) (by simp)).2.mpr fun j => by push_cast; ring
  unfold patternCost at this
  simp only [unit_weight, ← mul_sum] at this
  rw [optWeight_sum (Nat.succ_pos m)] at this
  have p : (2 : ℝ) ^ m ≠ 0 := by positivity
  generalize ∑ j : Fin (m + 1), (1 - Real.cos (j * Real.pi / (m + 1))) = Z at this ⊢
  push_cast at this; field_simp at this; linarith

theorem near_weight (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ τ₁ > 0, ∀ y' : Fin (m + 1) → ℝ,
    (∀ j : Fin (m + 1), |y' j - (1 - Real.cos (j * Real.pi / (m + 1)))| < τ₁) → ∀ j, |nodeWeight y' j / 2 ^ m - optWeight (m + 1) j| ≤ δ := by
  obtain ⟨y, hy⟩ : ∃ y : Fin (m + 1) → ℝ, y = fun j : Fin (m + 1) => 1 - Real.cos (j * Real.pi / (m + 1)) := ⟨_, rfl⟩
  have inj : Function.Injective y := by rw [hy]; exact (unit_mono m).injective
  have p : (2 : ℝ) ^ m ≠ 0 := by positivity
  have co : ∀ j, ContinuousAt (fun y' : Fin (m + 1) → ℝ => nodeWeight y' j / 2 ^ m) y := fun j => by
    refine ContinuousAt.div_const ?_ _
    unfold nodeWeight
    refine tendsto_finset_prod _ fun l hl => ?_
    refine ContinuousAt.inv₀ (((continuous_apply j).sub (continuous_apply l)).abs.continuousAt) ?_
    exact abs_ne_zero.mpr (sub_ne_zero.mpr fun e => ne_of_mem_erase hl (inj e).symm)
  have ev : ∀ᶠ y' in 𝓝 y, ∀ j, |nodeWeight y' j / 2 ^ m - optWeight (m + 1) j| < δ := by
    refine eventually_all.2 fun j => ?_
    have v : nodeWeight y j / 2 ^ m = optWeight (m + 1) j := by rw [hy, unit_weight]; field_simp
    have := (Metric.continuousAt_iff'.1 (co j)) δ hδ
    simpa only [v, Real.dist_eq] using this
  obtain ⟨τ₁, t0, H⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨τ₁, t0, fun y' h j => (H (y := y') ?_ j).le⟩
  rw [dist_pi_lt_iff t0]
  intro j; rw [Real.dist_eq, hy]; exact h j

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

theorem IsRule.perm {n : ℕ} {W : Fin n → ℝ} {c' e : ℝ} {g : ι → Fin n → ℝ} (h : IsRule f k W c' g e) (π : Equiv.Perm (Fin n)) :
    IsRule f k (W ∘ π) c' (fun a j => g a (π j)) e := fun x => by
  have : ∀ a, ∑ j, g a (π j) * k a x 0 ((W ∘ π) j) = ∑ j, g a j * k a x 0 (W j) :=
    fun a => Equiv.sum_comp π fun j => g a j * k a x 0 (W j)
  simp only [this]; exact h x

/-- Value of the best design with random errors. -/
theorem random_value (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let s := lawScale (slopeA k c r σ) (noiseR c) (m + 1) ε
      (∀ W : Fin (m + 1) → ℝ, (∀ i, W i ∈ Set.Icc 0 η) → ∀ p : Fin (m + 1) → ℝ, (∀ j, 0 < p j) → ∑ j, p j = 1 →
        ∀ c' g e, IsRule f k W c' g e → 2 * E + (m + 1) * slopeA k c r σ * s * (1 - τ) ≤ 2 * halfWidth g p e ε) ∧
      (∀ j : Fin (m + 1), s * (1 - Real.cos (j * Real.pi / (m + 1))) ∈ Set.Icc 0 η) ∧
      ∃ c' g e, IsRule f k (fun j : Fin (m + 1) => s * (1 - Real.cos (j * Real.pi / (m + 1)))) c' g e ∧
        2 * halfWidth g (optWeight (m + 1)) e ε ≤ 2 * E + (m + 1) * slopeA k c r σ * s * (1 + τ) := by
  have hB := noiseR_pos hA
  have mm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  obtain ⟨ρ₁, -, g₀, g0, low⟩ := rule_lower h hM hA (θ := min τ (1 / 2)) (by positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨y, hy⟩ : ∃ y : Fin (m + 1) → ℝ, y = fun j : Fin (m + 1) => 1 - Real.cos (j * Real.pi / (m + 1)) := ⟨_, rfl⟩
  have ym : StrictMono y := hy ▸ unit_mono m
  have y0 : ∀ i, 0 ≤ y i := fun i => by rw [hy]; linarith [Real.cos_le_one (i * Real.pi / (m + 1))]
  have yN : ∀ j, nodeWeight y j = 2 ^ m * optWeight (m + 1) j := fun j => by rw [hy, unit_weight]
  have yS : ∑ i, y i = m := by rw [hy]; exact unit_sum m
  obtain ⟨G, Gc, G0, H⟩ := upper_rule h ym y0
  have K2 : noiseR c = 2 * √(∑ a, c a (Fin.last m) ^ 2) := rfl
  set A := slopeA k c r σ with hAA
  set B := noiseR c with hBB
  set β := A / (2 ^ m * B) with hβ
  have β0 : 0 < β := by positivity
  set φ : ℝ → ℝ := fun s => 2 * β * √(∑ j, (∑ a, G a s j ^ 2) / optWeight (m + 1) j) with hφ
  have φc : Continuous φ := continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_finset_sum _ fun j _ => (continuous_finset_sum _ fun a _ => (Gc a j).pow 2).div_const _))
  have φ0 : φ 0 = A := by
    have e : ∀ j, (∑ a, G a 0 j ^ 2) / optWeight (m + 1) j = (∑ a, c a (Fin.last m) ^ 2) * (2 ^ m) ^ 2 * optWeight (m + 1) j := fun j => by
      have := (optWeight_pos (n := m + 1) (Nat.succ_pos m) j).ne'
      have l : lag y j m ^ 2 = (2 ^ m * optWeight (m + 1) j) ^ 2 := by
        rw [← yN, ← nodeWeight_abs, ← lag_last, sq_abs]
      simp only [G0, mul_pow (c _ _), l]
      rw [← sum_mul]; field_simp; ring
    simp only [hφ, e]
    rw [← mul_sum, optWeight_sum (Nat.succ_pos m), mul_one, Real.sqrt_mul (sum_nonneg fun a _ => sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    have : 2 * β * (√(∑ a, c a (Fin.last m) ^ 2) * 2 ^ m) = β * (2 ^ m * B) := by rw [K2]; ring
    rw [this, hβ]; field_simp
  obtain ⟨s₁, s10, H⟩ := H ((m + 1) * A * τ / 4) (by positivity)
  obtain ⟨s₂, s20, hs₂⟩ := Metric.eventually_nhds_iff.mp
    ((φc.tendsto 0).eventually_lt_const (show φ 0 < φ 0 + (m + 1) * A * τ / 2 by have : 0 < (m + 1) * A * τ / 2 := by positivity
                                                                                 linarith))
  obtain ⟨ε₀, e0, small⟩ := lawScale_small hA hB (Nat.succ_pos m) (u := min (min s₁ (s₂ / 2)) (g₀ / ((m + 1) * A)))
    (by positivity)
  refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
  intro s
  have s0 : 0 < s := lawScale_pos hA hB hε
  have sp : A * s ^ (m + 1) = 2 ^ m * B * ε := lawScale_pow hA hB (Nat.succ_pos m) hε.le
  have sm := small ε hε hεε
  have sa : s ≤ s₁ := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sb : s ≤ s₂ / 2 := sm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have sc : s * ((m + 1) * A) ≤ g₀ := by
    have := sm.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have M0 : 0 < (m + 1) * A * s := by positivity
  obtain ⟨mW, c', errb⟩ := H s s0 sa
  rw [yS] at errb
  refine ⟨fun W hW p hp p1 c' g e hr => ?_, fun j => by have := mW j; rwa [hy] at this, ?_⟩
  · have hπ : Monotone (W ∘ Tuple.sort W) := Tuple.monotone_sort W
    have sz : ∑ j, size (fun a j => g a (Tuple.sort W j)) j = ∑ j, size g j := Equiv.sum_comp (Tuple.sort W) fun j => size g j
    have hw := halfWidth_ge g hp p1 e hε.le
    rcases low ε hε.le _ hπ (fun i => hW _) c' _ e (hr.perm (Tuple.sort W)) with b | ⟨sW, -, b⟩
    · rw [sz] at b; nlinarith
    · rw [sz] at b
      have := (optimal_pattern (n := m + 1) (Nat.succ_pos m) hA s0 (B := B * ε) (by
        rw [sp, Nat.add_sub_cancel]; ring) _ sW (hW _).1).1
      rw [mm] at this
      have t1 : (0:ℝ) < 1 - min τ (1 / 2) := by linarith [min_le_right τ (1 / 2)]
      have := mul_le_mul_of_nonneg_left this t1.le
      nlinarith [min_le_left τ (1 / 2)]
  · refine ⟨c', fun a j => G a s j / s ^ m, _, by rw [hy] at errb; exact errb, ?_⟩
    have g2 := hs₂ (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos s0]; linarith)
    have e1 : β * s ^ (m + 1) = ε := by rw [hβ, div_mul_eq_mul_div, sp]; field_simp
    have sm0 : 0 < s ^ m := pow_pos s0 m
    have e2 : ∀ j, (∑ a, (G a s j / s ^ m) ^ 2) / optWeight (m + 1) j = ((s ^ m)⁻¹) ^ 2 * ((∑ a, G a s j ^ 2) / optWeight (m + 1) j) := fun j => by
      rw [mul_div_assoc', mul_sum]; congr 1; exact sum_congr rfl fun a _ => by rw [div_eq_mul_inv, mul_pow]; ring
    have e3 : 2 * (ε * √(∑ j, (∑ a, (G a s j / s ^ m) ^ 2) / optWeight (m + 1) j)) = s * φ s := by
      simp only [e2, hφ]
      rw [← mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← e1, pow_succ]; field_simp; ring
    unfold halfWidth
    rw [mul_add, e3]
    rw [φ0] at g2
    have := mul_lt_mul_of_pos_left g2 s0
    linarith
end RheoOED
