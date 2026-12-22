import RheoOED.RandomLaw
/-!
# Uniqueness of the optimal settings and repetitions under random errors
-/
set_option linter.unusedSectionVars false
open Finset MeasureTheory Filter Topology
namespace RheoOED

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

theorem sqrt_scale {n : ℕ} (G p : Fin n → ℝ) {z : ℝ} (hz : 0 ≤ z) : √(∑ j, (z * G j) ^ 2 / p j) = z * √(∑ j, G j ^ 2 / p j) := by
  have : ∀ j, (z * G j) ^ 2 / p j = z ^ 2 * (G j ^ 2 / p j) := fun j => by ring
  simp only [this]; rw [← mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq hz]

/-- From tests of all settings together and of one setting at a time to the size of each coefficient. -/
theorem coeff_close {n : ℕ} {G q : Fin n → ℝ} {L Φ e M θ δ R : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (T : ∀ (i : Fin n) (x : ℝ), |x| ≤ 1 → Φ + M + x * (L * q i) - L * (δ / 4) ≤ e + (L * ∑ j, G j + x * (L * G i)))
    (T0 : Φ + M - L * (δ / 4) ≤ e + L * ∑ j, G j) (GR : ∑ j, G j ≤ R) (up : e + L * R ≤ Φ + M + θ) (hθ : θ ≤ L * (δ / 4)) :
    (∀ i, |G i - q i| ≤ δ / 2) ∧ R ≤ ∑ j, G j + δ := by
  have Gp := mul_le_mul_of_nonneg_left GR hL.le
  have := mul_pos hL hδ
  refine ⟨fun i => ?_, le_of_mul_le_mul_left (a := L) (by linarith) hL⟩
  have a := T i (-1) (by simp)
  have b := T i 1 (by simp)
  have c1 : G i ≤ q i + δ / 2 := le_of_mul_le_mul_left (a := L) (by linarith) hL
  have c2 : q i ≤ G i + δ / 2 := le_of_mul_le_mul_left (a := L) (by linarith) hL
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- Every almost optimal design with random errors follows the pattern and repeats each setting in the proportion
`optWeight`. -/
theorem random_design (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let s := lawScale (slopeA k c r σ) (noiseR c) (m + 1) ε
      ∀ W : Fin (m + 1) → ℝ, Monotone W → (∀ i, W i ∈ Set.Icc 0 η) → ∀ p : Fin (m + 1) → ℝ, (∀ j, 0 < p j) → ∑ j, p j = 1 →
        ∀ c' g e, IsRule f k W c' g e → 2 * halfWidth g p e ε ≤ 2 * E + (m + 1) * slopeA k c r σ * s * (1 + θ) →
        ∀ j : Fin (m + 1), |W j - s * (1 - Real.cos (j * Real.pi / (m + 1)))| < τ * s ∧ |p j - optWeight (m + 1) j| < τ := by
  have hB := noiseR_pos hA
  have mm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  obtain ⟨δ, δ0, shares⟩ := share_close (optWeight_sum (Nat.succ_pos m)) hτ
  obtain ⟨τ₁, t1, near⟩ := near_weight m (δ := δ / 2) (by positivity)
  obtain ⟨θ₁, h1, cn⟩ := cost_near hA hB m (τ := min (min τ τ₁) 1) (by positivity)
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = min (θ₁ / 4) (1 / 4) := ⟨_, rfl⟩
  have ϑ0 : 0 < ϑ := by rw [hϑ]; positivity
  have ϑ1 : ϑ ≤ θ₁ / 4 := hϑ ▸ min_le_left _ _
  have ϑ2 : ϑ ≤ 1 / 4 := hϑ ▸ min_le_right _ _
  have share : (1 + ϑ) ≤ (1 - ϑ) * (1 + min θ₁ 1) := by
    rcases min_cases θ₁ 1 with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e] <;> nlinarith
  obtain ⟨ρ₁, -, g₀, g0, low⟩ := rule_lower h hM hA (θ := ϑ) ϑ0 (by linarith)
  obtain ⟨ρ₂, r2, -, tilt⟩ := tilted_lower h hA (θ := δ / (32 * (m + 1))) (by positivity)
  set A := slopeA k c r σ with hAA
  set B := noiseR c with hBB
  obtain ⟨ε₀, e0, small⟩ := lawScale_small hA hB (Nat.succ_pos m)
    (u := min (min (ρ₂ / 4) (ρ₂ * B / (8 * ((m + 1) * A)))) (g₀ / (4 * ((m + 1) * A)))) (by positivity)
  refine ⟨min ϑ (δ / (4 * (m + 1))), by positivity, ε₀, e0, fun ε hε hεε => ?_⟩
  intro s W hWm hW p hp p1 c' g e hr hc
  have s0 : 0 < s := lawScale_pos hA hB hε
  have sp : A * s ^ (m + 1) = 2 ^ m * B * ε := lawScale_pow hA hB (Nat.succ_pos m) hε.le
  have sm := small ε hε hεε
  have sa : s ≤ ρ₂ / 4 := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sb : s * (8 * ((m + 1) * A)) ≤ ρ₂ * B := by
    have := sm.trans ((min_le_left _ _).trans (min_le_right _ _)); rwa [le_div_iff₀ (by positivity)] at this
  have sc : s * (4 * ((m + 1) * A)) ≤ g₀ := by
    have := sm.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have M0 : 0 < (m + 1) * A * s := by positivity
  have As : 0 < A * s := by positivity
  have hθ1 := min_le_left ϑ (δ / (4 * (m + 1)))
  have hθ2 : (m + 1) * min ϑ (δ / (4 * (m + 1))) ≤ δ / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_); field_simp; ring
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min ϑ (δ / (4 * (m + 1))) := ⟨_, rfl⟩
  rw [← hθ] at hθ1 hθ2 hc
  have hw := halfWidth_ge g hp p1 e hε.le
  -- the settings
  have key : StrictMono W ∧ patternCost A (B * ε) W ≤ (m + 1) * A * s * (1 + min θ₁ 1) := by
    rcases low ε hε.le W hWm hW c' g e hr with b | ⟨sW, -, b⟩
    · nlinarith
    · refine ⟨sW, le_of_mul_le_mul_left (a := 1 - ϑ) ?_ (by linarith)⟩
      have a1 := mul_le_mul_of_nonneg_left share M0.le
      have a2 := mul_le_mul_of_nonneg_left hθ1 M0.le
      linarith
  obtain ⟨sW, pc⟩ := key
  have nearW := cn s ε s0 sp W sW (fun i => (hW i).1) (pc.trans
    (mul_le_mul_of_nonneg_left (by linarith [min_le_left θ₁ 1]) M0.le))
  have m1 : min (min τ τ₁) 1 ≤ 1 := min_le_right _ _
  have m2 : min (min τ τ₁) 1 ≤ τ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min τ τ₁) 1 ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  -- the weights of the design
  have q1 : ∀ j, |nodeWeight (fun i => s⁻¹ * W i) j / 2 ^ m - optWeight (m + 1) j| ≤ δ / 2 := near _ fun j => by
    have := (nearW j).trans_le (mul_le_mul_of_nonneg_right m2 s0.le)
    have e2 : W j - s * (1 - Real.cos (j * Real.pi / (m + 1))) = s * (s⁻¹ * W j - (1 - Real.cos (j * Real.pi / (m + 1)))) := by
      field_simp
    rw [e2, abs_mul, abs_of_pos s0, mul_comm] at this
    exact lt_of_mul_lt_mul_right this s0.le
  obtain ⟨q, hq⟩ : ∃ q : Fin (m + 1) → ℝ, q = fun j => nodeWeight (fun i => s⁻¹ * W i) j / 2 ^ m := ⟨_, rfl⟩
  have qN : ∀ j, B * (ε * nodeWeight W j) = A * s * q j := fun j => by
    rw [hq]; simp only
    rw [nodeWeight_smul (inv_pos.2 s0), Nat.add_sub_cancel, inv_pow, inv_inv]
    have : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    rw [pow_succ] at sp; linear_combination (-nodeWeight W j) * sp
  have N0 : 0 ≤ ∑ i, nodeWeight W i := sum_nonneg fun i _ => (nodeWeight_pos sW i).le
  have S0 : 0 ≤ ∑ i, W i := sum_nonneg fun i _ => (hW i).1
  have pcE : patternCost A (B * ε) W = A * ∑ i, W i + B * (ε * ∑ i, nodeWeight W i) := by unfold patternCost; ring
  have pc2 : patternCost A (B * ε) W ≤ 2 * ((m + 1) * A * s) := by
    have := mul_le_mul_of_nonneg_left (min_le_right θ₁ 1) M0.le
    linarith
  have pcl : (m + 1) * A * s ≤ patternCost A (B * ε) W := by
    have := (optimal_pattern (n := m + 1) (Nat.succ_pos m) hA s0 (B := B * ε) (by
      rw [sp, Nat.add_sub_cancel]; ring) W sW (hW _).1).1
    rwa [mm] at this
  have AW : 0 ≤ A * ∑ i, W i := by positivity
  have BN : 0 ≤ B * (ε * ∑ i, nodeWeight W i) := by positivity
  have err : δ / (32 * (m + 1)) * (A * ∑ i, W i + B * (2 * ε * ∑ i, nodeWeight W i)) ≤ A * s * (δ / 4) := by
    have : A * ∑ i, W i + B * (2 * ε * ∑ i, nodeWeight W i) ≤ 4 * ((m + 1) * A * s) := by rw [pcE] at pc2; linarith
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    have e : δ / (32 * (m + 1)) * (4 * ((m + 1) * A * s)) = A * s * (δ / 8) := by field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) As.le
  have cT : 2 * (2 * ε) * ∑ i, nodeWeight W i ≤ ρ₂ := by
    refine le_of_mul_le_mul_left ?_ hB
    rw [pcE] at pc2; linarith
  have inW : ∀ i, W i ∈ Set.Icc 0 ρ₂ := fun i => ⟨(hW i).1, by
    have := (abs_lt.1 ((nearW i).trans_le (mul_le_mul_of_nonneg_right m1 s0.le))).2
    nlinarith [Real.neg_one_le_cos (i * Real.pi / (m + 1))]⟩
  -- testing one setting at a time
  obtain ⟨G, hG⟩ : ∃ G : Fin (m + 1) → ℝ, G = fun j => 2 * ε / (A * s) * size g j := ⟨_, rfl⟩
  have Gs : ∀ j, 2 * (ε * size g j) = A * s * G j := fun j => by rw [hG]; field_simp; ring
  have test : ∀ v : Fin (m + 1) → ℝ, (∀ j, |v j| ≤ 1) →
      2 * E + (A * ∑ i, W i + ∑ j, (1 + v j) * (A * s * q j)) - A * s * (δ / 4) ≤ 2 * e + ∑ j, (1 + v j) * (A * s * G j) := by
    intro v hv
    have := tilt W sW inW (2 * ε) (fun j => ε * (1 + v j)) (fun j => by
      obtain ⟨v1, v2⟩ := abs_le.1 (hv j)
      have := mul_le_mul_of_nonneg_left v2 hε.le
      have : ε * (1 + v j) ≤ 2 * ε := by linarith
      exact ⟨mul_nonneg hε.le (by linarith), this⟩) cT c' g e hr
    have a1 : B * ∑ j, ε * (1 + v j) * nodeWeight W j = ∑ j, (1 + v j) * (A * s * q j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← qN]; ring
    have a2 : 2 * ∑ j, ε * (1 + v j) * size g j = ∑ j, (1 + v j) * (A * s * G j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← Gs]; ring
    rw [a1, a2] at this; linarith
  have qS : ∑ j, A * s * q j = B * (ε * ∑ i, nodeWeight W i) := by
    simp only [← qN]; rw [mul_sum, mul_sum]
  have T0 := test (fun _ => 0) fun _ => by simp
  simp only [add_zero, one_mul] at T0
  rw [qS] at T0
  have single : ∀ (i : Fin (m + 1)) (x : ℝ) (F : Fin (m + 1) → ℝ), ∑ j, (1 + if j = i then x else 0) * F j = ∑ j, F j + x * F i := by
    intro i x F
    simp only [add_mul, one_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have T1 := fun (i : Fin (m + 1)) (x : ℝ) (hx : |x| ≤ 1) => test (fun j => if j = i then x else 0) fun j => by
    show |if j = i then x else 0| ≤ 1
    split_ifs; exacts [hx, by simp]
  simp only [single, qS] at T1
  -- the upper bound
  have up : 2 * e + A * s * √(∑ j, G j ^ 2 / p j) ≤ 2 * E + (m + 1) * A * s * (1 + θ) := by
    refine le_trans (le_of_eq ?_) hc
    rw [halfWidth_eq, hG]; simp only
    rw [sqrt_scale _ _ (by positivity)]; field_simp; ring
  have GS : ∑ j, A * s * G j = A * s * ∑ j, G j := (mul_sum _ _ _).symm
  rw [GS] at T0
  simp only [GS] at T1
  have hθ3 : (m + 1) * A * s * θ ≤ A * s * (δ / 4) := by
    have := mul_le_mul_of_nonneg_left hθ2 As.le; linarith
  rw [pcE] at pcl
  obtain ⟨cl', sq⟩ := coeff_close (G := G) (q := q) (Φ := 2 * E) (M := (m + 1) * A * s) (e := 2 * e) (θ := (m + 1) * A * s * θ)
    As δ0 (fun i x hx => by have := T1 i x hx; linarith) (by linarith) (share_ge (G := G) hp p1) (by linarith) hθ3
  have cl : ∀ j, |G j - optWeight (m + 1) j| ≤ δ := fun j => by
    have a := q1 j
    have e : nodeWeight (fun i => s⁻¹ * W i) j / 2 ^ m = q j := by rw [hq]
    rw [e] at a
    have := abs_sub_le (G j) (q j) (optWeight (m + 1) j)
    linarith [cl' j]
  exact fun j => ⟨(nearW j).trans_le (mul_le_mul_of_nonneg_right m3 s0.le), shares G p hp p1 cl sq j⟩
end RheoOED
