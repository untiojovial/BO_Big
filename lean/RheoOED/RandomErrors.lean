import RheoOED.PatternWeights
import RheoOED.Universality
/-!
# Random errors and repetitions

A rule reads `W` and returns `c' + Σ g_{aj} k_a(W_j)`; its bias is at most `e`. The readings have independent errors,
and a fraction `p_j` of the repetitions is spent at `W_j`: the standard error is `ε (Σ_j |g_j|² / p_j)^{1/2}`, up to the
normalisation of `ε`. We minimise bias plus standard error over rules, settings and fractions.
-/
set_option linter.unusedSectionVars false
open Finset MeasureTheory Filter Topology
namespace RheoOED

/-! ### Shares -/

theorem share_sum {n : ℕ} {G p : Fin n → ℝ} (hp : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) :
    (∑ j, G j) ^ 2 + ∑ j, (G j - (∑ i, G i) * p j) ^ 2 / p j = ∑ j, G j ^ 2 / p j := by
  generalize hS : ∑ i, G i = S
  have : ∀ j, (G j - S * p j) ^ 2 / p j = G j ^ 2 / p j - 2 * S * G j + S ^ 2 * p j := fun j => by
    have := (hp j).ne'; field_simp; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, p1, hS]; ring

theorem share_ge {n : ℕ} {G p : Fin n → ℝ} (hp : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) :
    ∑ j, G j ≤ √(∑ j, G j ^ 2 / p j) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← share_sum hp p1]
  have : 0 ≤ ∑ j, (G j - (∑ i, G i) * p j) ^ 2 / p j := sum_nonneg fun j _ => by have := hp j; positivity
  linarith

/-- If the standard error is almost minimal, the fractions are almost proportional to the coefficients. -/
theorem share_close {n : ℕ} {w : Fin n → ℝ} (w1 : ∑ j, w j = 1) {τ : ℝ} (hτ : 0 < τ) : ∃ δ > 0, ∀ G p : Fin n → ℝ,
    (∀ j, 0 < p j) → ∑ j, p j = 1 → (∀ j, |G j - w j| ≤ δ) → √(∑ j, G j ^ 2 / p j) ≤ ∑ j, G j + δ → ∀ j, |p j - w j| < τ := by
  obtain ⟨δ, δ0, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ n * δ ≤ 1 ∧ n * δ ≤ τ / 4 ∧ (5 * δ ≤ (τ / 4) ^ 2 ∧ δ ≤ τ / 4) := by
    refine ⟨min (min 1 (τ / 4)) (min (min (1 / (n + 1)) (τ / (4 * (n + 1)))) ((τ / 4) ^ 2 / 5)), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (Nat.cast_nonneg n)).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) (Nat.cast_nonneg n)).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · have := (min_le_right (min 1 (τ / 4)) _).trans (min_le_right (min (1 / ((n : ℝ) + 1)) (τ / (4 * (n + 1)))) ((τ / 4) ^ 2 / 5))
      linarith
    · exact (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ, δ0, fun G p hp p1 hG hc j => ?_⟩
  have e := share_sum (G := G) hp p1
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, G i := ⟨_, rfl⟩
  rw [← hS] at e hc
  have S1 : |S - 1| ≤ n * δ := by
    rw [hS, ← w1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun i _ => hG i).trans (by simp))
  obtain ⟨a1, a2⟩ := abs_le.1 S1
  have S0 : 0 ≤ S := by linarith
  have pj : p j ≤ 1 := p1 ▸ single_le_sum (fun i _ => (hp i).le) (mem_univ j)
  have q0 : 0 ≤ ∑ i, G i ^ 2 / p i := sum_nonneg fun i _ => by have := hp i; positivity
  have sq : ∑ i, G i ^ 2 / p i ≤ (S + δ) ^ 2 := by
    rw [← Real.sq_sqrt q0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  have t : (G j - S * p j) ^ 2 ≤ 5 * δ := by
    have a : (G j - S * p j) ^ 2 / p j ≤ ∑ i, (G i - S * p i) ^ 2 / p i :=
      single_le_sum (f := fun i => (G i - S * p i) ^ 2 / p i) (fun i _ => by have := hp i; positivity) (mem_univ j)
    have b : (G j - S * p j) ^ 2 ≤ (G j - S * p j) ^ 2 / p j := le_div_self (sq_nonneg _) (hp j) pj
    nlinarith
  have t' : |G j - S * p j| ≤ τ / 4 := abs_le_of_sq_le_sq (t.trans d4.1) (by positivity)
  have t2 : |S * p j - p j| ≤ τ / 4 := by
    rw [show S * p j - p j = (S - 1) * p j by ring, abs_mul, abs_of_pos (hp j)]
    exact (mul_le_of_le_one_right (abs_nonneg _) pj).trans (S1.trans d3)
  have t3 := (hG j).trans d4.2
  rw [abs_le] at t' t2 t3
  rw [abs_lt]; constructor <;> linarith

/-! ### Rules -/

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

/-- The rule `c' + Σ g_{aj} k_a(W_j)` has bias at most `e`. -/
def IsRule {n : ℕ} (f : X → ℝ) (k : ι → X → ℕ → ℝ → ℝ) (W : Fin n → ℝ) (c' : ℝ) (g : ι → Fin n → ℝ) (e : ℝ) : Prop :=
  ∀ x, |f x - (c' + ∑ a, ∑ j, g a j * k a x 0 (W j))| ≤ e

/-- Euclidean size of the coefficients used at one setting. -/
noncomputable def size {n : ℕ} (g : ι → Fin n → ℝ) (j : Fin n) : ℝ := √(∑ a, g a j ^ 2)

/-- Bias plus standard error. -/
noncomputable def halfWidth {n : ℕ} (g : ι → Fin n → ℝ) (p : Fin n → ℝ) (e ε : ℝ) : ℝ :=
  e + ε * √(∑ j, (∑ a, g a j ^ 2) / p j)

/-- `2 |κ|`: the price of random errors. -/
noncomputable def noiseR (c : ι → Fin (m + 1) → ℝ) : ℝ := 2 * √(∑ a, c a (Fin.last m) ^ 2)

theorem size_nonneg {n : ℕ} (g : ι → Fin n → ℝ) (j : Fin n) : 0 ≤ size g j := Real.sqrt_nonneg _

theorem halfWidth_eq {n : ℕ} (g : ι → Fin n → ℝ) (p : Fin n → ℝ) (e ε : ℝ) :
    halfWidth g p e ε = e + ε * √(∑ j, size g j ^ 2 / p j) := by
  unfold halfWidth size
  simp only [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]

theorem halfWidth_ge {n : ℕ} (g : ι → Fin n → ℝ) {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (e : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    e + ε * ∑ j, size g j ≤ halfWidth g p e ε := by
  rw [halfWidth_eq]; have := mul_le_mul_of_nonneg_left (share_ge (G := size g) hp p1) hε; linarith

theorem noiseR_pos (hA : 0 < slopeA k c r σ) : 0 < noiseR c := by
  have := noiseB_pos hA
  unfold noiseB at this; unfold noiseR
  have h0 : 0 < ∑ a, |c a (Fin.last m)| := by linarith
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
  have : 0 < ∑ a, c a (Fin.last m) ^ 2 :=
    sum_pos' (fun a _ => sq_nonneg _) ⟨a, mem_univ a, by have := abs_ne_zero.1 ha; positivity⟩
  positivity

/-- Any rule is tested by any pair of materials. -/
theorem weak_dual {n : ℕ} {W : Fin n → ℝ} {c' e : ℝ} {g : ι → Fin n → ℝ} (h : IsRule f k W c' g e) {ω : P → ℝ} {u : ι → ℝ}
    (hu : ∑ a, u a ^ 2 = 1) {t z : Fin n → ℝ} (h0 : ∑ i, ω i = 0) (h2 : ∑ i, |ω i| = 2) (hz : ∀ j, |z j| ≤ 1)
    (rd : ∀ a j, ∑ i, ω i * k a (r i) 0 (W j) = 2 * t j * (u a * z j)) :
    ∑ i, ω i * f (r i) ≤ 2 * e + 2 * ∑ j, |t j| * size g j := by
  have s1 : ∑ i, ω i * f (r i) = ∑ i, ω i * (f (r i) - (c' + ∑ a, ∑ j, g a j * k a (r i) 0 (W j))) +
      ∑ j, 2 * t j * z j * ∑ a, g a j * u a := by
    have : ∀ i, ω i * f (r i) = ω i * (f (r i) - (c' + ∑ a, ∑ j, g a j * k a (r i) 0 (W j))) + ω i * c' +
        ∑ j, ∑ a, g a j * (ω i * k a (r i) 0 (W j)) := fun i => by
      rw [sum_comm (f := fun j a => g a j * (ω i * k a (r i) 0 (W j)))]
      have : ∑ a, ∑ j, g a j * (ω i * k a (r i) 0 (W j)) = ω i * ∑ a, ∑ j, g a j * k a (r i) 0 (W j) := by
        simp only [mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
      rw [this]; ring
    simp only [this, sum_add_distrib, ← sum_mul, h0, zero_mul, add_zero]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, rd]; ring
  have b1 : ∑ i, ω i * (f (r i) - (c' + ∑ a, ∑ j, g a j * k a (r i) 0 (W j))) ≤ 2 * e := by
    rw [← h2, sum_mul]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
  have b2 : ∑ j, 2 * t j * z j * ∑ a, g a j * u a ≤ 2 * ∑ j, |t j| * size g j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
    have cs : |∑ a, g a j * u a| ≤ size g j := by
      refine Real.abs_le_sqrt ?_
      have := sum_mul_sq_le_sq_mul_sq univ (fun a => g a j) u
      rwa [hu, mul_one] at this
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have : 2 * |t j| * |z j| ≤ 2 * |t j| := mul_le_of_le_one_right (by positivity) (hz j)
    calc _ ≤ 2 * |t j| * size g j := mul_le_mul this cs (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [s1]; exact add_le_add b1 b2

/-- Direction of the last coefficients. -/
theorem exists_dir (hB : 0 < noiseR c) : ∃ u : ι → ℝ, ∑ a, u a ^ 2 = 1 ∧ (∀ a, |u a| ≤ 1) ∧
    2 * ∑ a, u a * c a (Fin.last m) = noiseR c := by
  unfold noiseR at hB ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = √(∑ a, c a (Fin.last m) ^ 2) := ⟨_, rfl⟩
  rw [← hN] at hB ⊢
  have N0 : 0 < N := by linarith
  have N2 : N ^ 2 = ∑ a, c a (Fin.last m) ^ 2 := by rw [hN]; exact Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)
  have u1 : ∑ a, (c a (Fin.last m) / N) ^ 2 = 1 := by
    simp only [div_pow]; rw [← sum_div, ← N2, div_self (by positivity)]
  refine ⟨fun a => c a (Fin.last m) / N, u1, fun a => ?_, ?_⟩
  · refine abs_le_of_sq_le_sq (b := 1) ?_ zero_le_one |> fun z => z
    rw [one_pow, ← u1]
    exact single_le_sum (f := fun a => (c a (Fin.last m) / N) ^ 2) (fun a _ => sq_nonneg _) (mem_univ a)
  · have : ∀ a, c a (Fin.last m) / N * c a (Fin.last m) = c a (Fin.last m) ^ 2 / N := fun a => by ring
    simp only [this]; rw [← sum_div, ← N2, pow_two, mul_div_assoc, div_self N0.ne', mul_one]

/-- Lower bound with unequal levels, for designs near the end point. -/
theorem tilted_lower (h : Nondegenerate η E f k c₀ c r σ) (hA : 0 < slopeA k c r σ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ₁ > 0, ρ₁ ≤ η ∧ ∀ W : Fin (m + 1) → ℝ, StrictMono W → (∀ i, W i ∈ Set.Icc 0 ρ₁) → ∀ (T : ℝ) (t : Fin (m + 1) → ℝ),
      (∀ j, 0 ≤ t j ∧ t j ≤ T) → 2 * T * ∑ i, nodeWeight W i ≤ ρ₁ → ∀ c' g e, IsRule f k W c' g e →
      2 * E + (slopeA k c r σ * ∑ i, W i + noiseR c * ∑ j, t j * nodeWeight W j) -
          θ * (slopeA k c r σ * ∑ i, W i + noiseR c * (T * ∑ i, nodeWeight W i)) ≤ 2 * e + 2 * ∑ j, t j * size g j := by
  have hB := noiseR_pos hA
  obtain ⟨u, u1, u2, u3⟩ := exists_dir hB
  obtain ⟨ρ₁, ρ0, ρη, H⟩ := tilted_pair h hA u2 u3 hB hθ
  refine ⟨ρ₁, ρ0, ρη, fun W hW hW1 T t ht hT c' g e hr => ?_⟩
  obtain ⟨ω, m0, m2, ⟨z, z1, rd⟩, lb⟩ := H W hW hW1 T t (fun j => by rw [abs_of_nonneg (ht j).1]; exact (ht j).2) hT
  refine lb.trans ((weak_dual hr u1 m0 m2 z1 rd).trans (le_of_eq ?_))
  simp only [abs_of_nonneg (ht _).1]

/-- Lower bound for all designs and all rules. -/
theorem rule_lower (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) : ∃ ρ₁ > 0, ∃ g₀ > 0, ∀ ε, 0 ≤ ε → ∀ W : Fin (m + 1) → ℝ, Monotone W →
      (∀ i, W i ∈ Set.Icc 0 η) → ∀ c' g e, IsRule f k W c' g e →
      2 * E + g₀ ≤ 2 * (e + ε * ∑ j, size g j) ∨
      (StrictMono W ∧ (∀ i, W i ≤ ρ₁) ∧
        2 * E + (1 - θ) * patternCost (slopeA k c r σ) (noiseR c * ε) W ≤ 2 * (e + ε * ∑ j, size g j)) := by
  have cP : 0 < Fintype.card P := by rw [h.card]; omega
  haveI : Nonempty P := Fintype.card_pos_iff.mp cP
  haveI : Nonempty X := ⟨r (Classical.arbitrary P)⟩
  have hB := noiseR_pos hA
  obtain ⟨ρ₁, ρ0, ρη, H⟩ := tilted_lower h hA hθ
  obtain ⟨g₀, g0, hg⟩ := hM ρ₁ ρ0
  have t1 : 0 < 1 - θ := by linarith
  refine ⟨ρ₁, ρ0, min g₀ ((1 - θ) * (noiseR c * (ρ₁ / 2))), lt_min g0 (by positivity), fun ε hε W hWm hW c' g e hr => ?_⟩
  have sz : 0 ≤ ε * ∑ j, size g j := mul_nonneg hε (sum_nonneg fun j _ => size_nonneg g j)
  -- without noise
  have bias : ambiguity f (fun a x => k a x 0) W 0 ≤ 2 * e := by
    have := ambiguity_le h.hf (k := fun a x => k a x 0) (W := W) (fun a j => h.cont_x a (Nat.zero_le _) (hW j)) le_rfl hr
    simpa using this
  have far : ∀ W' : Fin (m + 1) → ℝ, (∀ i, W' i ∈ Set.Icc 0 η) → (∃ i, ρ₁ ≤ W' i) → (∀ i, ∃ j, W' j = W i) →
      2 * E + min g₀ ((1 - θ) * (noiseR c * (ρ₁ / 2))) ≤ 2 * (e + ε * ∑ j, size g j) := fun W' h1 h2 h3 => by
    have a := (hg W' h1 h2).trans ((ambiguity_sub h.hf h3 le_rfl).trans bias)
    linarith [min_le_left g₀ ((1 - θ) * (noiseR c * (ρ₁ / 2)))]
  by_cases hf : ∃ i, ρ₁ ≤ W i
  · exact Or.inl (far W hW hf fun i => ⟨i, rfl⟩)
  push_neg at hf
  obtain ⟨W', w1, w2, w3, w4⟩ := complete_design ρ0 fun i => ⟨(hW i).1, (hf i).le⟩
  by_cases inj : Function.Injective W
  swap
  · obtain ⟨j, hj⟩ := w4.resolve_left inj
    exact Or.inl (far W' (fun i => ⟨(w2 i).1, (w2 i).2.trans ρη⟩) ⟨j, hj.ge⟩ w3)
  have sW := hWm.strictMono_of_injective inj
  have D0 : 0 < ∑ i, nodeWeight W i := sum_pos (fun i _ => nodeWeight_pos sW i) univ_nonempty
  have S0 : 0 ≤ slopeA k c r σ * ∑ i, W i := mul_nonneg hA.le (sum_nonneg fun i _ => (hW i).1)
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (ρ₁ / 2 / ∑ i, nodeWeight W i) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε' := hε' ▸ le_min hε (by positivity)
  have εD : ε' * ∑ i, nodeWeight W i = min (ε * ∑ i, nodeWeight W i) (ρ₁ / 2) := by
    rw [hε', min_mul_of_nonneg _ _ D0.le, div_mul_cancel₀ _ D0.ne']
  have lb := H W sW (fun i => ⟨(hW i).1, (hf i).le⟩) ε' (fun _ => ε') (fun _ => ⟨ε0, le_rfl⟩) (by
    rw [mul_assoc, εD]; linarith [min_le_right (ε * ∑ i, nodeWeight W i) (ρ₁ / 2)]) c' g e hr
  rw [← mul_sum, ← mul_sum, εD] at lb
  have le : ε' * ∑ j, size g j ≤ ε * ∑ j, size g j :=
    mul_le_mul_of_nonneg_right (hε' ▸ min_le_left _ _) (sum_nonneg fun j _ => size_nonneg g j)
  rcases le_total (ε * ∑ i, nodeWeight W i) (ρ₁ / 2) with c1 | c1
  · right
    rw [min_eq_left c1] at lb
    refine ⟨sW, fun i => (hf i).le, ?_⟩
    unfold patternCost; rw [mul_assoc (noiseR c)]; linarith
  · left
    rw [min_eq_right c1] at lb
    have := min_le_right g₀ ((1 - θ) * (noiseR c * (ρ₁ / 2)))
    nlinarith [mul_nonneg t1.le S0]
end RheoOED
