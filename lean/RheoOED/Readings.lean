import RheoOED.Divided
import RheoOED.Law

/-!
# Ambiguity of a general family of measurements

A material is a probability measure `μ` on a compact space `X`. Setting `w` gives the readings
`∫ k a x w dμ(x)`, one for each component `a : ι` (one component for a real reading, two for a complex
one), each with error at most `ε`. The target is `∫ f dμ`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory
namespace RheoOED

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}

/-- Differences of the target between two materials whose readings at the settings `W` differ by at
most `2ε`. -/
def confusable (f : X → ℝ) (k : ι → X → ℝ → ℝ) (W : Fin n → ℝ) (ε : ℝ) : Set ℝ :=
  {d | ∃ μ ν : Measure X, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∀ a j, |∫ x, k a x (W j) ∂μ - ∫ x, k a x (W j) ∂ν| ≤ 2 * ε) ∧ d = ∫ x, f x ∂μ - ∫ x, f x ∂ν}

/-- The worst-case ambiguity `Δ_ε(W)`. -/
noncomputable def ambiguity (f : X → ℝ) (k : ι → X → ℝ → ℝ) (W : Fin n → ℝ) (ε : ℝ) : ℝ :=
  sSup (confusable f k W ε)

theorem integrable_cont {g : X → ℝ} (hg : Continuous g) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC x trivial)

theorem confusable_nonempty [Nonempty X] (f : X → ℝ) (k : ι → X → ℝ → ℝ) (W : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (confusable f k W ε).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨0, Measure.dirac x, Measure.dirac x, inferInstance, inferInstance, fun a j => by simp [hε], by simp⟩

/-- Every affine rule bounds the ambiguity. -/
theorem confusable_le [Fintype ι] {f : X → ℝ} (hf : Continuous f) {k : ι → X → ℝ → ℝ} {W : Fin n → ℝ}
    (hk : ∀ a j, Continuous fun x => k a x (W j)) {ε E c : ℝ} {g : ι → Fin n → ℝ}
    (h : ∀ x, |f x - (c + ∑ a, ∑ j, g a j * k a x (W j))| ≤ E) {d : ℝ} (hd : d ∈ confusable f k W ε) :
    d ≤ 2 * E + 2 * ε * ∑ a, ∑ j, |g a j| := by
  obtain ⟨μ, ν, pμ, pν, hr, rfl⟩ := hd
  have hp : Continuous fun x => c + ∑ a, ∑ j, g a j * k a x (W j) := by
    refine continuous_const.add (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun j _ => ?_)
    exact continuous_const.mul (hk a j)
  have ev : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], ∫ x, (c + ∑ a, ∑ j, g a j * k a x (W j)) ∂ρ =
      c + ∑ a, ∑ j, g a j * ∫ x, k a x (W j) ∂ρ := by
    intro ρ _
    have i1 : ∀ a j, Integrable (fun x => g a j * k a x (W j)) ρ := fun a j =>
      (integrable_cont (hk a j) ρ).const_mul _
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun j _ => i1 a j),
      integral_finset_sum _ fun a _ => integrable_finset_sum _ fun j _ => i1 a j]
    simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ fun j _ => i1 a j]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  have bd : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
      |∫ x, f x ∂ρ - ∫ x, (c + ∑ a, ∑ j, g a j * k a x (W j)) ∂ρ| ≤ E := by
    intro ρ _
    rw [← integral_sub (integrable_cont hf ρ) (integrable_cont hp ρ)]
    have := norm_integral_le_of_norm_le_const (μ := ρ) (C := E) (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))
    simpa using this
  have b1 := (abs_le.mp (bd μ)).2
  have b2 := (abs_le.mp (bd ν)).1
  have b3 : (∫ x, (c + ∑ a, ∑ j, g a j * k a x (W j)) ∂μ) - ∫ x, (c + ∑ a, ∑ j, g a j * k a x (W j)) ∂ν ≤
      2 * ε * ∑ a, ∑ j, |g a j| := by
    rw [ev μ, ev ν, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hr a j) (abs_nonneg _)
  linarith

theorem confusable_bdd {f : X → ℝ} (hf : Continuous f) (k : ι → X → ℝ → ℝ) (W : Fin n → ℝ) (ε : ℝ) :
    BddAbove (confusable f k W ε) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C + C, ?_⟩
  rintro d ⟨μ, ν, pμ, pν, -, rfl⟩
  have b : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], |∫ x, f x ∂ρ| ≤ C := fun ρ _ => by
    have := norm_integral_le_of_norm_le_const (μ := ρ) (C := C) (Filter.Eventually.of_forall fun x => hC x trivial)
    simpa using this
  linarith [(abs_le.mp (b μ)).2, (abs_le.mp (b ν)).1]

theorem ambiguity_le [Nonempty X] [Fintype ι] {f : X → ℝ} (hf : Continuous f) {k : ι → X → ℝ → ℝ} {W : Fin n → ℝ}
    (hk : ∀ a j, Continuous fun x => k a x (W j)) {ε E c : ℝ} (hε : 0 ≤ ε) {g : ι → Fin n → ℝ}
    (h : ∀ x, |f x - (c + ∑ a, ∑ j, g a j * k a x (W j))| ≤ E) :
    ambiguity f k W ε ≤ 2 * E + 2 * ε * ∑ a, ∑ j, |g a j| :=
  csSup_le (confusable_nonempty f k W hε) fun _ hd => confusable_le hf hk h hd

theorem ambiguity_mono [Nonempty X] {f : X → ℝ} (hf : Continuous f) (k : ι → X → ℝ → ℝ) (W : Fin n → ℝ) {ε ε' : ℝ}
    (h0 : 0 ≤ ε) (h : ε ≤ ε') : ambiguity f k W ε ≤ ambiguity f k W ε' :=
  csSup_le_csSup (confusable_bdd hf k W ε') (confusable_nonempty f k W h0)
    fun _ ⟨μ, ν, pμ, pν, hr, e⟩ => ⟨μ, ν, pμ, pν, fun a j => (hr a j).trans (by linarith), e⟩

/-! ### Signed weights on finitely many points -/

variable {P : Type*} [Fintype P]

noncomputable def pointMass (r : P → X) (m : P → ℝ) : Measure X := ∑ i, ENNReal.ofReal (m i) • Measure.dirac (r i)

theorem pointMass_integral (r : P → X) {m : P → ℝ} (hm : ∀ i, 0 ≤ m i) {g : X → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(pointMass r m) = ∑ i, m i * g (r i) := by
  have sg : StronglyMeasurable g := hg.stronglyMeasurable
  unfold pointMass
  rw [integral_finset_sum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac' _ _ sg, ENNReal.toReal_ofReal (hm i), smul_eq_mul]
  · intro i _
    exact (integrable_cont hg _).smul_measure ENNReal.ofReal_ne_top

theorem pointMass_prob (r : P → X) {m : P → ℝ} (hm : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) :
    IsProbabilityMeasure (pointMass r m) := by
  constructor
  unfold pointMass
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hm i, h1, ENNReal.ofReal_one]

/-- Signed weights of total mass `0` and total variation `2` are a difference of two materials. -/
theorem le_ambiguity {f : X → ℝ} (hf : Continuous f) {k : ι → X → ℝ → ℝ} {W : Fin n → ℝ}
    (hk : ∀ a j, Continuous fun x => k a x (W j)) {ε : ℝ} (r : P → X) (σ : P → ℝ) (h0 : ∑ i, σ i = 0)
    (h2 : ∑ i, |σ i| = 2) (hr : ∀ a j, |∑ i, σ i * k a (r i) (W j)| ≤ 2 * ε) :
    ∑ i, σ i * f (r i) ≤ ambiguity f k W ε := by
  set p : P → ℝ := fun i => (|σ i| + σ i) / 2
  set q : P → ℝ := fun i => (|σ i| - σ i) / 2
  have hp : ∀ i, 0 ≤ p i := fun i => by have := neg_abs_le (σ i); simp only [p]; linarith
  have hq : ∀ i, 0 ≤ q i := fun i => by have := le_abs_self (σ i); simp only [q]; linarith
  have p1 : ∑ i, p i = 1 := by simp only [p]; rw [← sum_div, sum_add_distrib, h0, h2]; norm_num
  have q1 : ∑ i, q i = 1 := by simp only [q]; rw [← sum_div, sum_sub_distrib, h0, h2]; norm_num
  have e : ∀ g : X → ℝ, Continuous g → ∫ x, g x ∂(pointMass r p) - ∫ x, g x ∂(pointMass r q) = ∑ i, σ i * g (r i) := by
    intro g hg
    rw [pointMass_integral r hp hg, pointMass_integral r hq hg, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [p, q]; ring
  refine le_csSup (confusable_bdd hf k W ε) ⟨pointMass r p, pointMass r q, pointMass_prob r hp p1,
    pointMass_prob r hq q1, fun a j => ?_, (e f hf).symm⟩
  rw [e _ (hk a j)]; exact hr a j

end RheoOED
