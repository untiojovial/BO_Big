import RheoOED.Material
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
/-!
# Two materials with a prescribed signed difference
-/
open MeasureTheory
namespace RheoOED

/-- From a probability `ρ`, a map `R` into the band and a weight `|g| ≤ 1` of mean `θ ≥ 0`, two materials
that differ by `θ δ₀ - R_*(g ρ)`. -/
theorem pair_lemma {a b : ℝ} (ha : 0 < a) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {R g : ℝ → ℝ}
    (hR : Continuous R) (hg : Continuous g) (hab : ∀ x, a ≤ R x ∧ R x ≤ b) (h1 : ∀ x, |g x| ≤ 1)
    (hθ : 0 ≤ ∫ x, g x ∂ρ) : ∃ μ ν : Measure ℝ, IsMaterial a b μ ∧ IsMaterial a b ν ∧
      permanent μ - permanent ν = ∫ x, g x ∂ρ ∧
      ∀ k : ℝ → ℝ, Continuous k → (∃ C, ∀ x, |k x| ≤ C) →
        ∫ r, k r ∂μ - ∫ r, k r ∂ν = (∫ x, g x ∂ρ) * k 0 - ∫ x, g x * k (R x) ∂ρ := by
  set θ := ∫ x, g x ∂ρ with hθd
  have d0 : ∀ x, 0 ≤ 1 - g x := fun x => by have := (abs_le.1 (h1 x)).2; linarith
  have ig : Integrable g ρ := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall h1)
  have id : Integrable (fun x => 1 - g x) ρ := (integrable_const _).sub ig
  have θ1 : θ ≤ 1 := by
    have := integral_mono ig (integrable_const (1 : ℝ)) fun x => (abs_le.1 (h1 x)).2
    simpa using this
  set D : Measure ℝ := ρ.withDensity fun x => ENNReal.ofReal (1 - g x) with hD
  have mD : D Set.univ = ENNReal.ofReal (1 - θ) := by
    rw [hD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal id (Filter.Eventually.of_forall d0),
      integral_sub (integrable_const _) ig]
    simp [hθd]
  haveI : IsFiniteMeasure D := ⟨by rw [mD]; exact ENNReal.ofReal_lt_top⟩
  let ν : Measure ℝ := ρ.map R
  let μ : Measure ℝ := ENNReal.ofReal θ • Measure.dirac 0 + D.map R
  have pν : IsProbabilityMeasure ν := isProbabilityMeasure_map hR.aemeasurable
  have pμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      Measure.map_apply hR.measurable MeasurableSet.univ, Set.preimage_univ, mD]
    rw [← ENNReal.ofReal_add hθ (by linarith)]; simp⟩
  have band : ∀ τ : Measure ℝ, ∀ᵐ r ∂(τ.map R), a ≤ r ∧ r ≤ b := fun τ => by
    rw [ae_map_iff hR.aemeasurable (measurableSet_Icc (a := a) (b := b))]
    exact Filter.Eventually.of_forall hab
  have z : ∀ τ : Measure ℝ, (τ.map R) {0} = 0 := fun τ => by
    rw [Measure.map_apply hR.measurable (measurableSet_singleton 0)]
    have : R ⁻¹' {0} = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; have := (hab x).1; linarith
    rw [this]; simp
  haveI fμ : IsFiniteMeasure (ENNReal.ofReal θ • Measure.dirac (0 : ℝ)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  refine ⟨μ, ν, ⟨pμ, ?_⟩, ⟨pν, (band ρ).mono fun r h => Or.inr h⟩, ?_, fun k hk ⟨C, hC⟩ => ?_⟩
  · refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, (band D).mono fun r h => Or.inr h⟩
    rw [ae_dirac_iff]
    · exact Or.inl rfl
    · exact (measurableSet_singleton 0).union measurableSet_Icc
  · have p1 : permanent μ = θ := by
      simp only [permanent, Measure.real, μ, Measure.add_apply, Measure.smul_apply, z, add_zero]
      simp [hθ]
    have p2 : permanent ν = 0 := by simp only [permanent, Measure.real, ν, z]; simp
    rw [p1, p2, sub_zero]
  · have bk : ∀ (τ : Measure ℝ) [IsFiniteMeasure τ], Integrable k τ := fun τ _ =>
      (integrable_const C).mono' hk.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    have e1 : ∫ r, k r ∂μ = θ * k 0 + ∫ x, (1 - g x) * k (R x) ∂ρ := by
      simp only [μ]
      rw [integral_add_measure (bk _) (bk _), integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal hθ, integral_map hR.aemeasurable hk.aestronglyMeasurable, hD,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (d0 _), smul_eq_mul]
    have e2 : ∫ r, k r ∂ν = ∫ x, k (R x) ∂ρ := by
      simp only [ν]; rw [integral_map hR.aemeasurable hk.aestronglyMeasurable]
    have i1 : Integrable (fun x => k (R x)) ρ := (integrable_const C).mono'
      (hk.comp hR).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC _)
    have i2 : Integrable (fun x => g x * k (R x)) ρ := (integrable_const C).mono'
      (hg.mul (hk.comp hR)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h1 x)).trans (hC _))
    have e3 : ∫ x, (1 - g x) * k (R x) ∂ρ = ∫ x, k (R x) ∂ρ - ∫ x, g x * k (R x) ∂ρ := by
      rw [← integral_sub i1 i2]; congr 1; ext x; ring
    rw [e1, e2, e3]; ring
end RheoOED
