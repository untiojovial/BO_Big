import RheoOED.LowerCirc
import RheoOED.LowerPoint
import RheoOED.PairMeasure
/-!
# Theorem 14 (i), lower half: two materials that no frequency above `w` tells apart
-/
open Real MeasureTheory
namespace RheoOED

/-- **Two materials.** The difference of the permanent parts is of order `exp (-A_h)`, and no
frequency above `w` sees more than `exp (-A_1)`. -/
theorem lower_pair {a b w c h : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) (c0 : 0 < c) (ch : c < h)
    (h1 : h < 1) (pa : halfTan w a = (h - c) / (1 - h * c)) (pb : halfTan w b = (h + c) / (1 + h * c)) :
    ∃ c₂ C₃ : ℝ, 0 < c₂ ∧ 0 < C₃ ∧ ∀ s : Finset ℕ, ∃ μ ν : Measure ℝ,
      IsMaterial a b μ ∧ IsMaterial a b ν ∧
      c₂ * exp (-∑ i ∈ s, slitA (slitSeq c i) (posSeq c h i)) -
        C₃ * exp (-∑ i ∈ s, slitA (slitSeq c i) 1) ≤ permanent μ - permanent ν ∧
      ∀ x, w ≤ x → |storageModulus μ x - storageModulus ν x| ≤ C₃ * exp (-∑ i ∈ s, slitA (slitSeq c i) 1) ∧
        |lossModulus μ x - lossModulus ν x| ≤ C₃ * exp (-∑ i ∈ s, slitA (slitSeq c i) 1) := by
  have h0 := c0.trans ch
  have c1 := ch.trans h1
  obtain ⟨α, α0, H⟩ := weights ha hab hw c0 ch h1 pa pb
  have qc : 0 < √(1 - c ^ 2) := sqrt_pos.2 (by nlinarith)
  have qh : 0 < √(h ^ 2 - c ^ 2) := sqrt_pos.2 (by nlinarith)
  have hh : 0 < 1 - h := by linarith
  refine ⟨α / √(h ^ 2 - c ^ 2), α * (4 / (√(1 - c ^ 2) * (1 - h))), by positivity, by positivity,
    fun s => ?_⟩
  obtain ⟨g, R, gc, hR, g1, hRab, z0, z1⟩ := H s
  have T := theta_bound c0 ch h1 s α0 z0
  have e0 : 0 < eb c h s := by unfold eb; positivity
  have eC : α * (4 / (√(1 - c ^ 2) * (1 - h))) * exp (-∑ i ∈ s, slitA (slitSeq c i) 1) =
      α * (4 * eb c h s) := by unfold eb; ring
  rw [eC]
  have goal1 : α / √(h ^ 2 - c ^ 2) * exp (-∑ i ∈ s, slitA (slitSeq c i) (posSeq c h i)) -
      α * (4 * eb c h s) ≤ ∫ x, g x ∂circ := by
    refine le_trans ?_ T
    rw [div_mul_eq_mul_div, ← mul_div_assoc', mul_sub]
    nlinarith [mul_pos α0 e0]
  rcases le_or_lt 0 (∫ x, g x ∂circ) with hθ | hθ
  swap
  · have m : IsMaterial a b (Measure.dirac a) := ⟨inferInstance, by
      rw [ae_dirac_iff]
      · exact Or.inr ⟨le_rfl, hab.le⟩
      · exact (measurableSet_singleton 0).union measurableSet_Icc⟩
    refine ⟨_, _, m, m, by rw [sub_self]; linarith, fun x _ => ?_⟩
    rw [sub_self, sub_self, abs_zero]; exact ⟨by positivity, by positivity⟩
  obtain ⟨μ, ν, mμ, mν, pe, K⟩ := pair_lemma ha circ hR gc hRab g1 hθ
  refine ⟨μ, ν, mμ, mν, by rw [pe]; exact goal1, fun x hx => ?_⟩
  have x0 := hw.trans_le hx
  have den : ∀ r : ℝ, 0 < r ^ 2 + x ^ 2 := fun r => by positivity
  have c1' : Continuous fun r : ℝ => x ^ 2 / (r ^ 2 + x ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => (den r).ne'
  have c2' : Continuous fun r : ℝ => x * r / (r ^ 2 + x ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => (den r).ne'
  have b1' : ∀ r : ℝ, |x ^ 2 / (r ^ 2 + x ^ 2)| ≤ 1 := fun r => by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (den r).le), div_le_one (den r)]
    nlinarith [sq_nonneg r]
  have b2' : ∀ r : ℝ, |x * r / (r ^ 2 + x ^ 2)| ≤ 1 := fun r => by
    rw [abs_div, abs_of_pos (den r), div_le_one (den r), abs_le]
    constructor <;> nlinarith [sq_nonneg (x - r), sq_nonneg (x + r)]
  have D1 := K _ c1' ⟨1, b1'⟩
  have D2 := K _ c2' ⟨1, b2'⟩
  have gi : ∀ {f : ℝ → ℝ}, Continuous f → (∀ x, |f x| ≤ 1) → Integrable f circ := fun hf hb =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have i1 : Integrable (fun ψ => g ψ * (x ^ 2 / (R ψ ^ 2 + x ^ 2))) circ :=
    gi (gc.mul (c1'.comp hR)) fun y => by
      rw [abs_mul]; exact mul_le_one₀ (g1 y) (abs_nonneg _) (b1' (R y))
  have i2 : Integrable (fun ψ => g ψ * (x * R ψ / (R ψ ^ 2 + x ^ 2))) circ :=
    gi (gc.mul (c2'.comp hR)) fun y => by
      rw [abs_mul]; exact mul_le_one₀ (g1 y) (abs_nonneg _) (b2' (R y))
  have i0 : Integrable g circ := gi gc g1
  have e3 : ∀ ψ, g ψ * (1 - x ^ 2 / (R ψ ^ 2 + x ^ 2)) = g ψ - g ψ * (x ^ 2 / (R ψ ^ 2 + x ^ 2)) :=
    fun ψ => by ring
  have i3 : Integrable (fun ψ => g ψ * (1 - x ^ 2 / (R ψ ^ 2 + x ^ 2))) circ := by
    simp only [e3]; exact i0.sub i1
  have RB := reading_bound c0 ch h1 s α0 i3 i2 (pc_spec hw hx).1 (z1 x hx)
  have k10 : x ^ 2 / ((0 : ℝ) ^ 2 + x ^ 2) = 1 := by field_simp
  have k20 : x * 0 / ((0 : ℝ) ^ 2 + x ^ 2) = 0 := by simp
  constructor
  · have : storageModulus μ x - storageModulus ν x = ∫ ψ, g ψ * (1 - x ^ 2 / (R ψ ^ 2 + x ^ 2)) ∂circ := by
      simp only [e3]; rw [integral_sub i0 i1]
      unfold storageModulus; rw [D1, k10, mul_one]
    rw [this]; exact RB.1
  · have : lossModulus μ x - lossModulus ν x = -∫ ψ, g ψ * (x * R ψ / (R ψ ^ 2 + x ^ 2)) ∂circ := by
      unfold lossModulus; rw [D2, k20, mul_zero, zero_sub]
    rw [this, abs_neg]; exact RB.2
end RheoOED
