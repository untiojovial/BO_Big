import RheoOED.PartialFractions
import RheoOED.Phase
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Finset
namespace RheoOED

/-- A material: a probability measure of relaxation rates carried by `{0} ∪ [a,b]`. -/
def IsMaterial (a b : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ r ∂μ, r = 0 ∨ (a ≤ r ∧ r ≤ b)

/-- The permanent fraction of the stiffness. -/
noncomputable def permanent (μ : Measure ℝ) : ℝ := μ.real {0}

/-- Storage and loss moduli at frequency `w`. -/
noncomputable def storageModulus (μ : Measure ℝ) (w : ℝ) : ℝ := ∫ r, w ^ 2 / (r ^ 2 + w ^ 2) ∂μ
noncomputable def lossModulus (μ : Measure ℝ) (w : ℝ) : ℝ := ∫ r, w * r / (r ^ 2 + w ^ 2) ∂μ

variable {n : ℕ}

/-- Differences of permanent fraction between two materials whose readings at the frequencies `ω`
differ by at most `2ε`: the supremum of this set is the ambiguity `Δ_ε`. -/
def ambiguitySet (a b : ℝ) (ω : Fin n → ℝ) (ε : ℝ) : Set ℝ :=
  {d | ∃ μ ν : Measure ℝ, IsMaterial a b μ ∧ IsMaterial a b ν ∧
    (∀ j, |storageModulus μ (ω j) - storageModulus ν (ω j)| ≤ 2 * ε ∧
          |lossModulus μ (ω j) - lossModulus ν (ω j)| ≤ 2 * ε) ∧
    d = permanent μ - permanent ν}

/-- `c + Σ_j (α_j K'_j + β_j K''_j)`. -/
noncomputable def comb (ω : Fin n → ℝ) (c : ℝ) (α β : Fin n → ℝ) (r : ℝ) : ℝ :=
  c + ∑ j, (α j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) + β j * (ω j * r / (r ^ 2 + ω j ^ 2)))

theorem storage_integrable {w : ℝ} (hw : 0 < w) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun r => w ^ 2 / (r ^ 2 + w ^ 2)) μ := by
  have hc : Continuous fun r : ℝ => w ^ 2 / (r ^ 2 + w ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg r]

theorem loss_integrable {w : ℝ} (hw : 0 < w) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun r => w * r / (r ^ 2 + w ^ 2)) μ := by
  have hc : Continuous fun r : ℝ => w * r / (r ^ 2 + w ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < r ^ 2 + w ^ 2 by positivity),
    div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (r - w), sq_nonneg (r + w), sq_nonneg r, sq_nonneg w]

theorem comb_integral (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j) (c : ℝ) (α β : Fin n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (comb ω c α β) μ ∧ ∫ r, comb ω c α β r ∂μ =
      c + ∑ j, (α j * storageModulus μ (ω j) + β j * lossModulus μ (ω j)) := by
  have i1 : ∀ j, Integrable (fun r => α j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) +
      β j * (ω j * r / (r ^ 2 + ω j ^ 2))) μ := fun j =>
    ((storage_integrable (hω j) μ).const_mul _).add ((loss_integrable (hω j) μ).const_mul _)
  have i2 := integrable_finset_sum univ fun j _ => i1 j
  refine ⟨(integrable_const c).add i2, ?_⟩
  unfold comb
  rw [integral_add (integrable_const c) i2, integral_finset_sum _ fun j _ => i1 j]
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [integral_add ((storage_integrable (hω j) μ).const_mul _)
    ((loss_integrable (hω j) μ).const_mul _), integral_const_mul, integral_const_mul]
  rfl

theorem indicator_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ) :
    Integrable (Set.indicator {0} fun _ : ℝ => M) μ ∧
      ∫ r, Set.indicator {0} (fun _ : ℝ => M) r ∂μ = M * permanent μ := by
  have hm : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  refine ⟨(integrable_const M).indicator hm, ?_⟩
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]; rfl

theorem permanent_nonneg (μ : Measure ℝ) : 0 ≤ permanent μ := measureReal_nonneg

/-- Any combination that equals `M` at `0` and stays in `[0,1]` on `[a,b]` bounds the ambiguity. -/
theorem ambiguity_upper {a b : ℝ} (ha : 0 < a) (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j) (c M ε : ℝ)
    (α β : Fin n → ℝ) (h0 : comb ω c α β 0 = M)
    (h1 : ∀ r, a ≤ r → r ≤ b → 0 ≤ comb ω c α β r ∧ comb ω c α β r ≤ 1)
    {d : ℝ} (hd : d ∈ ambiguitySet a b ω ε) :
    M * d ≤ 1 + 2 * ε * ∑ j, (|α j| + |β j|) := by
  obtain ⟨μ, ν, ⟨pμ, sμ⟩, ⟨pν, sν⟩, hr, rfl⟩ := hd
  obtain ⟨iμ, eμ⟩ := comb_integral ω hω c α β μ
  obtain ⟨iν, eν⟩ := comb_integral ω hω c α β ν
  obtain ⟨jμ, fμ⟩ := indicator_integral μ M
  obtain ⟨jν, fν⟩ := indicator_integral ν (M - 1)
  have l1 : M * permanent μ ≤ ∫ r, comb ω c α β r ∂μ := by
    rw [← fμ]
    refine integral_mono_ae jμ iμ (sμ.mono fun r hr => ?_)
    rcases hr with rfl | ⟨q1, q2⟩
    · simp [h0]
    · have : r ≠ 0 := by linarith
      simpa [this] using (h1 r q1 q2).1
  have l2 : ∫ r, comb ω c α β r ∂ν ≤ 1 + (M - 1) * permanent ν := by
    have e1 : ∫ r, ((1 : ℝ) + Set.indicator {0} (fun _ : ℝ => M - 1) r) ∂ν =
        1 + (M - 1) * permanent ν := by
      rw [integral_add (integrable_const _) jν, fν]; simp
    rw [← e1]
    refine integral_mono_ae iν ((integrable_const _).add jν) (sν.mono fun r hr => ?_)
    rcases hr with rfl | ⟨q1, q2⟩
    · simp [h0]
    · have : r ≠ 0 := by linarith
      simpa [this] using (h1 r q1 q2).2
  have l3 : (∫ r, comb ω c α β r ∂μ) - ∫ r, comb ω c α β r ∂ν ≤ 2 * ε * ∑ j, (|α j| + |β j|) := by
    rw [eμ, eν, mul_sum, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨r1, r2⟩ := hr j
    have t1 : α j * (storageModulus μ (ω j) - storageModulus ν (ω j)) ≤ |α j| * (2 * ε) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left r1 (abs_nonneg _))
    have t2 : β j * (lossModulus μ (ω j) - lossModulus ν (ω j)) ≤ |β j| * (2 * ε) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left r2 (abs_nonneg _))
    linarith
  have := permanent_nonneg ν
  linarith

/-! ### Materials with finitely many rates -/

noncomputable def atoms {κ : Type*} [Fintype κ] (x m : κ → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (m i) • Measure.dirac (x i)

theorem atoms_integral {κ : Type*} [Fintype κ] (x m : κ → ℝ) (hm : ∀ i, 0 ≤ m i) (f : ℝ → ℝ) :
    ∫ r, f r ∂(atoms x m) = ∑ i, m i * f (x i) := by
  unfold atoms
  rw [integral_finset_sum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atoms_material {κ : Type*} [Fintype κ] {a b : ℝ} (x m : κ → ℝ) (hm : ∀ i, 0 ≤ m i)
    (h1 : ∑ i, m i = 1) (hx : ∀ i, x i = 0 ∨ (a ≤ x i ∧ x i ≤ b)) : IsMaterial a b (atoms x m) := by
  constructor
  · constructor
    unfold atoms
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hm i, h1, ENNReal.ofReal_one]
  · have hs : MeasurableSet {r : ℝ | r = 0 ∨ (a ≤ r ∧ r ≤ b)} :=
      (measurableSet_singleton 0).union measurableSet_Icc
    rw [ae_iff]
    unfold atoms
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine sum_eq_zero fun i _ => ?_
    have e : Measure.dirac (x i) {r : ℝ | ¬(r = 0 ∨ (a ≤ r ∧ r ≤ b))} = 0 := by
      rw [Measure.dirac_apply' _ (show MeasurableSet {r : ℝ | ¬(r = 0 ∨ (a ≤ r ∧ r ≤ b))} from
        hs.compl), Set.indicator_of_notMem]
      exact fun z => z (hx i)
    rw [e, mul_zero]

theorem atoms_permanent {κ : Type*} [Fintype κ] (x m : κ → ℝ) (hm : ∀ i, 0 ≤ m i) :
    permanent (atoms x m) = ∑ i, if x i = 0 then m i else 0 := by
  have hs : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have : permanent (atoms x m) = ∫ r, Set.indicator {0} (fun _ : ℝ => (1:ℝ)) r ∂(atoms x m) := by
    rw [integral_indicator hs, setIntegral_const]; simp [permanent]
  rw [this, atoms_integral x m hm]
  refine sum_congr rfl fun i _ => ?_
  by_cases q : x i = 0 <;> simp [q]

end RheoOED
