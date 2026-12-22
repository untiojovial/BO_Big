import RheoOED.FreqCert
/-!
# The ambiguity of a set of frequencies as an instance of the general one
-/
open MeasureTheory Finset
namespace RheoOED

variable {a b w : ℝ}

theorem rates_meas (a b : ℝ) : MeasurableSet (rates a b) := (measurableSet_singleton 0).union measurableSet_Icc

theorem map_val (μ : Measure (rates a b)) [IsProbabilityMeasure μ] : IsMaterial a b (μ.map Subtype.val) := by
  refine ⟨isProbabilityMeasure_map measurable_subtype_coe.aemeasurable, ?_⟩
  refine (ae_map_iff (p := fun r : ℝ => r = 0 ∨ (a ≤ r ∧ r ≤ b)) measurable_subtype_coe.aemeasurable (rates_meas a b)).2 ?_
  exact Filter.Eventually.of_forall fun x => x.2

theorem exists_val {ν : Measure ℝ} (h : IsMaterial a b ν) : ∃ μ : Measure (rates a b), IsProbabilityMeasure μ ∧ μ.map Subtype.val = ν := by
  haveI := h.1
  have e : (ν.comap ((↑) : rates a b → ℝ)).map (↑) = ν := by
    rw [map_comap_subtype_coe (rates_meas a b)]
    exact Measure.restrict_eq_self_of_ae_mem h.2
  refine ⟨_, ⟨?_⟩, e⟩
  have := congrArg (fun μ => μ Set.univ) e
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ, measure_univ] at this
  exact this

theorem read_val (hw : 0 < w) (μ : Measure (rates a b)) {z : ℝ} (hz : 0 ≤ z) :
    storageModulus (μ.map Subtype.val) (w + z) = ∫ x, kg a b w false x 0 z ∂μ ∧
    lossModulus (μ.map Subtype.val) (w + z) = ∫ x, kg a b w true x 0 z ∂μ := by
  have p : 0 < w + z := by linarith
  have me := MeasurableEmbedding.subtype_coe (rates_meas a b)
  constructor
  · unfold storageModulus; rw [me.integral_map]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (kc_zero x p).1.symm)
  · unfold lossModulus; rw [me.integral_map]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (kc_zero x p).2.symm)

theorem permanent_val (μ : Measure (rates a b)) : permanent (μ.map Subtype.val) = ∫ x : rates a b, ind x ∂μ := by
  have hs : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have : permanent (μ.map Subtype.val) = ∫ r, Set.indicator {0} (fun _ : ℝ => (1:ℝ)) r ∂(μ.map Subtype.val) := by
    rw [integral_indicator hs, setIntegral_const]; simp [permanent]
  rw [this, (MeasurableEmbedding.subtype_coe (rates_meas a b)).integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases q : (x : ℝ) = 0 <;> simp [q, ind]

theorem ambiguity_eq (hw : 0 < w) {n : ℕ} {W : Fin n → ℝ} (hW : ∀ j, 0 ≤ W j) (ε : ℝ) :
    ambiguity (fun x : rates a b => ind x) (fun s x => kg a b w s x 0) W ε = Delta a b (Set.range fun j => w + W j) ε := by
  unfold ambiguity Delta
  rw [ambiguityOn_range]
  congr 1
  ext d; constructor
  · rintro ⟨μ, ν, pμ, pν, hr, rfl⟩
    refine ⟨μ.map Subtype.val, ν.map Subtype.val, map_val μ, map_val ν, fun j => ?_, by rw [permanent_val, permanent_val]⟩
    obtain ⟨u1, u2⟩ := read_val hw μ (hW j)
    obtain ⟨v1, v2⟩ := read_val hw ν (hW j)
    rw [u1, u2, v1, v2]; exact ⟨hr false j, hr true j⟩
  · rintro ⟨μ', ν', mμ, mν, hr, rfl⟩
    obtain ⟨μ, pμ, rfl⟩ := exists_val mμ
    obtain ⟨ν, pν, rfl⟩ := exists_val mν
    refine ⟨μ, ν, pμ, pν, fun s j => ?_, by rw [permanent_val, permanent_val]⟩
    obtain ⟨u1, u2⟩ := read_val hw μ (hW j)
    obtain ⟨v1, v2⟩ := read_val hw ν (hW j)
    have := hr j
    rw [u1, u2, v1, v2] at this
    cases s
    · exact this.1
    · exact this.2

theorem freq_concentrates (ha : 0 < a) (hab : a < b) (hw : 0 < w) (m : ℕ) (η : ℝ) :
    Concentrates η (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2)) (fun x : rates a b => ind x) (kg a b w) m := by
  intro ρ hρ
  have hl : h a b (w + ρ) < h a b w := h_strictAnti ha hab (Set.mem_Ioi.2 hw) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  have h0 := h_pos ha hab (show 0 < w + ρ by linarith)
  have h1 := h_pos ha hab hw
  have lt : Real.cosh (m * h a b w + h a b (w + ρ)) < Real.cosh ((m + 1 : ℕ) * h a b w) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]; push_cast; linarith
  have c0 := Real.cosh_pos (m * h a b w + h a b (w + ρ))
  refine ⟨1 / Real.cosh (m * h a b w + h a b (w + ρ)) ^ 2 - 1 / Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2, ?_, fun W hW ⟨i, hi⟩ => ?_⟩
  · exact sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ lt c0.le two_ne_zero))
  · rw [ambiguity_eq hw fun j => (hW j).1]
    refine le_trans (le_of_eq ?_) (Delta_away ha hab hw hρ (ω := fun j => w + W j) (fun j => le_add_of_nonneg_right (hW j).1) i (add_le_add_left hi w))
    have := Real.cosh_pos ((m + 1 : ℕ) * h a b w)
    field_simp; ring
end RheoOED
