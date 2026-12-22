import RheoOED.Divided

/-!
# Two tools for the upper bound: perturbing a best approximation, and Taylor with uniform remainder
-/

open Finset Polynomial
namespace RheoOED

/-- If the error `e` is at most `E`, and `v` has the right size where `|e| = E`, then `e - s v` is at
most `E + s(U+τ)` for small `s`. -/
theorem perturb_max {X : Type*} [TopologicalSpace X] [CompactSpace X] {e v : X → ℝ} (he : Continuous e)
    (hv : Continuous v) {E U : ℝ} (hE : 0 < E) (h1 : ∀ x, |e x| ≤ E)
    (h2 : ∀ x, |e x| = E → -(e x * v x) ≤ E * U) {τ : ℝ} (hτ : 0 < τ) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ x, |e x - s * v x| ≤ E + s * (U + τ) := by
  obtain ⟨V, hV⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  replace hV : ∀ x, |v x| ≤ |V| + 1 := fun x => ((hV x trivial).trans (le_abs_self V)).trans (by linarith)
  obtain ⟨V', hV'⟩ : ∃ V', V' = |V| + 1 := ⟨_, rfl⟩
  rw [← hV'] at hV
  have V0 : 0 < V' := by rw [hV']; positivity
  set K : Set X := {x | E * (U + τ / 2) ≤ -(e x * v x)}
  have Kc : IsCompact K := (isClosed_le continuous_const (he.mul hv).neg).isCompact
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ > 0, ∀ x ∈ K, |e x| ≤ E - γ := by
    rcases K.eq_empty_or_nonempty with em | ne
    · exact ⟨1, one_pos, fun x hx => by rw [em] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, mx⟩ := Kc.exists_isMaxOn ne he.abs.continuousOn
      refine ⟨E - |e x|, ?_, fun y hy => by have := mx hy; simp only [Set.mem_setOf_eq] at this; linarith⟩
      rcases (h1 x).lt_or_eq with l | l
      · linarith
      · have a := h2 x l
        have b : E * (U + τ / 2) ≤ -(e x * v x) := hx
        nlinarith
  refine ⟨min (γ / (V' + |U|)) (min (E * τ / V' ^ 2) (E / (|U| + 1))), by positivity, fun s s0 hs x => ?_⟩
  have s1 : s * (V' + |U|) ≤ γ := by have := hs.trans (min_le_left _ _); rwa [le_div_iff₀ (by positivity)] at this
  have s2 : s * V' ^ 2 ≤ E * τ := by
    have := hs.trans ((min_le_right _ _).trans (min_le_left _ _)); rwa [le_div_iff₀ (by positivity)] at this
  have s3 : s * (|U| + 1) ≤ E := by
    have := hs.trans ((min_le_right _ _).trans (min_le_right _ _)); rwa [le_div_iff₀ (by positivity)] at this
  have s4 : -(s * |U|) ≤ s * U := by have := mul_le_mul_of_nonneg_left (neg_abs_le U) s0.le; linarith
  have s5 : 0 ≤ s * τ := by positivity
  have pos : 0 ≤ E + s * (U + τ) := by linarith
  by_cases hx : x ∈ K
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos s0]
    have := mul_le_mul_of_nonneg_left (hV x) s0.le
    linarith [hγ x hx]
  · have hx' : -(e x * v x) < E * (U + τ / 2) := not_le.mp hx
    refine abs_le_of_sq_le_sq ?_ pos |> fun z => z
    have a1 : e x ^ 2 ≤ E ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 x) 2
    have a2 : v x ^ 2 ≤ V' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV x) 2
    have a3 : s * -(e x * v x) ≤ s * (E * (U + τ / 2)) := mul_le_mul_of_nonneg_left hx'.le s0.le
    have a4 : s * (s * v x ^ 2) ≤ s * (E * τ) := by
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a2 s0.le).trans s2) s0.le
    have a5 : 0 ≤ (s * (U + τ)) ^ 2 := sq_nonneg _
    nlinarith

/-- Taylor's formula for a jet, with the remainder controlled by the oscillation of the last derivative. -/
theorem jet_taylor {n : ℕ} {η : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsJet n η g) {w τ : ℝ} (hw : w ∈ Set.Icc 0 η)
    (hB : ∀ y ∈ Set.Icc 0 w, |g n y - g n 0| ≤ τ) :
    |g 0 w - ∑ l ∈ range (n + 1), g l 0 / l.factorial * w ^ l| ≤ τ * w ^ n := by
  set T : ℝ[X] := ∑ l ∈ range (n + 1), C (g l 0 / l.factorial) * X ^ l with hT
  have co : ∀ j ≤ n, T.coeff j = g j 0 / j.factorial := by
    intro j hj
    rw [hT, finset_sum_coeff, sum_eq_single j]
    · simp
    · intro l _ hl; rw [coeff_C_mul, coeff_X_pow, if_neg hl.symm, mul_zero]
    · intro hj'; exact absurd (mem_range.mpr (by omega)) hj'
  have deg : ∀ j, n < j → T.coeff j = 0 := by
    intro j hj
    rw [hT, finset_sum_coeff]
    refine sum_eq_zero fun l hl => ?_
    rw [coeff_C_mul, coeff_X_pow, if_neg (by have := mem_range.mp hl; omega), mul_zero]
  set d : ℕ → ℝ → ℝ := fun l x => g l x - (derivative^[l] T).eval x with hd
  have jd : IsJet n η d := ⟨fun l hl => (hg.1 l hl).sub (Polynomial.continuous _).continuousOn, fun l hl x hx => by
    have := (hg.2 l hl x hx).sub ((derivative^[l] T).hasDerivAt x)
    rwa [← Function.iterate_succ_apply' derivative] at this⟩
  have d0 : ∀ l ≤ n, d l 0 = 0 := by
    intro l hl
    simp only [hd]
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, co l hl, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity), sub_self]
  have dn : ∀ x, d n x = g n x - g n 0 := by
    intro x
    have : derivative^[n] T = C (g n 0) := by
      ext j
      rw [coeff_iterate_derivative, coeff_C]
      split_ifs with hj
      · subst hj; rw [zero_add, Nat.descFactorial_self, co n le_rfl, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      · rw [deg _ (by omega)]; simp
    simp only [hd, this, eval_C]
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hw.1⟩)
  -- downward induction
  have key : ∀ j ≤ n, ∀ y ∈ Set.Icc 0 w, |d (n - j) y| ≤ τ * y ^ j := by
    intro j
    induction j with
    | zero => intro _ y hy; rw [Nat.sub_zero, dn, pow_zero, mul_one]; exact hB y hy
    | succ j ih =>
      intro hj y hy
      rcases hy.1.eq_or_lt with e | e
      · subst e; rw [d0 _ (by omega), abs_zero]; positivity
      · obtain ⟨z, hz, e2⟩ := exists_hasDerivAt_eq_slope (d (n - (j + 1))) (d (n - (j + 1) + 1)) e
          ((jd.1 _ (by omega)).mono fun x hx => ⟨hx.1, hx.2.trans (hy.2.trans hw.2)⟩)
          fun x hx => jd.2 _ (by omega) x ⟨hx.1, hx.2.trans_le (hy.2.trans hw.2)⟩
        rw [d0 _ (by omega), sub_zero, sub_zero, eq_div_iff e.ne', show n - (j + 1) + 1 = n - j by omega] at e2
        rw [← e2, abs_mul, abs_of_pos e, pow_succ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ e.le
        refine (ih (by omega) z ⟨hz.1.le, hz.2.le.trans hy.2⟩).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le j) τ0
  have := key n le_rfl w ⟨hw.1, le_rfl⟩
  rw [Nat.sub_self] at this
  convert this using 2
  simp only [hd, Function.iterate_zero, id, hT, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]

end RheoOED
