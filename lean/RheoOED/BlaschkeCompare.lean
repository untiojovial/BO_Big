import Mathlib
/-!
# A quotient of polynomials and the Blaschke product of its zeros in the disc
-/
open Polynomial Finset
namespace RheoOED

theorem disc_max {O D : ℂ[X]} (hD : ∀ u : ℂ, ‖u‖ ≤ 1 → D.eval u ≠ 0) {M : ℝ}
    (h : ∀ u : ℂ, ‖u‖ = 1 → ‖O.eval u / D.eval u‖ ≤ M) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    ‖O.eval u / D.eval u‖ ≤ M := by
  have cl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun u => O.eval u / D.eval u)
    (U := Metric.ball 0 1) Metric.isBounded_ball ?_ (fun z hz => ?_) (by rw [cl]; simpa using hu)
  · refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [cl] at hz
    exact ((O.differentiable z).div (D.differentiable z)
      (hD z (by simpa using hz))).differentiableWithinAt
  · rw [frontier_ball _ one_ne_zero] at hz
    exact h z (by simpa using hz)

/-- Two-sided control of a quotient `P/D` whose polynomial `P` may have zeros in the disc. -/
theorem blaschke_compare {P D : ℂ[X]} (hP : P ≠ 0) (hD : ∀ u : ℂ, ‖u‖ ≤ 1 → D.eval u ≠ 0)
    {m M : ℝ} (hm : 0 < m) (hb : ∀ u : ℂ, ‖u‖ = 1 → m ≤ ‖P.eval u / D.eval u‖ ∧ ‖P.eval u / D.eval u‖ ≤ M) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      m * ‖((P.roots.filter fun r => ‖r‖ ≤ 1).map fun r => (u - r) / (1 - (starRingEnd ℂ) r * u)).prod‖ ≤
        ‖P.eval u / D.eval u‖ ∧
      ‖P.eval u / D.eval u‖ ≤
        M * ‖((P.roots.filter fun r => ‖r‖ ≤ 1).map fun r => (u - r) / (1 - (starRingEnd ℂ) r * u)).prod‖ := by
  set In := P.roots.filter fun r => ‖r‖ ≤ 1
  set Out := P.roots.filter fun r => ¬ ‖r‖ ≤ 1
  have hIn : ∀ r ∈ In, ‖r‖ < 1 := fun r hr => by
    obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hr
    refine lt_of_le_of_ne h2 fun h => ?_
    have := (hb r h).1
    rw [show P.eval r = 0 from (mem_roots hP).1 h1] at this
    simp at this; linarith
  let I : ℂ[X] := (In.map fun r => X - C r).prod
  let O : ℂ[X] := C P.leadingCoeff * (Out.map fun r => X - C r).prod
  let T : ℂ[X] := (In.map fun r => 1 - C ((starRingEnd ℂ) r) * X).prod
  have PIO : P = I * O := by
    have h := (IsAlgClosed.splits P)
    have e := eq_prod_roots_of_splits_id h
    have : P.roots = In + Out := (Multiset.filter_add_not _ _).symm
    conv_lhs => rw [e, this, Multiset.map_add, Multiset.prod_add]
    simp only [I, O]; ring
  have evI : ∀ u, I.eval u = (In.map fun r => u - r).prod := fun u => by
    simp [I, eval_multiset_prod, Multiset.map_map]
  have evT : ∀ u, T.eval u = (In.map fun r => 1 - (starRingEnd ℂ) r * u).prod := fun u => by
    simp [T, eval_multiset_prod, Multiset.map_map]
  have evO : ∀ u, O.eval u = P.leadingCoeff * (Out.map fun r => u - r).prod := fun u => by
    simp [O, eval_multiset_prod, Multiset.map_map]
  have O0 : ∀ u : ℂ, ‖u‖ ≤ 1 → O.eval u ≠ 0 := fun u hu => by
    rw [evO]
    refine mul_ne_zero (leadingCoeff_ne_zero.2 hP) (Multiset.prod_ne_zero fun h => ?_)
    obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 h
    have := (Multiset.mem_filter.1 hr).2
    rw [sub_eq_zero.1 e] at hu; exact this hu
  have T0 : ∀ u : ℂ, ‖u‖ ≤ 1 → T.eval u ≠ 0 := fun u hu => by
    rw [evT]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 h
    have := congrArg norm (sub_eq_zero.1 e)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [hIn r hr, norm_nonneg r, norm_nonneg u]
  have prod : ∀ u, (In.map fun r => (u - r) / (1 - (starRingEnd ℂ) r * u)).prod = I.eval u / T.eval u :=
    fun u => by rw [Multiset.prod_map_div, evI, evT]
  have unit : ∀ u : ℂ, ‖u‖ = 1 → ‖I.eval u‖ = ‖T.eval u‖ := fun u hu => by
    have h : ∀ r : ℂ, ‖u - r‖ = ‖1 - (starRingEnd ℂ) r * u‖ := fun r => by
      have e : 1 - (starRingEnd ℂ) r * u = u * (starRingEnd ℂ) (u - r) := by
        have := Complex.mul_conj u
        rw [Complex.normSq_eq_norm_sq, hu] at this
        rw [map_sub, mul_sub, this]; push_cast; ring
      rw [e, norm_mul, hu, one_mul, Complex.norm_conj]
    have n : ∀ (f : ℂ → ℂ) (s : Multiset ℂ), ‖(s.map f).prod‖ = (s.map fun r => ‖f r‖).prod := by
      intro f s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [evI, evT, n, n]; simp only [h]
  have fac : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖P.eval u / D.eval u‖ =
      ‖(O * T).eval u / D.eval u‖ * ‖I.eval u / T.eval u‖ := fun u hu => by
    have h1 := T0 u hu; have h2 := hD u hu
    rw [← norm_mul]; congr 1
    conv_lhs => rw [PIO]
    rw [show eval u (I * O) = eval u I * eval u O from eval_mul,
      show eval u (O * T) = eval u O * eval u T from eval_mul]
    generalize eval u I = i at *; generalize eval u O = o at *
    generalize eval u T = t at *; generalize eval u D = d at *
    field_simp; ring
  have on : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u / D.eval u‖ = ‖(O * T).eval u / D.eval u‖ := fun u hu => by
    rw [fac u hu.le, norm_div (I.eval u), unit u hu, div_self (norm_ne_zero_iff.2 (T0 u hu.le)), mul_one]
  intro u hu
  rw [prod, fac u hu]
  have U := disc_max hD (O := O * T) (M := M) (fun z hz => by rw [← on z hz]; exact (hb z hz).2) u hu
  have OT0 : ∀ u : ℂ, ‖u‖ ≤ 1 → (O * T).eval u ≠ 0 := fun u hu => by
    rw [eval_mul]; exact mul_ne_zero (O0 u hu) (T0 u hu)
  have L := disc_max OT0 (O := D) (M := m⁻¹) (fun z hz => by
    rw [← inv_div, norm_inv, ← on z hz]
    exact inv_anti₀ hm (hb z hz).1) u hu
  rw [← inv_div, norm_inv] at L
  have p : 0 < ‖(O * T).eval u / D.eval u‖ := norm_pos_iff.2 (div_ne_zero (OT0 u hu) (hD u hu))
  have L' := (inv_le_inv₀ p hm).1 L
  exact ⟨mul_le_mul_of_nonneg_right L' (norm_nonneg _), mul_le_mul_of_nonneg_right U (norm_nonneg _)⟩

end RheoOED
