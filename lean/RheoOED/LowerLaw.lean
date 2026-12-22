import RheoOED.Confluent

/-!
# Lower bound of the universal law

Every design whose settings lie near the end point costs at least `(1-θ)(A Σ w_j + B ε Σ_j Π_l |w_j-w_l|⁻¹)`
above the limit value `2E`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory
namespace RheoOED

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

theorem exists_sign (x : ℝ) : ∃ s : ℝ, |s| ≤ 1 ∧ s * x = |x| := by
  rcases le_total 0 x with hx | hx
  · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg hx]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos hx]; ring⟩

theorem noiseB_pos (hA : 0 < slopeA k c r σ) : 0 < noiseB c := by
  unfold noiseB
  have : 0 ≤ ∑ a, |c a (Fin.last m)| := sum_nonneg fun a _ => abs_nonneg _
  rcases this.eq_or_lt with z | z
  · have z' := (sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg _).mp z.symm
    have : slopeA k c r σ = 0 := by
      unfold slopeA
      rw [neg_eq_zero]
      exact sum_eq_zero fun a ha => by rw [abs_eq_zero.mp (z' a ha), zero_mul]
    linarith
  · linarith

/-- The target of the dual weights is the corresponding coefficient of the limit rule. -/
theorem dual_target (h : Nondegenerate η E f k c₀ c r σ) {T : P → ℝ} {b : ι × Fin (m + 1)} (T0 : ∑ i, T i = 0)
    (T1 : ∑ i, sg σ i * T i = 0)
    (T2 : ∀ a, ∀ l ≤ m, ∑ i, T i * k a (r i) l 0 = if b.1 = a ∧ b.2.val = l then (l.factorial : ℝ) else 0) :
    ∑ i, T i * f (r i) = c b.1 b.2 := by
  have e : ∀ i, T i * f (r i) = T i * limitRule c₀ c k (r i) + E * (sg σ i * T i) := fun i => by
    have := h.err_at i
    rw [show f (r i) = limitRule c₀ c k (r i) + sg σ i * E by linarith]; ring
  simp only [e, sum_add_distrib, ← mul_sum]
  rw [rule_pair, T0, T1, mul_zero, mul_zero, zero_add, add_zero, sum_eq_single b.1, sum_eq_single b.2]
  · rw [T2 _ _ (by omega : b.2.val ≤ m), if_pos ⟨rfl, rfl⟩, div_self (by positivity), mul_one]
  · intro l _ hl
    rw [T2 _ _ (by omega : l.val ≤ m), if_neg fun z => hl (Fin.ext z.2.symm)]; simp
  · simp
  · intro a _ ha
    exact sum_eq_zero fun l _ => by rw [T2 _ _ (by omega : l.val ≤ m), if_neg fun z => ha z.1.symm]; simp
  · simp

/-- Two materials, given by signed weights `ω`, that the readings at `W` hardly separate. The differences of the
readings are `2 t_j u_a z_j` with `|z_j| ≤ 1`: the direction `u` and the levels `t` can be chosen. -/
theorem tilted_pair (h : Nondegenerate η E f k c₀ c r σ) (hA : 0 < slopeA k c r σ) {u : ι → ℝ} (hu : ∀ a, |u a| ≤ 1)
    {B : ℝ} (hBB : 2 * ∑ a, u a * c a (Fin.last m) = B) (hB : 0 < B) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ₁ > 0, ρ₁ ≤ η ∧ ∀ W : Fin (m + 1) → ℝ, StrictMono W → (∀ i, W i ∈ Set.Icc 0 ρ₁) → ∀ (T : ℝ) (t : Fin (m + 1) → ℝ),
      (∀ j, |t j| ≤ T) → 2 * T * ∑ i, nodeWeight W i ≤ ρ₁ →
      ∃ ω : P → ℝ, ∑ i, ω i = 0 ∧ ∑ i, |ω i| = 2 ∧
        (∃ z : Fin (m + 1) → ℝ, (∀ j, |z j| ≤ 1) ∧ ∀ a j, ∑ i, ω i * k a (r i) 0 (W j) = 2 * t j * (u a * z j)) ∧
        2 * E + (slopeA k c r σ * ∑ i, W i + B * ∑ j, t j * nodeWeight W j) -
          θ * (slopeA k c r σ * ∑ i, W i + B * (T * ∑ i, nodeWeight W i)) ≤ ∑ i, ω i * f (r i) := by
  obtain ⟨S, S0, S1, S2⟩ := h.dual
  obtain ⟨K, hK⟩ := curves h S2
  -- how small the coefficients must be
  have cP : 0 < Fintype.card P := by rw [h.card]; omega
  haveI : Nonempty P := Fintype.card_pos_iff.mp cP
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => |σ i|) univ_nonempty
  have mn := abs_pos.mpr (h.nz i₀)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ i, ∑ b, |S b i| := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := hZ ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, ∑ l, |c a l| := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := hQ ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  generalize hAA : slopeA k c r σ = A at *
  obtain ⟨τ, τ0, t1, t2, t3⟩ : ∃ τ > 0, τ * Z < |σ i₀| ∧ Q * τ ≤ θ * A ∧ Q * τ * 2 ≤ θ * B := by
    refine ⟨min (|σ i₀| / (Z + 1)) (min (θ * A / (Q + 1)) (θ * B / (2 * (Q + 1)))), by
      simp only [gt_iff_lt, lt_min_iff]; exact ⟨by positivity, by positivity, by positivity⟩, ?_, ?_, ?_⟩
    · have : min (|σ i₀| / (Z + 1)) (min (θ * A / (Q + 1)) (θ * B / (2 * (Q + 1)))) * Z ≤ |σ i₀| / (Z + 1) * Z :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) Z0
      refine this.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    · have : Q * min (|σ i₀| / (Z + 1)) (min (θ * A / (Q + 1)) (θ * B / (2 * (Q + 1)))) ≤ Q * (θ * A / (Q + 1)) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) Q0
      refine this.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : 0 < θ * A := by positivity
      nlinarith
    · have : Q * min (|σ i₀| / (Z + 1)) (min (θ * A / (Q + 1)) (θ * B / (2 * (Q + 1)))) ≤ Q * (θ * B / (2 * (Q + 1))) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) Q0
      refine (mul_le_mul_of_nonneg_right this zero_le_two).trans ?_
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 < θ * B := by positivity
      nlinarith
  obtain ⟨ρ₁, ρ₁0, ex⟩ := pert_expand hK h.η0 τ0
  refine ⟨min ρ₁ η, lt_min ρ₁0 h.η0, min_le_right _ _, fun W hW hW1 T t ht hT => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = min ρ₁ η := ⟨_, rfl⟩
  rw [← hR] at hW1 hT
  have R0 : 0 < R := hR ▸ lt_min ρ₁0 h.η0
  have R1 : R ≤ ρ₁ := hR ▸ min_le_left _ _
  have D0 : 0 < ∑ i, nodeWeight W i := sum_pos (fun i _ => nodeWeight_pos hW i) univ_nonempty
  have T0 : 0 ≤ T := (abs_nonneg _).trans (ht 0)
  choose z hz1 hz2 using fun i => exists_sign (∏ l ∈ univ.erase i, (W i - W l)⁻¹)
  obtain ⟨q, q1, q2, q3, q4⟩ := ex W hW (W (Fin.last m)) (fun i => ⟨(hW1 i).1, hW.monotone (Fin.le_last i)⟩)
    ((hW1 _).2.trans R1) (2 * T) (fun a i => 2 * t i * (u a * z i)) (fun a i => by
      rw [abs_mul, abs_mul, abs_two, abs_mul]
      refine (mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_mul_of_nonneg_left (ht i) zero_le_two)
      exact mul_le_one₀ (hu a) (abs_nonneg _) (hz1 i)) (hT.trans R1)
  set ω : P → ℝ := fun i => σ i + ∑ b, q b * S b i with hω
  -- signs are preserved
  have sgn : ∀ i, |ω i| = sg σ i * ω i := by
    intro i
    have b1 : |∑ b, q b * S b i| < |σ i| := by
      have : |∑ b, q b * S b i| ≤ τ * Z := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∑ b, |S b i| ≤ Z :=
          hZ ▸ single_le_sum (f := fun i => ∑ b, |S b i|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left this τ0.le)
        rw [mul_sum]
        exact sum_le_sum fun b _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (q2 b) (abs_nonneg _)
      exact this.trans_lt (t1.trans_le (hi₀ i (mem_univ i)))
    have p : 0 ≤ sg σ i * ω i := by
      rw [hω]; simp only; rw [mul_add, h.sg_mul]
      have : |sg σ i * ∑ b, q b * S b i| < |σ i| := by rw [abs_mul, h.sg_abs, one_mul]; exact b1
      linarith [(abs_lt.mp this).1]
    rw [← abs_of_nonneg p, abs_mul, h.sg_abs, one_mul]
  have e1 : ∀ (u : P → ℝ), ∑ i, ω i * u i = ∑ i, σ i * u i + ∑ b, q b * ∑ i, S b i * u i := by
    intro u
    simp only [hω, add_mul, sum_add_distrib, sum_mul, mul_sum]
    congr 1; rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  have m0 : ∑ i, ω i = 0 := by
    have := e1 fun _ => 1
    simp only [mul_one, h.mass, S0, mul_zero, sum_const_zero, add_zero] at this; exact this
  have m2 : ∑ i, |ω i| = 2 := by
    rw [sum_congr rfl fun i _ => (sgn i).trans (mul_comm _ _), e1, ← h.tv]
    have a1 : ∑ i, σ i * sg σ i = ∑ i, |σ i| := sum_congr rfl fun i _ => by rw [mul_comm, h.sg_mul]
    have a2 : ∀ b, ∑ i, S b i * sg σ i = 0 := fun b => by
      rw [← S1 b]; exact sum_congr rfl fun i _ => mul_comm _ _
    rw [a1]; simp only [a2, mul_zero, sum_const_zero, add_zero]
  refine ⟨ω, m0, m2, ⟨z, hz1, fun a j => by rw [← q1 a j, e1]; simp only [pert, curve, one_mul]⟩, ?_⟩
  rw [e1, h.val]
  have tg : ∀ b, ∑ i, S b i * f (r i) = c b.1 b.2 := fun b => dual_target h (S0 b) (S1 b) (S2 b)
  simp only [tg]
  -- the main terms
  have ddv : ∀ a, dd (fun i => 2 * t i * (u a * z i)) W = 2 * u a * ∑ i, t i * nodeWeight W i := by
    intro a
    unfold dd; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← nodeWeight_abs, ← hz2 i]; ring
  have mom : ∀ a, curve k r σ a (m + 1) 0 / (m + 1).factorial = moment k r σ m a := fun a => rfl
  simp only [ddv, mom] at q3
  set D := ∑ i, nodeWeight W i with hD
  set v : ι × Fin (m + 1) → ℝ := fun b => if b.2 = Fin.last m then
    2 * u b.1 * (∑ i, t i * nodeWeight W i) - moment k r σ m b.1 * ∑ i, W i else 0 with hv
  have dv : ∀ b, |q b - v b| ≤ τ * (W (Fin.last m) + 2 * T * D) := by
    rintro ⟨a, l⟩
    by_cases hl : l = Fin.last m
    · subst hl; simp only [hv, if_true]; exact q3 a
    · simp only [hv, if_neg hl, sub_zero]; exact q4 a l hl
  have main : ∑ b, v b * c b.1 b.2 = A * ∑ i, W i + B * ∑ i, t i * nodeWeight W i := by
    rw [Fintype.sum_prod_type]
    simp only [hv, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [← hAA, ← hBB]; unfold slopeA
    rw [neg_mul, sum_mul, mul_assoc 2, sum_mul, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  have rest : |∑ b, (q b - v b) * c b.1 b.2| ≤ τ * (W (Fin.last m) + 2 * T * D) * Q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hQ, ← Fintype.sum_prod_type (f := fun b : ι × Fin (m + 1) => |c b.1 b.2|), mul_sum]
    exact sum_le_sum fun b _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (dv b) (abs_nonneg _)
  have split : ∑ b, q b * c b.1 b.2 = ∑ b, v b * c b.1 b.2 + ∑ b, (q b - v b) * c b.1 b.2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
  have lastle : W (Fin.last m) ≤ ∑ i, W i := single_le_sum (fun i _ => (hW1 i).1) (mem_univ _)
  have l0 : 0 ≤ W (Fin.last m) := (hW1 _).1
  have r1 := (abs_le.mp rest).1
  rw [split, main]
  have r2 : τ * (W (Fin.last m) + 2 * T * D) * Q ≤ θ * (A * ∑ i, W i + B * (T * D)) := by
    have a1 : Q * τ * W (Fin.last m) ≤ θ * A * ∑ i, W i := mul_le_mul t2 lastle l0 (by positivity)
    have a2 : Q * τ * 2 * (T * D) ≤ θ * B * (T * D) := mul_le_mul_of_nonneg_right t3 (by positivity)
    calc _ = Q * τ * W (Fin.last m) + Q * τ * 2 * (T * D) := by ring
      _ ≤ θ * A * ∑ i, W i + θ * B * (T * D) := add_le_add a1 a2
      _ = _ := by ring
  linarith

theorem lower_law (h : Nondegenerate η E f k c₀ c r σ) (hA : 0 < slopeA k c r σ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ₁ > 0, ρ₁ ≤ η ∧ ∀ W : Fin (m + 1) → ℝ, StrictMono W → (∀ i, W i ∈ Set.Icc 0 ρ₁) → ∀ ε, 0 ≤ ε →
      2 * E + (1 - θ) * (slopeA k c r σ * ∑ i, W i + noiseB c * min (ε * ∑ i, nodeWeight W i) (ρ₁ / 2)) ≤
        ambiguity f (fun a x => k a x 0) W ε := by
  choose s hs1 hs2 using fun a => exists_sign (c a (Fin.last m))
  obtain ⟨R, R0, R2, H⟩ := tilted_pair h hA hs1 (B := noiseB c) (by simp only [hs2]; rfl) (noiseB_pos hA) hθ
  refine ⟨R, R0, R2, fun W hW hW1 ε hε => ?_⟩
  have D0 : 0 < ∑ i, nodeWeight W i := sum_pos (fun i _ => nodeWeight_pos hW i) univ_nonempty
  -- reduced noise
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (R / 2 / ∑ i, nodeWeight W i) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε' := hε' ▸ le_min hε (by positivity)
  have εD : ε' * ∑ i, nodeWeight W i = min (ε * ∑ i, nodeWeight W i) (R / 2) := by
    rw [hε', min_mul_of_nonneg _ _ D0.le, div_mul_cancel₀ _ D0.ne']
  obtain ⟨ω, m0, m2, ⟨z, hz1, rd⟩, lb⟩ := H W hW hW1 ε' (fun _ => ε') (fun _ => (abs_of_nonneg ε0).le) (by
    rw [mul_assoc, εD]; linarith [min_le_right (ε * ∑ i, nodeWeight W i) (R / 2)])
  have cP : 0 < Fintype.card P := by rw [h.card]; omega
  haveI : Nonempty P := Fintype.card_pos_iff.mp cP
  haveI : Nonempty X := ⟨r (Classical.arbitrary P)⟩
  refine le_trans ?_ (ambiguity_mono h.hf _ W ε0 (hε' ▸ min_le_left _ _))
  refine le_trans ?_ (le_ambiguity h.hf (k := fun a x => k a x 0)
    (fun a j => h.cont_x a (Nat.zero_le _) ⟨(hW1 j).1, (hW1 j).2.trans R2⟩) r ω m0 m2 fun a j => ?_)
  · rw [← εD]; rw [← mul_sum] at lb; linarith
  · rw [rd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ε'), abs_mul]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (hs1 a) (abs_nonneg _) (hz1 j))

end RheoOED
