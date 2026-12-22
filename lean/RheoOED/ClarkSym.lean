import RheoOED.ClarkPoly
/-!
# Symmetry of the nodes: four nodes for each frequency
-/
open Polynomial Finset Complex ComplexConjugate
namespace RheoOED

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- The Blaschke product with zeros `p i`. -/
noncomputable def bl (p : ι → ℝ) (z : ℂ) : ℂ := ∏ i, ((p i : ℂ) - z) / (1 - p i * z)

noncomputable def cG (p : ι → ℝ) : ℂ[X] := ∏ i, ((C (p i : ℂ) - X) * (1 + C (p i : ℂ) * X))

theorem cG_deg : (cG p).natDegree ≤ 2 * Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _i : ι, 2 := sum_le_sum fun i _ => by compute_degree
    _ = _ := by simp; ring

theorem lin_ne {t : ℝ} (ht : 0 < t ∧ t < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (t : ℂ) * z ≠ 0 ∧ 1 + (t : ℂ) * z ≠ 0 := by
  have key : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    nlinarith [norm_nonneg z, ht.1, ht.2]
  constructor <;> intro h
  · have := congrArg norm (sub_eq_zero.1 h); rw [norm_one] at this; linarith
  · have : (t : ℂ) * z = -1 := by linear_combination h
    rw [this] at key; simp at key

variable (hp : ∀ i, 0 < p i ∧ p i < 1)
include hp

theorem cG_eval {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (cG p).eval z = bl p z * (cW fun i => p i ^ 2).eval z := by
  rw [cG, bl, cW, eval_prod, eval_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h := (lin_ne (hp i) hz).1
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_add, eval_one, eval_pow]
  push_cast; field_simp; ring

theorem bl_mul_neg (he : Even (Fintype.card ι)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (cP fun i => p i ^ 2).eval z =
      (cW fun i => p i ^ 2).eval z * (z ^ 2 * (bl p z * bl p (-z)) - 1) := by
  have e : ∏ i, (z ^ 2 - ((p i ^ 2 : ℝ) : ℂ)) =
      (∏ i, (1 - ((p i ^ 2 : ℝ) : ℂ) * z ^ 2)) * (bl p z * bl p (-z)) := by
    have : ∏ i, (z ^ 2 - ((p i ^ 2 : ℝ) : ℂ)) = ∏ i, (((p i ^ 2 : ℝ) : ℂ) - z ^ 2) := by
      calc _ = ∏ i : ι, (-1) * (((p i ^ 2 : ℝ) : ℂ) - z ^ 2) := prod_congr rfl fun i _ => by ring
        _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, he.neg_one_pow, one_mul]
    rw [this, bl, bl, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨h1, h2⟩ := lin_ne (hp i) hz
    have h3 : 1 - (p i : ℂ) * -z ≠ 0 := by rwa [mul_neg, sub_neg_eq_add]
    push_cast; field_simp; ring
  rw [cP_eval, e]
  have : (cW fun i => p i ^ 2).eval z = ∏ i, (1 - ((p i ^ 2 : ℝ) : ℂ) * z ^ 2) := by
    simp [cW, eval_prod]
  rw [this]; ring

theorem sq_mem (i : ι) : 0 < p i ^ 2 ∧ p i ^ 2 < 1 :=
  ⟨pow_pos (hp i).1 2, pow_lt_one₀ (hp i).1.le (hp i).2 two_ne_zero⟩

omit hp in
theorem cN_neg {s : ι → ℝ} {σ : ℂ} (h : σ ∈ cN s) : -σ ∈ cN s := by
  rw [mem_cN, cP_eval] at *; simpa using h

omit hp in
theorem cN_conj {s : ι → ℝ} {σ : ℂ} (h : σ ∈ cN s) : conj σ ∈ cN s := by
  rw [mem_cN, cP_eval] at *
  have := congrArg conj h
  simpa using this

omit hp in
theorem cN_one (s : ι → ℝ) : (1 : ℂ) ∈ cN s := by
  rw [mem_cN, cP_eval]; simp

omit hp in
theorem cL_neg (s : ι → ℝ) (σ : ℂ) : cL s (-σ) = cL s σ := by simp [cL]

omit hp in
theorem cL_conj (s : ι → ℝ) (σ : ℂ) : cL s (conj σ) = cL s σ := by
  unfold cL
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have : 1 - (s i : ℂ) * (conj σ) ^ 2 = conj (1 - (s i : ℂ) * σ ^ 2) := by simp
  rw [this, Complex.norm_conj]

/-- The product at a node and at its opposite. -/
theorem bl_node (he : Even (Fintype.card ι)) {σ : ℂ} (h : σ ∈ cN fun i => p i ^ 2) :
    ‖σ‖ = 1 ∧ σ ^ 2 * (bl p σ * bl p (-σ)) = 1 := by
  have r := mem_cN.1 h
  have n := cP_root_norm (sq_mem hp) r
  refine ⟨n, ?_⟩
  rw [bl_mul_neg hp he n.le] at r
  have := (mul_eq_zero.1 r).resolve_left (cW_ne (sq_mem hp) n)
  linear_combination this

omit hp in
theorem bl_conj (z : ℂ) : bl p (conj z) = conj (bl p z) := by
  simp [bl, map_prod]

theorem bl_norm {z : ℂ} (hz : ‖z‖ = 1) : ‖bl p z‖ = 1 := by
  rw [bl, norm_prod]
  refine prod_eq_one fun i _ => ?_
  have h := (lin_ne (hp i) hz.le).1
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h)]
  have := norm_factor z (p i)
  rw [hz] at this
  have e : ‖1 - (p i : ℂ) * z‖ ^ 2 = ‖(p i : ℂ) - z‖ ^ 2 := by rw [norm_sub_rev (p i : ℂ) z]; linarith
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e).symm

theorem node_re (he : Even (Fintype.card ι)) {σ : ℂ} (h : σ ∈ cN fun i => p i ^ 2) : σ.re ≠ 0 := by
  intro h0
  obtain ⟨n, e⟩ := bl_node hp he h
  have c1 : conj σ = -σ := by
    apply Complex.ext <;> simp [h0]
  have s2 : σ ^ 2 = -1 := by
    have := Complex.mul_conj σ
    rw [Complex.normSq_eq_norm_sq, n, c1] at this
    push_cast at this; linear_combination -this
  rw [← c1, bl_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, bl_norm hp n, s2] at e
  norm_num at e

omit hp in
theorem node_real {σ : ℂ} (n : ‖σ‖ = 1) (h1 : σ.im = 0) (h2 : 0 < σ.re) : σ = 1 := by
  have : σ = (σ.re : ℂ) := Complex.ext rfl (by simp [h1])
  rw [this, Complex.norm_real, Real.norm_of_nonneg h2.le] at n
  rw [this, n]; rfl

/-- One node per frequency: the first quadrant. -/
noncomputable def cQ (s : ι → ℝ) : Finset ℂ := (cN s).filter fun σ => 0 < σ.re ∧ 0 < σ.im

theorem node_sum {A : Type*} [AddCommMonoid A] (he : Even (Fintype.card ι)) (F : ℂ → A) :
    ∑ σ ∈ cN (fun i => p i ^ 2), F σ = (F 1 + F (-1)) +
      ∑ σ ∈ cQ (fun i => p i ^ 2), ((F σ + F (-σ)) + (F (conj σ) + F (-conj σ))) := by
  set N := cN fun i => p i ^ 2
  have step1 : ∑ σ ∈ N, F σ = ∑ σ ∈ N.filter (fun σ => 0 < σ.re), (F σ + F (-σ)) := by
    rw [← sum_filter_add_sum_filter_not N (fun σ => 0 < σ.re), sum_add_distrib]
    congr 1
    refine sum_nbij' (fun σ => -σ) (fun σ => -σ) ?_ ?_ (by simp) (by simp) (by simp)
    · intro σ h
      rw [mem_filter] at h ⊢
      have := node_re hp he h.1
      exact ⟨cN_neg h.1, by simpa using lt_of_le_of_ne (not_lt.1 h.2) this⟩
    · intro σ h
      rw [mem_filter] at h ⊢
      exact ⟨cN_neg h.1, by simpa using h.2.le⟩
  have step2 : ∀ H : ℂ → A, ∑ σ ∈ N.filter (fun σ => 0 < σ.re), H σ =
      H 1 + ∑ σ ∈ cQ (fun i => p i ^ 2), (H σ + H (conj σ)) := by
    intro H
    rw [← sum_filter_add_sum_filter_not (N.filter fun σ => 0 < σ.re) (fun σ => 0 < σ.im),
      sum_add_distrib, filter_filter]
    have e : (N.filter fun σ => 0 < σ.re).filter (fun σ => ¬ 0 < σ.im) =
        insert 1 ((cQ fun i => p i ^ 2).image conj) := by
      ext σ
      simp only [mem_filter, mem_insert, mem_image, cQ]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases eq_or_lt_of_le (not_lt.1 h3) with h | h
        · exact Or.inl (node_real (bl_node hp he h1).1 h h2)
        · exact Or.inr ⟨conj σ, ⟨cN_conj h1, by simpa using h2, by simpa using h⟩, by simp⟩
      · rintro (rfl | ⟨τ, ⟨h1, h2, h3⟩, rfl⟩)
        · exact ⟨⟨cN_one _, by simp⟩, by simp⟩
        · exact ⟨⟨cN_conj h1, by simpa using h2⟩, by simpa using h3.le⟩
    rw [e, sum_insert, sum_image]
    · rw [cQ]; abel
    · intro x _ y _ h; exact (starRingEnd ℂ).injective h
    · simp only [mem_image, cQ, mem_filter, not_exists, not_and]
      rintro τ ⟨-, -, h3⟩ h
      have := congrArg Complex.im h
      simp at this; linarith
  rw [step1, step2]

theorem cQ_card (he : Even (Fintype.card ι)) :
    2 * (cQ fun i => p i ^ 2).card = Fintype.card ι := by
  have := node_sum hp he (fun _ => 1)
  rw [← card_eq_sum_ones, cN_card (sq_mem hp)] at this
  simp at this; omega

theorem cQ_weight (he : Even (Fintype.card ι)) :
    ∑ σ ∈ cQ (fun i => p i ^ 2), 4 / cL (fun i => p i ^ 2) σ ≤ 1 := by
  have := node_sum hp he (fun σ => 1 / cL (fun i => p i ^ 2) σ)
  rw [cL_sum (sq_mem hp)] at this
  simp only [cL_neg, cL_conj] at this
  have l := cL_ge (sq_mem hp) 1
  have l' : 0 < 1 / cL (fun i => p i ^ 2) 1 := by positivity
  have e : ∀ σ ∈ cQ (fun i => p i ^ 2), 4 / cL (fun i => p i ^ 2) σ =
      1 / cL (fun i => p i ^ 2) σ + 1 / cL (fun i => p i ^ 2) σ +
      (1 / cL (fun i => p i ^ 2) σ + 1 / cL (fun i => p i ^ 2) σ) := fun σ _ => by ring
  rw [sum_congr rfl e]; linarith
end RheoOED
