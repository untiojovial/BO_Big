import RheoOED.Modulus
/-!
# The algebra of the quadratic steps

With `u = c (X+1/X)/2`, the `i`-th step sends `X` to `Xseq c X i`, a finite Blaschke product of degree
`2^i`. A product of steps is, in the variable `u`, a quotient `P/D` with `P` of the same degree.
-/
open Polynomial Finset
namespace RheoOED

variable {c : ℝ}

/-- The parameter of the `i`-th step in the variable `X`. -/
noncomputable def slitE (c : ℝ) (i : ℕ) : ℝ :=
  slitSeq c (i + 1) ^ 2 / (1 + √(1 - slitSeq c (i + 1) ^ 4))

noncomputable def Xseq (c : ℝ) (X : ℂ) : ℕ → ℂ
  | 0 => X
  | i + 1 => mob (slitE c i : ℂ) (Xseq c X i ^ 2)

/-- The orbit of a complex point. -/
noncomputable def posC (c : ℝ) (u : ℂ) : ℕ → ℂ
  | 0 => u
  | i + 1 => mob (slitSeq c (i + 1) : ℂ) (posC c u i ^ 2)

/-- The Joukowski map. -/
noncomputable def jk (X : ℂ) : ℂ := (X + X⁻¹) / 2

theorem slitE_spec (h0 : 0 < c) (h1 : c < 1) (i : ℕ) :
    0 < slitE c i ∧ slitE c i < 1 ∧
      slitE c i * (1 + √(1 - slitSeq c (i + 1) ^ 4)) = slitSeq c (i + 1) ^ 2 ∧
      slitE c i ^ 2 * (1 + √(1 - slitSeq c (i + 1) ^ 4)) = 1 - √(1 - slitSeq c (i + 1) ^ 4) := by
  obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 (i + 1)
  set k := slitSeq c (i + 1)
  have k4 : k ^ 4 < 1 := pow_lt_one₀ a.le b (by norm_num)
  have k2 : k ^ 2 < 1 := pow_lt_one₀ a.le b (by norm_num)
  have s := Real.sq_sqrt (show 0 ≤ 1 - k ^ 4 by linarith)
  have s0 := Real.sqrt_nonneg (1 - k ^ 4)
  have e : slitE c i * (1 + √(1 - k ^ 4)) = k ^ 2 := by
    rw [slitE]; exact div_mul_cancel₀ _ (by positivity)
  have p : 0 < slitE c i := by rw [slitE]; positivity
  refine ⟨p, ?_, e, ?_⟩
  · nlinarith
  · have : (1 + √(1 - k ^ 4)) * (slitE c i ^ 2 * (1 + √(1 - k ^ 4))) =
        (1 + √(1 - k ^ 4)) * (1 - √(1 - k ^ 4)) := by
      calc _ = (slitE c i * (1 + √(1 - k ^ 4))) ^ 2 := by ring
        _ = k ^ 4 := by rw [e]; ring
        _ = _ := by linear_combination s
    exact mul_left_cancel₀ (by positivity) this

/-- `x + yσ = dX` and `x - yσ = d/X`. -/
structure Rep (σ X x y d : ℂ) : Prop where
  ne : d ≠ 0
  pos : x + y * σ = d * X
  neg : X * (x - y * σ) = d

theorem Rep.X_ne {σ X x y d : ℂ} (h : Rep σ X x y d) : X ≠ 0 := by
  intro h0; have := h.neg; rw [h0, zero_mul] at this; exact h.ne this.symm

theorem Rep.val {σ X x y d : ℂ} (h : Rep σ X x y d) : x / d = jk X := by
  have h1 := h.X_ne; have h2 := h.ne
  rw [jk, div_eq_div_iff h2 two_ne_zero]
  have : x - y * σ = d * X⁻¹ := by rw [← h.neg]; field_simp
  linear_combination h.pos + this

theorem Rep.mul {σ X x y d X' x' y' d' : ℂ} (h : Rep σ X x y d) (h' : Rep σ X' x' y' d') :
    Rep σ (X * X') (x * x' + y * y' * σ ^ 2) (x * y' + x' * y) (d * d') where
  ne := mul_ne_zero h.ne h'.ne
  pos := by linear_combination (x' + y' * σ) * h.pos + d * X * h'.pos
  neg := by linear_combination X' * (x' - y' * σ) * h.neg + d * h'.neg

theorem Rep.step {σ X x y d κ k δ e : ℂ} (h : Rep σ X x y d) (hk : κ ^ 2 * (1 + k ^ 2) = 2 * k)
    (h1 : e * (1 + δ) = k ^ 2) (h2 : e ^ 2 * (1 + δ) = 1 - δ)
    (hd : k * (d ^ 2 - k * κ ^ 2 * x ^ 2) ≠ 0) :
    1 - e * X ^ 2 ≠ 0 ∧ Rep σ (mob e (X ^ 2)) (κ ^ 2 * x ^ 2 - k * d ^ 2) (δ * κ ^ 2 * (x * y))
      (k * (d ^ 2 - k * κ ^ 2 * x ^ 2)) := by
  have X0 := h.X_ne
  have ex : 2 * x = d * (X + X⁻¹) := by
    have := h.val; have h2 := h.ne; rw [jk] at this; field_simp at this ⊢; linear_combination this
  have ey : 2 * (y * σ) = d * (X - X⁻¹) := by linear_combination 2 * h.pos - ex
  have D : k * (d ^ 2 - k * κ ^ 2 * x ^ 2) =
      d ^ 2 * (κ ^ 2 / 4) * (1 + δ) * ((1 - e * X ^ 2) * (1 - e * (X⁻¹) ^ 2)) := by
    have : x ^ 2 = d ^ 2 * (X + X⁻¹) ^ 2 / 4 := by linear_combination (2 * x + d * (X + X⁻¹)) / 4 * ex
    rw [this]
    have i1 : X * X⁻¹ = 1 := mul_inv_cancel₀ X0
    generalize X⁻¹ = Y at *
    linear_combination (-d ^ 2 / 2) * hk + (d ^ 2 * κ ^ 2 / 4 * (X ^ 2 + Y ^ 2)) * h1 -
      (d ^ 2 * κ ^ 2 / 4 * X ^ 2 * Y ^ 2) * h2 +
      (d ^ 2 * κ ^ 2 / 4) * (-2 * k ^ 2 - (1 - δ) * (X * Y + 1)) * i1
  have n1 : 1 - e * X ^ 2 ≠ 0 := fun h => hd (by rw [D, h]; ring)
  have P1 : κ ^ 2 * x ^ 2 - k * d ^ 2 + δ * κ ^ 2 * (x * y) * σ =
      d ^ 2 * (κ ^ 2 / 4) * (1 + δ) * ((X ^ 2 - e) * (1 - e * (X⁻¹) ^ 2)) := by
    have t1 : x ^ 2 = d ^ 2 * (X + X⁻¹) ^ 2 / 4 := by linear_combination (2 * x + d * (X + X⁻¹)) / 4 * ex
    have t2 : (x * y) * σ = d ^ 2 * (X + X⁻¹) * (X - X⁻¹) / 4 := by
      linear_combination (y * σ / 2) * ex + (d * (X + X⁻¹) / 4) * ey
    have : δ * κ ^ 2 * (x * y) * σ = δ * κ ^ 2 * (d ^ 2 * (X + X⁻¹) * (X - X⁻¹) / 4) := by rw [← t2]; ring
    rw [this, t1]
    have i1 : X * X⁻¹ = 1 := mul_inv_cancel₀ X0
    generalize X⁻¹ = Y at *
    linear_combination (d ^ 2 / 2) * hk + (d ^ 2 * κ ^ 2 / 4 * (X ^ 2 * Y ^ 2 + 1)) * h1 -
      (d ^ 2 * κ ^ 2 / 4 * Y ^ 2) * h2 + (d ^ 2 * κ ^ 2 / 4) * (2 + k ^ 2 * (X * Y + 1)) * i1
  have P2 : κ ^ 2 * x ^ 2 - k * d ^ 2 - δ * κ ^ 2 * (x * y) * σ =
      d ^ 2 * (κ ^ 2 / 4) * (1 + δ) * ((1 - e * X ^ 2) * ((X⁻¹) ^ 2 - e)) := by
    have t1 : x ^ 2 = d ^ 2 * (X + X⁻¹) ^ 2 / 4 := by linear_combination (2 * x + d * (X + X⁻¹)) / 4 * ex
    have t2 : (x * y) * σ = d ^ 2 * (X + X⁻¹) * (X - X⁻¹) / 4 := by
      linear_combination (y * σ / 2) * ex + (d * (X + X⁻¹) / 4) * ey
    have : δ * κ ^ 2 * (x * y) * σ = δ * κ ^ 2 * (d ^ 2 * (X + X⁻¹) * (X - X⁻¹) / 4) := by rw [← t2]; ring
    rw [this, t1]
    have i1 : X * X⁻¹ = 1 := mul_inv_cancel₀ X0
    generalize X⁻¹ = Y at *
    linear_combination (d ^ 2 / 2) * hk + (d ^ 2 * κ ^ 2 / 4 * (X ^ 2 * Y ^ 2 + 1)) * h1 -
      (d ^ 2 * κ ^ 2 / 4 * X ^ 2) * h2 + (d ^ 2 * κ ^ 2 / 4) * (2 + k ^ 2 * (X * Y + 1)) * i1
  refine ⟨n1, ⟨hd, ?_, ?_⟩⟩
  · rw [P1, D, mob]; field_simp; ring
  · rw [P2, D, mob]; field_simp; ring

theorem mob_norm {e : ℝ} (h0 : 0 < e) (h1 : e < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mob (e : ℂ) z‖ ≤ 1 := by
  have key : ‖1 - e * z‖ ^ 2 - ‖z - e‖ ^ 2 = (1 - e ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have p : 0 < ‖1 - e * z‖ := by
    rw [norm_pos_iff]; intro h
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at this
    nlinarith [norm_nonneg z]
  rw [mob, norm_div, div_le_one p]
  have h2 : 0 ≤ (1 - e ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg z])
  exact abs_le_of_sq_le_sq' (by linarith) p.le |>.2

theorem posC_norm (h0 : 0 < c) (h1 : c < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (i : ℕ) : ‖posC c u i‖ ≤ 1 := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 (i + 1)
    exact mob_norm a b (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ih)

/-- The polynomials of the `i`-th step. -/
theorem step_poly (h0 : 0 < c) (h1 : c < 1) (i : ℕ) : ∃ x y d : ℂ[X],
    x.natDegree ≤ 2 ^ i ∧ y.natDegree + 1 ≤ 2 ^ i ∧ d.natDegree ≤ 2 ^ i ∧
    ∀ u σ : ℂ, ‖u‖ ≤ 1 → σ ^ 2 = u ^ 2 - c ^ 2 →
      Rep σ (Xseq c ((u + σ) / c) i) (x.eval u) (y.eval u) (d.eval u) ∧
      (slitSeq c i : ℂ) * x.eval u = posC c u i * d.eval u ∧
      ∀ j < i, 1 - (slitE c j : ℂ) * Xseq c ((u + σ) / c) j ^ 2 ≠ 0 := by
  induction i with
  | zero =>
    refine ⟨X, 1, C (c : ℂ), by simp, by simp, by simp, fun u σ hu hσ => ?_⟩
    have cn : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    refine ⟨⟨by simpa using cn, ?_, ?_⟩, ?_, by simp⟩
    · simp [Xseq]; field_simp
    · simp [Xseq]; field_simp; linear_combination -hσ
    · simp [slitSeq, posC]; ring
  | succ i ih =>
    obtain ⟨x, y, d, dx, dy, dd, H⟩ := ih
    obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 i
    obtain ⟨a', b', -⟩ := slitSeq_mem h0 h1 (i + 1)
    obtain ⟨-, -, hk, -⟩ := stp_spec a b
    obtain ⟨e0, e1, e2, e3⟩ := slitE_spec h0 h1 i
    have hk' : slitSeq c i ^ 2 * (1 + slitSeq c (i + 1) ^ 2) = 2 * slitSeq c (i + 1) := hk
    clear hk
    have hkC : (slitSeq c i : ℂ) ^ 2 * (1 + (slitSeq c (i + 1) : ℂ) ^ 2) = 2 * (slitSeq c (i + 1) : ℂ) := by
      exact_mod_cast hk'
    have e2C : (slitE c i : ℂ) * (1 + (√(1 - slitSeq c (i + 1) ^ 4) : ℝ)) = (slitSeq c (i + 1) : ℂ) ^ 2 := by
      exact_mod_cast e2
    have e3C : (slitE c i : ℂ) ^ 2 * (1 + (√(1 - slitSeq c (i + 1) ^ 4) : ℝ)) =
        1 - (√(1 - slitSeq c (i + 1) ^ 4) : ℝ) := by
      exact_mod_cast e3
    set κ : ℝ := slitSeq c i
    set k : ℝ := slitSeq c (i + 1) with hkdef
    set δ : ℝ := √(1 - k ^ 4)
    set e : ℝ := slitE c i
    have p2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    have sq : ∀ (r : ℂ) (f : ℂ[X]), f.natDegree ≤ 2 ^ i → (C r * f ^ 2).natDegree ≤ 2 ^ (i + 1) := by
      intro r f hf
      refine (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_pow_le.trans ?_
      omega
    refine ⟨C ((κ : ℂ) ^ 2) * x ^ 2 - C (k : ℂ) * d ^ 2, C ((δ : ℂ) * (κ : ℂ) ^ 2) * (x * y),
      C (k : ℂ) * d ^ 2 - C ((k : ℂ) * (k * κ ^ 2)) * x ^ 2, ?_, ?_, ?_, fun u σ hu hσ => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le (sq _ _ dx) (sq _ _ dd))
    · have h2 := (natDegree_C_mul_le ((δ : ℂ) * (κ : ℂ) ^ 2) (x * y)).trans natDegree_mul_le
      omega
    · exact (natDegree_sub_le _ _).trans (max_le (sq _ _ dd) (sq _ _ dx))
    · obtain ⟨R, P, J⟩ := H u σ hu hσ
      have pn := posC_norm h0 h1 hu i
      have D : (k : ℂ) * (d.eval u ^ 2 - k * κ ^ 2 * x.eval u ^ 2) =
          k * d.eval u ^ 2 * (1 - k * posC c u i ^ 2) := by
        linear_combination (-(k : ℂ) ^ 2) * (κ * x.eval u + posC c u i * d.eval u) * P
      have kn : (k : ℂ) ≠ 0 := by exact_mod_cast a'.ne'
      have den : 1 - (k : ℂ) * posC c u i ^ 2 ≠ 0 := by
        intro h
        have := congrArg norm (sub_eq_zero.1 h)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg a'.le, norm_pow] at this
        have := pow_le_one₀ (n := 2) (norm_nonneg _) pn
        nlinarith
      have dn : (k : ℂ) * (d.eval u ^ 2 - k * κ ^ 2 * x.eval u ^ 2) ≠ 0 := by
        rw [D]; exact mul_ne_zero (mul_ne_zero kn (pow_ne_zero 2 R.ne)) den
      obtain ⟨n1, S⟩ := R.step hkC e2C e3C dn
      have ev : eval u (C (k : ℂ) * d ^ 2 - C ((k : ℂ) * (k * κ ^ 2)) * x ^ 2) =
          (k : ℂ) * (d.eval u ^ 2 - k * κ ^ 2 * x.eval u ^ 2) := by simp; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [ev]
        simpa [Xseq] using S
      · rw [ev, D]
        simp only [posC, eval_sub, eval_mul, eval_C, eval_pow]
        rw [← hkdef, mob]
        field_simp
        linear_combination (k : ℂ) * (1 - k * posC c u i ^ 2) * (κ * x.eval u + posC c u i * d.eval u) * P
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact J j h
        · exact n1

/-- **The product of steps as a rational function of `u`.** -/
theorem slit_poly (h0 : 0 < c) (h1 : c < 1) (s : Finset ℕ) : ∃ x d : ℂ[X],
    x.natDegree ≤ ∑ i ∈ s, 2 ^ i ∧
    ∀ u σ : ℂ, ‖u‖ ≤ 1 → σ ^ 2 = u ^ 2 - c ^ 2 → d.eval u ≠ 0 ∧
      ∏ i ∈ s, Xseq c ((u + σ) / c) i ≠ 0 ∧
      x.eval u / d.eval u = jk (∏ i ∈ s, Xseq c ((u + σ) / c) i) := by
  suffices ∃ x y d : ℂ[X], x.natDegree ≤ ∑ i ∈ s, 2 ^ i ∧
      (y = 0 ∨ y.natDegree + 1 ≤ ∑ i ∈ s, 2 ^ i) ∧ 
      ∀ u σ : ℂ, ‖u‖ ≤ 1 → σ ^ 2 = u ^ 2 - c ^ 2 →
        Rep σ (∏ i ∈ s, Xseq c ((u + σ) / c) i) (x.eval u) (y.eval u) (d.eval u) by
    obtain ⟨x, y, d, dx, -, H⟩ := this
    exact ⟨x, d, dx, fun u σ hu hσ => ⟨(H u σ hu hσ).ne, (H u σ hu hσ).X_ne, (H u σ hu hσ).val⟩⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, 1, by simp, Or.inl rfl, fun u σ _ _ => ⟨by simp, by simp, by simp⟩⟩
  | insert i s hi ih =>
    obtain ⟨x, y, d, dx, dy, H⟩ := ih
    obtain ⟨x', y', d', dx', dy', -, H'⟩ := step_poly h0 h1 i
    rw [sum_insert hi]
    set N := ∑ i ∈ s, 2 ^ i
    refine ⟨x' * x + y' * y * (X ^ 2 - C ((c : ℂ) ^ 2)), x' * y + x * y', d' * d, ?_, ?_,
      fun u σ hu hσ => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_)
      rcases dy with rfl | dy
      · simp
      · refine natDegree_mul_le.trans ?_
        have h2 : (y' * y).natDegree ≤ y'.natDegree + y.natDegree := natDegree_mul_le
        have h3 : (X ^ 2 - C ((c : ℂ) ^ 2)).natDegree = 2 := by compute_degree!
        omega
    · right
      have h1 : (x * y').natDegree ≤ x.natDegree + y'.natDegree := natDegree_mul_le
      rcases dy with rfl | dy
      · simp only [mul_zero, zero_add]; omega
      · have h2 : (x' * y).natDegree ≤ x'.natDegree + y.natDegree := natDegree_mul_le
        have := (natDegree_add_le (x' * y) (x * y')).trans (max_le_max h2 h1)
        rcases le_max_iff.1 this with h | h <;> omega
    · rw [prod_insert hi]
      have := (H' u σ hu hσ).1.mul (H u σ hu hσ)
      rw [hσ] at this
      simpa using this
end RheoOED
