import RheoOED.SlitAlg
import RheoOED.ModulusErr
/-!
# Sizes of the products of steps on the slit, on the circle and at a real point
-/
open Finset
namespace RheoOED

variable {c : ℝ}

theorem mob_norm_ge {e : ℝ} (h0 : 0 < e) (h1 : e < 1) {z : ℂ} (hz : 1 ≤ ‖z‖) (hd : 1 - e * z ≠ 0) :
    1 ≤ ‖mob (e : ℂ) z‖ ∧ (1 < ‖z‖ → 1 < ‖mob (e : ℂ) z‖) := by
  have key : ‖1 - e * z‖ ^ 2 - ‖z - e‖ ^ 2 = (1 - e ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have p : 0 < ‖1 - e * z‖ := norm_pos_iff.2 hd
  have q : 0 < 1 - e ^ 2 := by nlinarith
  rw [mob, norm_div, le_div_iff₀ p, lt_div_iff₀ p, one_mul]
  constructor
  · have : 0 ≤ (1 - e ^ 2) * (‖z‖ ^ 2 - 1) := mul_nonneg q.le (by nlinarith)
    exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
  · intro h
    have : 0 < (1 - e ^ 2) * (‖z‖ ^ 2 - 1) := mul_pos q (by nlinarith)
    exact abs_lt_of_sq_lt_sq' (by linarith) (norm_nonneg _) |>.2

/-- What the polynomial identities say about the numbers `Xseq`. -/
theorem Xseq_facts (h0 : 0 < c) (h1 : c < 1) {u σ : ℂ} (hu : ‖u‖ ≤ 1) (hσ : σ ^ 2 = u ^ 2 - c ^ 2)
    (i : ℕ) : Xseq c ((u + σ) / c) i ≠ 0 ∧ (slitSeq c i : ℂ) * jk (Xseq c ((u + σ) / c) i) = posC c u i ∧
      1 - (slitE c i : ℂ) * Xseq c ((u + σ) / c) i ^ 2 ≠ 0 := by
  obtain ⟨x, y, d, -, -, -, H⟩ := step_poly h0 h1 i
  obtain ⟨_, _, _, -, -, -, H'⟩ := step_poly h0 h1 (i + 1)
  obtain ⟨R, P, -⟩ := H u σ hu hσ
  refine ⟨R.X_ne, ?_, (H' u σ hu hσ).2.2 i (Nat.lt_succ_self i)⟩
  rw [← R.val, ← mul_div_assoc, P, mul_div_cancel_right₀ _ R.ne]

theorem Xseq_ge (h0 : 0 < c) (h1 : c < 1) {u σ : ℂ} (hu : ‖u‖ ≤ 1) (hσ : σ ^ 2 = u ^ 2 - c ^ 2)
    (h : 1 ≤ ‖(u + σ) / c‖) (i : ℕ) : 1 ≤ ‖Xseq c ((u + σ) / c) i‖ ∧
      (1 < ‖(u + σ) / c‖ → 1 < ‖Xseq c ((u + σ) / c) i‖) := by
  induction i with
  | zero => exact ⟨h, id⟩
  | succ i ih =>
    obtain ⟨e0, e1, -, -⟩ := slitE_spec h0 h1 i
    have := mob_norm_ge e0 e1 (z := Xseq c ((u + σ) / c) i ^ 2)
      (by rw [norm_pow]; exact one_le_pow₀ ih.1) (Xseq_facts h0 h1 hu hσ i).2.2
    exact ⟨this.1, fun h => this.2 (by rw [norm_pow]; exact one_lt_pow₀ (ih.2 h) two_ne_zero)⟩

theorem Xseq_le (h0 : 0 < c) (h1 : c < 1) {X : ℂ} (h : ‖X‖ ≤ 1) (i : ℕ) : ‖Xseq c X i‖ ≤ 1 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨e0, e1, -, -⟩ := slitE_spec h0 h1 i
    exact mob_norm e0 e1 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ih)

/-- A choice of the square root with `‖X₀‖ ≥ 1`, and `> 1` off the slit. -/
theorem exists_root (h0 : 0 < c) (u : ℂ) : ∃ σ : ℂ, σ ^ 2 = u ^ 2 - c ^ 2 ∧ 1 ≤ ‖(u + σ) / c‖ ∧
    (1 < ‖(u + σ) / c‖ ∨ ∃ t : ℝ, t ∈ Set.Icc (-c) c ∧ u = t) := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - (c : ℂ) ^ 2) two_pos
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have AB : (u + σ) / c * ((u + -σ) / c) = 1 := by
    field_simp; linear_combination -hσ
  have nAB := congrArg norm AB
  rw [norm_mul, norm_one] at nAB
  rcases lt_trichotomy ‖(u + σ) / c‖ 1 with h | h | h
  · have : 1 < ‖(u + -σ) / c‖ := by
      have := norm_nonneg ((u + -σ) / c)
      by_contra h2; push_neg at h2
      nlinarith [norm_nonneg ((u + σ) / c)]
    exact ⟨-σ, by rw [neg_sq, hσ], this.le, Or.inl this⟩
  · refine ⟨σ, hσ, h.ge, Or.inr ⟨c * ((u + σ) / c).re, ?_, ?_⟩⟩
    · have := abs_le.1 (Complex.abs_re_le_norm ((u + σ) / c))
      rw [h] at this
      constructor <;> nlinarith [this.1, this.2]
    · set A := (u + σ) / c with hA
      have inv : (u + -σ) / c = (starRingEnd ℂ) A := by
        rw [← inv_eq_of_mul_eq_one_right AB, Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp
      have sum := Complex.add_conj A
      rw [← inv] at sum
      have : A + (u + -σ) / c = 2 * u / c := by rw [hA]; ring
      rw [this] at sum
      push_cast at sum ⊢
      field_simp at sum
      linear_combination sum / 2
  · exact ⟨σ, hσ, h.le, Or.inl h⟩

theorem posC_circle (h0 : 0 < c) (h1 : c < 1) {u : ℂ} (hu : ‖u‖ = 1) (i : ℕ) : ‖posC c u i‖ = 1 := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 (i + 1)
    have h2 : ‖posC c u i ^ 2‖ = 1 := by rw [norm_pow, ih, one_pow]
    refine le_antisymm (mob_norm a b h2.le) (mob_norm_ge a b h2.ge fun h => ?_).1
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg a.le, h2] at this
    linarith

theorem joukowski_bounds {κ R T : ℝ} (k0 : 0 < κ) (k1 : κ < 1) (hR : 1 ≤ R)
    (hT : 2 / κ = T) (a : T ≤ R + R⁻¹) (b : R - R⁻¹ ≤ T) :
    1 / κ ≤ R ∧ slitA κ 1 ≤ Real.log R ∧ Real.log R ≤ slitA κ 1 + 2 * κ := by
  have R0 : 0 < R := by linarith
  have s := Real.sq_sqrt (show 0 ≤ 1 ^ 2 - κ ^ 2 by nlinarith)
  have s0 := Real.sqrt_nonneg ((1 : ℝ) ^ 2 - κ ^ 2)
  set q := √(1 ^ 2 - κ ^ 2)
  have a' : 0 ≤ κ * R ^ 2 - 2 * R + κ := by
    rw [← hT, div_le_iff₀ k0] at a
    have : R * R⁻¹ = 1 := mul_inv_cancel₀ R0.ne'
    nlinarith
  have b' : κ * R ^ 2 - 2 * R - κ ≤ 0 := by
    rw [← hT, le_div_iff₀ k0] at b
    have : R * R⁻¹ = 1 := mul_inv_cancel₀ R0.ne'
    nlinarith
  have q1 : 1 - κ < q := by
    by_contra h; push_neg at h
    have h2 : q ^ 2 ≤ (1 - κ) ^ 2 := pow_le_pow_left₀ s0 h 2
    nlinarith
  have l : 1 + q ≤ κ * R := by
    by_contra h
    push_neg at h
    have h2 : (κ * R - 1) ^ 2 ≥ q ^ 2 := by rw [s]; nlinarith
    have : κ * R ≤ 1 - q := by
      by_contra h3; push_neg at h3
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h3)]
    nlinarith
  have l' : (1 + q) / κ ≤ R := by rw [div_le_iff₀ k0]; linarith
  have q2 : 1 - κ ^ 2 ≤ q := by nlinarith
  refine ⟨?_, Real.log_le_log (by positivity) l', ?_⟩
  · rw [div_le_iff₀ k0]; linarith
  · have u : κ * R ≤ (1 + q) * (1 + 2 * κ ^ 2) := by
      have h2 : (κ * R - 1) ^ 2 ≤ (1 + κ ^ 2) ^ 2 := by nlinarith [sq_nonneg κ]
      have := (abs_le_of_sq_le_sq' h2 (by positivity)).2
      nlinarith [sq_nonneg κ]
    have u' : R ≤ (1 + q) / κ * (1 + 2 * κ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ k0]; linarith
    have := Real.log_le_log R0 u'
    rw [Real.log_mul (by positivity) (by positivity)] at this
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * κ ^ 2 by positivity)
    have e : slitA κ 1 = Real.log ((1 + q) / κ) := rfl
    have : Real.log R ≤ slitA κ 1 + 2 * κ ^ 2 := by rw [e]; linarith
    nlinarith

theorem Xseq_circle (h0 : 0 < c) (h1 : c < 1) {u σ : ℂ} (hu : ‖u‖ = 1) (hσ : σ ^ 2 = u ^ 2 - c ^ 2)
    (h : 1 ≤ ‖(u + σ) / c‖) (i : ℕ) :
    1 / slitSeq c i ≤ ‖Xseq c ((u + σ) / c) i‖ ∧
    slitA (slitSeq c i) 1 ≤ Real.log ‖Xseq c ((u + σ) / c) i‖ ∧
      Real.log ‖Xseq c ((u + σ) / c) i‖ ≤ slitA (slitSeq c i) 1 + 2 * slitSeq c i := by
  obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 i
  obtain ⟨X0, e, -⟩ := Xseq_facts h0 h1 hu.le hσ i
  have g := (Xseq_ge h0 h1 hu.le hσ h i).1
  set X := Xseq c ((u + σ) / c) i
  have e' := congrArg norm e
  rw [posC_circle h0 h1 hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg a.le, jk, norm_div] at e'
  have e2 : 2 / slitSeq c i = ‖X + X⁻¹‖ := by
    rw [div_eq_iff a.ne']; simp at e'; linarith
  refine joukowski_bounds a b g e2 ?_ ?_
  · exact (norm_add_le _ _).trans (by rw [norm_inv])
  · have := norm_sub_norm_le X (-X⁻¹)
    rw [norm_neg, norm_inv, sub_neg_eq_add] at this; exact this

theorem posC_real (c v : ℝ) (i : ℕ) : posC c (v : ℂ) i = (posSeq c v i : ℝ) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [posC, ih, posSeq, mob, mob]; push_cast; rfl

theorem Xseq_real (h0 : 0 < c) (h1 : c < 1) {v : ℝ} (hv : c < v) (hv1 : v < 1) (i : ℕ) :
    Xseq c (((v : ℂ) + (√(v ^ 2 - c ^ 2) : ℝ)) / c) i =
      (Real.exp (slitA (slitSeq c i) (posSeq c v i)) : ℝ) := by
  have v0 := h0.trans hv
  have q0 : 0 < v ^ 2 - c ^ 2 := by nlinarith
  have s := Real.sq_sqrt q0.le
  have s0 := Real.sqrt_pos.2 q0
  have hσ : ((√(v ^ 2 - c ^ 2) : ℝ) : ℂ) ^ 2 = (v : ℂ) ^ 2 - c ^ 2 := by exact_mod_cast s
  have hu : ‖(v : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg v0.le]; exact hv1.le
  have real : ∀ i, ∃ r : ℝ, Xseq c (((v : ℂ) + (√(v ^ 2 - c ^ 2) : ℝ)) / c) i = r := by
    intro i
    induction i with
    | zero => exact ⟨(v + √(v ^ 2 - c ^ 2)) / c, by simp [Xseq]⟩
    | succ i ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨mob (slitE c i) (r ^ 2), by rw [Xseq, hr, mob, mob]; push_cast; rfl⟩
  have g : 1 < ‖((v : ℂ) + (√(v ^ 2 - c ^ 2) : ℝ)) / c‖ := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      lt_div_iff₀ h0]; linarith
  obtain ⟨r, hr⟩ := real i
  have g' := (Xseq_ge h0 h1 hu hσ g.le i).2 g
  obtain ⟨X0, e, -⟩ := Xseq_facts h0 h1 hu hσ i
  obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 i
  obtain ⟨p, p1⟩ := posSeq_mem h0 h1 hv hv1 i
  rw [hr] at g' e X0 ⊢
  rw [posC_real, jk] at e
  have e' : slitSeq c i * ((r + r⁻¹) / 2) = posSeq c v i := by exact_mod_cast e
  set κ := slitSeq c i
  set P := posSeq c v i
  have r0 : r ≠ 0 := by exact_mod_cast X0
  have rr : r * r⁻¹ = 1 := mul_inv_cancel₀ r0
  have rpos : 0 < r := by
    rcases lt_or_gt_of_ne r0 with h | h
    · have := inv_lt_zero.2 h; nlinarith
    · exact h
  rw [Complex.norm_real, Real.norm_of_nonneg rpos.le] at g'
  have ri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ g'
  have q : κ * r = P + √(P ^ 2 - κ ^ 2) := by
    have h2 : √(P ^ 2 - κ ^ 2) = κ * r - P := by
      rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by nlinarith)]
      rw [← e']; linear_combination κ ^ 2 * rr
    rw [h2]; ring
  congr 1
  have : r = (P + √(P ^ 2 - κ ^ 2)) / κ := by rw [← q]; field_simp
  rw [slitA, ← this, Real.exp_log rpos]
end RheoOED
