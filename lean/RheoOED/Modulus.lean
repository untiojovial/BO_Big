import RheoOED.Landen
/-!
# The modulus of a slit and its doubling
-/
open Real Set
namespace RheoOED

variable {c u : ℝ}

theorem slitL_step (h0 : 0 < c) (h1 : c < 1) :
    slitL (stp c) = ((1 - c ^ 2) / (1 + c ^ 2)) ^ 2 := by
  obtain ⟨p0, p1, e, l⟩ := stp_spec h0 h1
  set k := stp c
  have ec : c ^ 2 = 2 * k / (1 + k ^ 2) := by rw [eq_div_iff (by positivity)]; exact e
  rw [ec]; unfold slitL
  have h3 : 1 + k ^ 2 ≠ 0 := by positivity
  have h4 : 1 + k ≠ 0 := by positivity
  have h5 : 1 + k ^ 2 + 2 * k ≠ 0 := by positivity
  field_simp; ring

/-- Landen's transformation for the complete integral. -/
theorem landen (h0 : 0 < c) (h1 : c < 1) :
    ellK (slitL (stp c)) = 2 * (1 + c ^ 2) / (1 + c) ^ 2 * ellK (slitL c) := by
  obtain ⟨p0, p1, e, l⟩ := stp_spec h0 h1
  have := slitF_step (u := 1) h0 h1 ⟨h1.le, le_rfl⟩
  rw [one_pow, mob_one p1, slitF_one h0 h1, slitF_one p0 p1] at this
  set k := stp c
  have ec : c ^ 2 = 2 * k / (1 + k ^ 2) := by rw [eq_div_iff (by positivity)]; exact e
  have e1 : 1 + c ^ 2 = (1 + k) ^ 2 / (1 + k ^ 2) := by rw [ec]; field_simp; ring
  rw [e1]
  have h4 : 1 + k ≠ 0 := by positivity
  have h3 : 1 + k ^ 2 ≠ 0 := by positivity
  have h2 : 1 + c ≠ 0 := by positivity
  field_simp at this ⊢
  linarith

/-- The modulus of the slit; the paper's `V`. -/
noncomputable def slitV (c : ℝ) : ℝ := π * ellK (slitL c) / ellK (1 - slitL c)

theorem slitV_pos (h0 : 0 < c) (h1 : c < 1) : 0 < slitV c := by
  obtain ⟨l0, l1⟩ := slitL_mem h0 h1
  exact div_pos (mul_pos pi_pos (ellK_pos l1 l0.le)) (ellK_pos (by linarith) (by linarith))

theorem step_aux1 {m s : ℝ} (s0 : 0 < s) (hs : s ^ 2 = m) :
    2 * (1 + ((1 - s) / (1 + s)) ^ 2) / (1 + (1 - s) / (1 + s)) ^ 2 = 1 + m := by
  subst hs; have h5 : 1 + s ≠ 0 := by positivity
  field_simp; ring

theorem step_aux2 {m s : ℝ} (s0 : 0 < s) (hs : s ^ 2 = m) :
    (1 - ((1 - s) / (1 + s)) ^ 2) / (1 + ((1 - s) / (1 + s)) ^ 2) = 2 * s / (1 + m) := by
  subst hs; have h5 : 1 + s ≠ 0 := by positivity
  have h6 : (1 + s) ^ 2 + (1 - s) ^ 2 ≠ 0 := by positivity
  have h7 : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp; ring

theorem slitV_step (h0 : 0 < c) (h1 : c < 1) : slitV (stp c) = 2 * slitV c := by
  set q := (1 - c) / (1 + c) with hq
  have a1 : 0 < 1 - c := by linarith
  have a2 : 0 < 1 + c := by linarith
  have q0 : 0 < q := div_pos a1 a2
  have q1 : q < 1 := by rw [hq, div_lt_one a2]; linarith
  -- the slit whose parameter is complementary to that of `stp c`
  set m := (1 - q ^ 2) / (1 + q ^ 2) with hm
  have q2 : q ^ 2 < 1 := by nlinarith
  have m0 : 0 < m := div_pos (by linarith) (by positivity)
  have m1 : m < 1 := by rw [hm, div_lt_one (by positivity)]; nlinarith
  set d := (1 - √m) / (1 + √m) with hd
  have s0 : 0 < √m := sqrt_pos.2 m0
  have s1 : √m < 1 := by rw [sqrt_lt' one_pos]; linarith
  have s2 := sq_sqrt m0.le
  have d0 : 0 < d := div_pos (by linarith) (by linarith)
  have d1 : d < 1 := by rw [hd, div_lt_one (by linarith)]; linarith
  have e1 : (1 - d) / (1 + d) = √m := by
    rw [hd]; have : 1 + √m ≠ 0 := by positivity
    field_simp; ring
  have e2 : slitL d = m ^ 2 := by
    rw [slitL, e1]; calc √m ^ 4 = (√m ^ 2) ^ 2 := by ring
      _ = m ^ 2 := by rw [s2]
  have em : m = 2 * c / (1 + c ^ 2) := by
    rw [hm, hq]; have := a2.ne'
    have h3 : (1 + c) ^ 2 + (1 - c) ^ 2 ≠ 0 := by positivity
    have h4 : 1 + c ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have e3 : slitL d = 1 - slitL (stp c) := by
    rw [e2, slitL_step h0 h1, em]
    have h4 : 1 + c ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have ed : d ^ 2 = ((1 - √m) / (1 + √m)) ^ 2 := by rw [hd]
  have e4 : 2 * (1 + d ^ 2) / (1 + d) ^ 2 = 1 + m := step_aux1 s0 s2
  have e5 : (1 - d ^ 2) / (1 + d ^ 2) = 2 * √m / (1 + m) := step_aux2 s0 s2
  have e6 : slitL (stp d) = 1 - slitL c := by
    rw [slitL_step d0 d1, e5, div_pow, mul_pow, s2, em, slitL]
    have h4 : 1 + c ^ 2 ≠ 0 := by positivity
    have h5 : 1 + c ≠ 0 := a2.ne'
    have h6 : 1 + c ^ 2 + 2 * c ≠ 0 := by positivity
    field_simp; ring
  have L1 := landen h0 h1
  have L2 := landen d0 d1
  rw [e4, e6, e3] at L2
  obtain ⟨l0, l1⟩ := slitL_mem h0 h1
  obtain ⟨p0, p1, -, -⟩ := stp_spec h0 h1
  obtain ⟨l0', l1'⟩ := slitL_mem p0 p1
  have k1 := (ellK_pos (l := 1 - slitL c) (by linarith) (by linarith)).ne'
  have k2 := (ellK_pos (l := 1 - slitL (stp c)) (by linarith) (by linarith)).ne'
  have k3 : 1 + m = (1 + c) ^ 2 / (1 + c ^ 2) := by
    rw [em]; have h4 : 1 + c ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [slitV, slitV, L1, L2, k3]
  have h4 : 1 + c ^ 2 ≠ 0 := by positivity
  have h5 : 1 + c ≠ 0 := a2.ne'
  field_simp; ring

theorem slitV_bounds (h0 : 0 < c) (h1 : c < 1) :
    (1 - c) ^ 2 * slitF c 1 ≤ slitV c ∧ slitV c ≤ (1 + c) ^ 2 * slitF c 1 := by
  obtain ⟨l0, l1⟩ := slitL_mem h0 h1
  have p := pi_pos
  obtain ⟨b1, b2⟩ := ellK_bounds (l := 1 - slitL c) (by linarith) (by linarith)
  have k0 := ellK_pos l1 l0.le
  have k1 := ellK_pos (l := 1 - slitL c) (by linarith) (by linarith)
  have a2 : 0 < 1 + c := by linarith
  have a1 : 0 < 1 - c := by linarith
  have e : √(1 - (1 - slitL c)) = ((1 - c) / (1 + c)) ^ 2 := by
    rw [sub_sub_cancel, slitL, show ((1 - c) / (1 + c)) ^ 4 = (((1 - c) / (1 + c)) ^ 2) ^ 2 by ring,
      sqrt_sq (by positivity)]
  rw [e] at b2
  rw [slitF_one h0 h1, slitV]
  constructor
  · rw [le_div_iff₀ k1]
    calc _ ≤ (1 - c) ^ 2 * (2 / (1 + c) ^ 2 * ellK (slitL c)) * (π / 2 / ((1 - c) / (1 + c)) ^ 2) :=
          mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = π * ellK (slitL c) := by field_simp; ring
  · rw [div_le_iff₀ k1]
    calc π * ellK (slitL c) = (1 + c) ^ 2 * (2 / (1 + c) ^ 2 * ellK (slitL c)) * (π / 2) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by positivity)

/-! ### Iteration -/

noncomputable def slitSeq (c : ℝ) : ℕ → ℝ
  | 0 => c
  | i + 1 => stp (slitSeq c i)

/-- The orbit of a point of the plane under the quadratic steps. -/
noncomputable def posSeq (c u : ℝ) : ℕ → ℝ
  | 0 => u
  | i + 1 => mob (slitSeq c (i + 1)) (posSeq c u i ^ 2)

theorem slitSeq_mem (h0 : 0 < c) (h1 : c < 1) (i : ℕ) :
    0 < slitSeq c i ∧ slitSeq c i < 1 ∧ slitSeq c i ≤ c ^ (i + 1) := by
  induction i with
  | zero => simp [slitSeq, h0, h1]
  | succ i ih =>
    obtain ⟨a, b, d⟩ := ih
    obtain ⟨p0, p1, -, l⟩ := stp_spec a b
    refine ⟨p0, p1, l.trans ?_⟩
    have : c ^ (i + 1) ≤ c := pow_le_of_le_one h0.le h1.le (by omega)
    calc slitSeq c i ^ 2 = slitSeq c i * slitSeq c i := sq _
      _ ≤ c ^ (i + 1) * c := mul_le_mul d (d.trans this) a.le (by positivity)
      _ = c ^ (i + 1 + 1) := by ring

theorem slitV_seq (h0 : 0 < c) (h1 : c < 1) (i : ℕ) : slitV (slitSeq c i) = 2 ^ i * slitV c := by
  induction i with
  | zero => simp [slitSeq]
  | succ i ih =>
    obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 i
    rw [slitSeq, slitV_step a b, ih]; ring

theorem posSeq_mem (h0 : 0 < c) (h1 : c < 1) (hu : c < u) (hu1 : u < 1) (i : ℕ) :
    slitSeq c i < posSeq c u i ∧ posSeq c u i < 1 := by
  induction i with
  | zero => exact ⟨hu, hu1⟩
  | succ i ih =>
    obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 i
    exact mob_step_mem a b ih.1 ih.2

/-- The exponent of the point `u` in the slit domain: a harmonic measure. -/
noncomputable def slitG (c u : ℝ) : ℝ := slitF c u / slitF c 1

theorem slitF_one_pos (h0 : 0 < c) (h1 : c < 1) : 0 < slitF c 1 := by
  obtain ⟨l0, l1⟩ := slitL_mem h0 h1
  rw [slitF_one h0 h1]
  have := ellK_pos l1 l0.le
  positivity

theorem slitF_seq (h0 : 0 < c) (h1 : c < 1) (hu : c < u) (hu1 : u < 1) (i : ℕ) :
    slitF (slitSeq c i) (posSeq c u i) = slitG c u * slitF (slitSeq c i) 1 := by
  induction i with
  | zero => simp only [slitSeq, posSeq, slitG]; rw [div_mul_cancel₀ _ (slitF_one_pos h0 h1).ne']
  | succ i ih =>
    obtain ⟨a, b, -⟩ := slitSeq_mem h0 h1 i
    obtain ⟨p, q⟩ := posSeq_mem h0 h1 hu hu1 i
    obtain ⟨-, p1, -, -⟩ := stp_spec a b
    have e1 := slitF_step a b ⟨p.le, q.le⟩
    have e2 := slitF_step (u := 1) a b ⟨b.le, le_rfl⟩
    rw [one_pow, mob_one p1] at e2
    simp only [slitSeq, posSeq]
    rw [e1, e2, ih]; ring

theorem slitG_mem (h0 : 0 < c) (h1 : c < 1) (hu : c < u) (hu1 : u < 1) :
    0 < slitG c u ∧ slitG c u ≤ 1 := by
  have p := slitF_one_pos h0 h1
  constructor
  · refine div_pos (lt_of_lt_of_le ?_ (slitF_bounds h0 h1 ⟨hu.le, hu1.le⟩).1) p
    refine log_pos ?_
    rw [lt_div_iff₀ h0, one_mul]
    have := sqrt_nonneg (u ^ 2 - c ^ 2); linarith
  · rw [slitG, div_le_one p]
    have sub : Icc u 1 ⊆ Icc c 1 := Icc_subset_Icc_left hu.le
    exact le_on ((slitF_cont h0 h1).mono sub)
      (fun x hx => slitF_hasDeriv h0 h1 (hu.trans hx.1) hx.2)
      (fun x hx => by positivity) ⟨hu1.le, le_rfl⟩
end RheoOED
