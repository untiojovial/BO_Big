import RheoOED.Geometry
/-!
# Pulling the Blaschke products back to the band of rates
-/
open Real Finset
namespace RheoOED

theorem slitG_step {c h : ℝ} (c0 : 0 < c) (ch : c < h) (h1 : h < 1) :
    slitG (stp c) (mob (stp c) (h ^ 2)) = slitG c h := by
  have c1 := ch.trans h1
  obtain ⟨-, p1, -, -⟩ := stp_spec c0 c1
  have e1 := slitF_step c0 c1 ⟨ch.le, h1.le⟩
  have e2 := slitF_step (u := 1) c0 c1 ⟨c1.le, le_rfl⟩
  rw [one_pow, mob_one p1] at e2
  have := (slitF_one_pos c0 c1).ne'
  rw [slitG, slitG, e1, e2, mul_div_mul_left]
  positivity

theorem one_factor {h t τ : ℝ} (hh : |h| < 1) (ht : |t| < 1) (hτ : |τ| < 1) :
    ((h - τ) / (1 - h * τ) - (h - t) / (1 - h * t)) /
      (1 - (h - τ) / (1 - h * τ) * ((h - t) / (1 - h * t))) = (t - τ) / (1 - τ * t) := by
  have aux : ∀ x y : ℝ, |x| < 1 → |y| < 1 → 0 < 1 - x * y := fun x y hx hy => by
    have : |x * y| < 1 := by rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hx hy.le
    linarith [(abs_lt.1 this).2]
  have a1 := (aux h τ hh hτ).ne'
  have a2 := (aux h t hh ht).ne'
  have a3 := (aux τ t hτ ht).ne'
  have a4 := (aux h h hh hh).ne'
  have n1 : (h - τ) / (1 - h * τ) - (h - t) / (1 - h * t) =
      (t - τ) * (1 - h * h) / ((1 - h * τ) * (1 - h * t)) := by field_simp; ring
  have n2 : 1 - (h - τ) / (1 - h * τ) * ((h - t) / (1 - h * t)) =
      (1 - τ * t) * (1 - h * h) / ((1 - h * τ) * (1 - h * t)) := by field_simp; ring
  rw [n1, n2, div_div_div_cancel_right₀ (mul_ne_zero a1 a2), mul_div_mul_right _ _ a4]

theorem two_factors {k t ρ τ : ℝ} (k0 : 0 < k) (k1 : k < 1) (ht : |t| < 1)
    (hρ : ρ ∈ Set.Icc (-k) k) (hτ1 : |τ| < 1) (hτ : τ ^ 2 * (1 + ρ * k) = ρ + k) :
    (t - τ) / (1 - τ * t) * ((t - -τ) / (1 - -τ * t)) =
      (mob k (t ^ 2) - ρ) / (1 - ρ * mob k (t ^ 2)) := by
  have aux : ∀ x y : ℝ, |x| < 1 → |y| < 1 → 0 < 1 - x * y := fun x y hx hy => by
    have : |x * y| < 1 := by rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hx hy.le
    linarith [(abs_lt.1 this).2]
  have a1 := (aux τ t hτ1 ht).ne'
  have a2 := (aux (-τ) t (by rwa [abs_neg]) ht).ne'
  have t2 : |t ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) ht two_ne_zero
  have a3 := aux k (t ^ 2) (by rwa [abs_of_pos k0]) t2
  have a4 : 0 < 1 + ρ * k := by nlinarith [hρ.1, hρ.2]
  have a5 : 1 - τ ^ 2 * t ^ 2 ≠ 0 := by
    have : 1 - τ ^ 2 * t ^ 2 = (1 - τ * t) * (1 - -τ * t) := by ring
    rw [this]; exact mul_ne_zero a1 a2
  have n1 : mob k (t ^ 2) - ρ = (1 + ρ * k) * (t ^ 2 - τ ^ 2) / (1 - k * t ^ 2) := by
    rw [mob, eq_div_iff a3.ne', sub_mul, div_mul_cancel₀ _ a3.ne']; linear_combination hτ
  have n2 : 1 - ρ * mob k (t ^ 2) = (1 + ρ * k) * (1 - τ ^ 2 * t ^ 2) / (1 - k * t ^ 2) := by
    rw [mob, eq_div_iff a3.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ a3.ne']
    linear_combination (t ^ 2) * hτ
  rw [n1, n2, div_div_div_cancel_right₀ a3.ne', mul_div_mul_left _ _ a4.ne', div_mul_div_comm]
  congr 1 <;> ring

/-- The product with zeros `ρ i`, seen from the band, is a product with twice as many zeros. -/
theorem pulled {c h : ℝ} (c0 : 0 < c) (ch : c < h) (h1 : h < 1) {m : ℕ} (ρ : Fin m → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (-stp c) (stp c)) :
    ∃ p : Fin m × Bool → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ t, |t| < 1 → blR p ((h - t) / (1 - h * t)) =
        ∏ i, (mob (stp c) (t ^ 2) - ρ i) / (1 - ρ i * mob (stp c) (t ^ 2)) := by
  have c1 := ch.trans h1
  have h0 := c0.trans ch
  obtain ⟨k0, k1, e, -⟩ := stp_spec c0 c1
  set k := stp c
  have den : ∀ i, 0 < 1 + ρ i * k := fun i => by nlinarith [(hρ i).1, (hρ i).2]
  let τ : Fin m → ℝ := fun i => √((ρ i + k) / (1 + ρ i * k))
  have τ0 : ∀ i, 0 ≤ τ i := fun i => sqrt_nonneg _
  have τs : ∀ i, τ i ^ 2 = (ρ i + k) / (1 + ρ i * k) := fun i =>
    sq_sqrt (div_nonneg (by linarith [(hρ i).1]) (den i).le)
  have τc : ∀ i, τ i ≤ c := fun i => by
    refine abs_le_of_sq_le_sq' ?_ c0.le |>.2
    rw [τs, div_le_iff₀ (den i)]
    have hk : 0 ≤ (k - ρ i) * (1 - k ^ 2) := mul_nonneg (by linarith [(hρ i).2]) (by nlinarith)
    have : (1 + k ^ 2) * (c ^ 2 * (1 + ρ i * k)) = 2 * k * (1 + ρ i * k) := by rw [← e]; ring
    have h3 : 0 < 1 + k ^ 2 := by positivity
    have : (1 + k ^ 2) * (ρ i + k) ≤ (1 + k ^ 2) * (c ^ 2 * (1 + ρ i * k)) := by rw [this]; nlinarith
    exact le_of_mul_le_mul_left this h3
  have τ1 : ∀ i, |τ i| < 1 := fun i => by rw [abs_of_nonneg (τ0 i)]; linarith [τc i]
  let sg : Bool → ℝ := fun b => if b then -1 else 1
  have hh : |h| < 1 := by rwa [abs_of_pos h0]
  refine ⟨fun x => (h - sg x.2 * τ x.1) / (1 - h * (sg x.2 * τ x.1)), ?_, fun t ht => ?_⟩
  · rintro ⟨i, b⟩
    have := τ0 i; have := τc i
    cases b
    · simp only [sg, if_neg Bool.false_ne_true, one_mul]
      have d : 0 < 1 - h * τ i := by nlinarith
      exact ⟨div_pos (by linarith) d, by rw [div_lt_one d]; nlinarith⟩
    · simp only [sg, if_true, neg_one_mul, sub_neg_eq_add, mul_neg]
      have d : 0 < 1 + h * τ i := by positivity
      exact ⟨by positivity, by rw [div_lt_one d]; nlinarith⟩
  · rw [blR, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    have e1 := one_factor hh ht (τ1 i)
    have e2 := one_factor hh ht (τ := -τ i) (by rw [abs_neg]; exact τ1 i)
    simp only [sg, if_neg Bool.false_ne_true, if_true, one_mul, neg_one_mul]
    rw [e1, e2]
    exact two_factors k0 k1 ht (hρ i) (τ1 i) (by rw [τs]; exact div_mul_cancel₀ _ (den i).ne')

theorem halfTan_mono {w a b : ℝ} (hw : 0 < w) (ha : 0 < a) (hab : a ≤ b) :
    halfTan w a ≤ halfTan w b := by
  obtain ⟨p0, p1, ep⟩ := halfTan_spec hw ha
  obtain ⟨r0, r1, er⟩ := halfTan_spec hw (ha.trans_le hab)
  set p := halfTan w a
  set r := halfTan w b
  by_contra hc; push_neg at hc
  have q1 : 0 < 1 - p ^ 2 := by nlinarith
  have q2 : 0 < 1 - r ^ 2 := by nlinarith
  rw [← ep, ← er, div_le_div_iff₀ q1 q2] at hab
  have : 0 < (p - r) * (1 + p * r) := mul_pos (by linarith) (by positivity)
  nlinarith [mul_pos hw this]

/-- A rate of the band is a point `t` of the slit. -/
theorem band_point {c h q : ℝ} (c0 : 0 < c) (ch : c < h) (h1 : h < 1)
    (q1 : (h - c) / (1 - h * c) ≤ q) (q2 : q ≤ (h + c) / (1 + h * c)) (q3 : q < 1) :
    ∃ t, |t| ≤ c ∧ (h - t) / (1 - h * t) = q := by
  have h0 := c0.trans ch
  have d1 : 0 < 1 - h * c := by nlinarith
  have d2 : 0 < 1 + h * c := by positivity
  rw [div_le_iff₀ d1] at q1
  rw [le_div_iff₀ d2] at q2
  have d : 0 < 1 - h * q := by nlinarith
  refine ⟨(h - q) / (1 - h * q), ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ d, div_le_iff₀ d]; constructor <;> nlinarith
  · have h2 : 1 - h ^ 2 ≠ 0 := by nlinarith
    have : 1 - h * ((h - q) / (1 - h * q)) = (1 - h ^ 2) / (1 - h * q) := by field_simp; ring
    rw [this]; field_simp; ring

theorem mob_slit_mem {c t : ℝ} (c0 : 0 < c) (c1 : c < 1) (ht : |t| ≤ c) :
    mob (stp c) (t ^ 2) ∈ Set.Icc (-stp c) (stp c) := by
  obtain ⟨k0, k1, e, -⟩ := stp_spec c0 c1
  set k := stp c
  have t2 : t ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
  have t3 : t ^ 2 < 1 := by nlinarith
  have d : 0 < 1 - k * t ^ 2 := by nlinarith [sq_nonneg t]
  have m := mul_le_mul_of_nonneg_right t2 (show 0 ≤ 1 + k ^ 2 by positivity)
  rw [mob, Set.mem_Icc, le_div_iff₀ d, div_le_iff₀ d]
  constructor
  · nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - k ^ 2 by nlinarith)]
  · nlinarith
end RheoOED
