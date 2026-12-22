import RheoOED.Elliptic
/-!
# The quadratic step (Landen) for a slit

`stp c` is the slit obtained from `[-c,c]` by the map `u ↦ mob (stp c) (u²)`. The step multiplies
`slitF` by a constant and doubles the modulus `slitV`.
-/
open Real Set
namespace RheoOED

/-- The Möbius map `x ↦ (x-e)/(1-ex)`. -/
def mob {K : Type*} [Field K] (e x : K) : K := (x - e) / (1 - e * x)

noncomputable def stp (c : ℝ) : ℝ := (1 - √(1 - c ^ 4)) / c ^ 2

variable {c u : ℝ}

theorem stp_spec (h0 : 0 < c) (h1 : c < 1) :
    0 < stp c ∧ stp c < 1 ∧ c ^ 2 * (1 + stp c ^ 2) = 2 * stp c ∧ stp c ≤ c ^ 2 := by
  have c4 : c ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have c40 : 0 < c ^ 4 := by positivity
  have c2 : c ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have c20 : 0 < c ^ 2 := by positivity
  have s := sq_sqrt (show 0 ≤ 1 - c ^ 4 by linarith)
  have s0 := sqrt_nonneg (1 - c ^ 4)
  have s1 : √(1 - c ^ 4) < 1 := by rw [sqrt_lt' one_pos]; linarith
  have e : c ^ 2 * (1 + stp c ^ 2) = 2 * stp c := by
    unfold stp; field_simp; ring_nf; rw [show √(1 - c ^ 4) ^ 2 = 1 - c ^ 4 from s]; ring
  have p0 : 0 < stp c := div_pos (by linarith) c20
  have p1 : stp c < 1 := by
    unfold stp; rw [div_lt_one c20]
    nlinarith
  refine ⟨p0, p1, e, ?_⟩
  nlinarith

theorem const_on {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x : ℝ} (hx : x ∈ Icc a b) : f x = f a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hi : interior (Icc a b) = Ioo a b := interior_Icc
  have h1 := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    (fun x hx => (hd x (hi ▸ hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (hi ▸ hx)).deriv.ge)
  have h2 := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun x hx => (hd x (hi ▸ hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (hi ▸ hx)).deriv.le)
  exact le_antisymm (h2 ha hx hx.1) (h1 ha hx hx.1)

theorem le_on {f f' : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f' x) {x : ℝ}
    (hx : x ∈ Icc a b) : f a ≤ f x := by
  have hi : interior (Icc a b) = Ioo a b := interior_Icc
  have h1 := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    (fun x hx => (hd x (hi ▸ hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (hi ▸ hx)).deriv]; exact h0 x (hi ▸ hx))
  exact h1 ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1

theorem mob_step_self (h0 : 0 < c) (h1 : c < 1) : mob (stp c) (c ^ 2) = stp c := by
  obtain ⟨p0, p1, e, l⟩ := stp_spec h0 h1
  have : 0 < 1 - stp c * c ^ 2 := by nlinarith
  unfold mob; rw [div_eq_iff this.ne']; linarith

theorem mob_one {e : ℝ} (he : e < 1) : mob e 1 = 1 := by
  unfold mob; rw [mul_one]; exact div_self (by linarith)

theorem mob_hasDeriv {k : ℝ} (h : 1 - k * u ^ 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => mob k (u ^ 2)) (2 * u * (1 - k ^ 2) / (1 - k * u ^ 2) ^ 2) u := by
  have a := (hasDerivAt_pow 2 u).sub_const k
  have b := ((hasDerivAt_pow 2 u).const_mul k).const_sub 1
  convert a.div b h using 1
  field_simp; ring

/-- `mob (stp c) (u²)` maps `[c,1]` into `[stp c, 1]`, strictly inside. -/
theorem mob_step_mem (h0 : 0 < c) (h1 : c < 1) (hu : c < u) (hu1 : u < 1) :
    stp c < mob (stp c) (u ^ 2) ∧ mob (stp c) (u ^ 2) < 1 := by
  obtain ⟨p0, p1, e, l⟩ := stp_spec h0 h1
  have u2 : u ^ 2 < 1 := by nlinarith
  have u3 : c ^ 2 < u ^ 2 := by nlinarith
  have : 0 < 1 - stp c * u ^ 2 := by nlinarith
  unfold mob
  constructor
  · rw [lt_div_iff₀ this]; nlinarith
  · rw [div_lt_one this]; nlinarith

theorem slitF_step (h0 : 0 < c) (h1 : c < 1) (hu : u ∈ Icc c 1) :
    slitF (stp c) (mob (stp c) (u ^ 2)) = 2 / (1 + stp c ^ 2) * slitF c u := by
  obtain ⟨p0, p1, e, l⟩ := stp_spec h0 h1
  set k := stp c with hk
  have den : ∀ u ∈ Icc c 1, 0 < 1 - k * u ^ 2 := fun u hu => by
    have u2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith
  have maps : MapsTo (fun u : ℝ => mob k (u ^ 2)) (Icc c 1) (Icc k 1) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simp only [hk, mob_step_self h0 h1]; exact ⟨le_rfl, p1.le⟩
    rcases eq_or_lt_of_le hu.2 with rfl | h'
    · simp only [one_pow, mob_one p1]; exact ⟨p1.le, le_rfl⟩
    · exact ⟨(mob_step_mem h0 h1 h h').1.le, (mob_step_mem h0 h1 h h').2.le⟩
  have c1 : ContinuousOn (fun u : ℝ => mob k (u ^ 2)) (Icc c 1) := fun u hu =>
    (mob_hasDeriv (den u hu).ne').continuousAt.continuousWithinAt
  have key := const_on (f := fun u => slitF k (mob k (u ^ 2)) - 2 / (1 + k ^ 2) * slitF c u)
    (((slitF_cont p0 p1).comp c1 maps).sub (continuousOn_const.mul (slitF_cont h0 h1)))
    (fun u hu => ?_) hu
  · simp only [hk, mob_step_self h0 h1, slitF_self, mul_zero, sub_zero] at key
    linarith
  have hu' : u ∈ Icc c 1 := ⟨hu.1.le, hu.2.le⟩
  have dn := den u hu'
  obtain ⟨m1, m2⟩ := mob_step_mem h0 h1 hu.1 hu.2
  have d1 := ((slitF_hasDeriv p0 p1 m1 m2).comp u (mob_hasDeriv dn.ne'))
  have d2 := (slitF_hasDeriv h0 h1 hu.1 hu.2).const_mul (2 / (1 + k ^ 2))
  convert d1.sub d2 using 1
  have u0 : 0 < u := h0.trans hu.1
  have q0 : 0 < (u ^ 2 - c ^ 2) * (1 - c ^ 2 * u ^ 2) := by
    have := hu.1; have := hu.2
    exact mul_pos (by nlinarith) (by have : c * u < 1 := by nlinarith
                                     nlinarith [mul_pos h0 u0])
  have b1 : 0 < 1 - k ^ 2 := by nlinarith
  have b2 : 0 < 1 - k ^ 4 := by nlinarith [sq_nonneg k]
  have ec : c ^ 2 = 2 * k / (1 + k ^ 2) := by rw [eq_div_iff (by positivity)]; exact e
  have key : (mob k (u ^ 2) ^ 2 - k ^ 2) * (1 - k ^ 2 * mob k (u ^ 2) ^ 2) =
      ((1 - k ^ 4) * u / (1 - k * u ^ 2) ^ 2) ^ 2 * ((u ^ 2 - c ^ 2) * (1 - c ^ 2 * u ^ 2)) := by
    rw [ec]; unfold mob
    have := dn.ne'
    have h3 : 1 + k ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have b3 : 0 < (1 - k ^ 4) * u / (1 - k * u ^ 2) ^ 2 := by positivity
  rw [key, sqrt_mul (by positivity), sqrt_sq b3.le]
  have s0 := sqrt_pos.2 q0
  have b4 : 1 - k ^ 4 = (1 - k ^ 2) * (1 + k ^ 2) := by ring
  rw [b4]
  have := dn.ne'
  field_simp; ring

/-- `log ((u+√(u²-c²))/c)`, the primitive of `1/√(u²-c²)`. -/
noncomputable def slitA (c u : ℝ) : ℝ := log ((u + √(u ^ 2 - c ^ 2)) / c)

theorem slitA_hasDeriv (h0 : 0 < c) (hu : c < u) :
    HasDerivAt (slitA c) (1 / √(u ^ 2 - c ^ 2)) u := by
  have u0 : 0 < u := h0.trans hu
  have q0 : 0 < u ^ 2 - c ^ 2 := by nlinarith
  have s0 := sqrt_pos.2 q0
  have d := (((hasDerivAt_id u).add (((hasDerivAt_pow 2 u).sub_const (c ^ 2)).sqrt q0.ne')).div_const c).log
    (by simp only [id, Pi.add_apply]; positivity)
  convert d using 1
  simp only [id, Pi.add_apply]
  field_simp; ring

theorem slitA_self (h0 : 0 < c) : slitA c c = 0 := by simp [slitA, h0.ne']

theorem slitA_cont (h0 : 0 < c) : ContinuousOn (slitA c) (Icc c 1) := by
  have : Continuous fun u : ℝ => (u + √(u ^ 2 - c ^ 2)) / c := by fun_prop
  refine this.continuousOn.log fun u hu => ?_
  have := h0.trans_le hu.1
  positivity

/-- `slitF` lies between `slitA` and `slitA/√(1-c²)`. -/
theorem slitF_bounds (h0 : 0 < c) (h1 : c < 1) (hu : u ∈ Icc c 1) :
    slitA c u ≤ slitF c u ∧ √(1 - c ^ 2) * slitF c u ≤ slitA c u := by
  have c2 : 0 < 1 - c ^ 2 := by nlinarith
  have aux : ∀ x ∈ Ioo c 1, 0 < x ^ 2 - c ^ 2 ∧ 1 - c ^ 2 ≤ 1 - c ^ 2 * x ^ 2 ∧ 1 - c ^ 2 * x ^ 2 ≤ 1 := by
    intro x hx
    have x0 := h0.trans hx.1
    have x2 : x ^ 2 < 1 := by nlinarith [hx.2]
    exact ⟨by nlinarith [hx.1], by nlinarith [sq_nonneg c], by nlinarith [mul_pos h0 x0, sq_nonneg (c * x)]⟩
  constructor
  · have := le_on (f := fun x => slitF c x - slitA c x)
      (f' := fun x => 1 / √((x ^ 2 - c ^ 2) * (1 - c ^ 2 * x ^ 2)) - 1 / √(x ^ 2 - c ^ 2))
      ((slitF_cont h0 h1).sub (slitA_cont h0))
      (fun x hx => (slitF_hasDeriv h0 h1 hx.1 hx.2).sub (slitA_hasDeriv h0 hx.1))
      (fun x hx => by
        obtain ⟨q, p1, p2⟩ := aux x hx
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (sqrt_pos.2 (mul_pos q (by linarith)))
          (sqrt_le_sqrt (by nlinarith))) hu
    simp only [slitF_self, slitA_self h0, sub_self] at this; linarith
  · have := le_on (f := fun x => slitA c x - √(1 - c ^ 2) * slitF c x)
      (f' := fun x => 1 / √(x ^ 2 - c ^ 2) -
        √(1 - c ^ 2) * (1 / √((x ^ 2 - c ^ 2) * (1 - c ^ 2 * x ^ 2))))
      ((slitA_cont h0).sub (continuousOn_const.mul (slitF_cont h0 h1)))
      (fun x hx => (slitA_hasDeriv h0 hx.1).sub ((slitF_hasDeriv h0 h1 hx.1 hx.2).const_mul _))
      (fun x hx => by
        obtain ⟨q, p1, p2⟩ := aux x hx
        rw [sub_nonneg, mul_one_div, sqrt_mul q.le]
        have s1 := sqrt_pos.2 q
        have s2 : 0 < √(1 - c ^ 2 * x ^ 2) := sqrt_pos.2 (by linarith)
        rw [div_le_div_iff₀ (by positivity) s1, one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt p1) s1.le) hu
    simp only [slitF_self, slitA_self h0, sub_self, mul_zero] at this; linarith
end RheoOED
