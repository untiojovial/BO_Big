import RheoOED.Count
import RheoOED.Limit
/-!
# The derivative of `h`, and the ambiguity of a finite set of frequencies
-/
open Real Finset
namespace RheoOED

variable {a b w : ℝ}

theorem arcosh_deriv {x : ℝ} (hx : 1 < x) : HasDerivAt arcosh (1 / √(x ^ 2 - 1)) x := by
  have p : 0 < x ^ 2 - 1 := by nlinarith
  have s := sqrt_pos.2 p
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).sub_const 1
  have h2 := ((hasDerivAt_id x).add (h1.sqrt p.ne')).log (by simp only [Pi.add_apply, id]; positivity)
  refine (h2.congr_deriv ?_)
  simp only [Pi.add_apply, id]
  have : x + √(x ^ 2 - 1) ≠ 0 := by positivity
  field_simp; ring

/-- `h' = -ab / (w √(a²+w²) √(b²+w²) tanh h)`. -/
theorem h_deriv (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    HasDerivAt (h a b) (-(a * b / (w * √(a ^ 2 + w ^ 2) * √(b ^ 2 + w ^ 2) * tanh (h a b w)))) w := by
  have hb := ha.trans hab
  have ba : 0 < b - a := by linarith
  have H0 := h_pos ha hab hw
  have e := cosh_arcosh (arg_ge_one ha hab hw)
  change cosh (h a b w) = _ at e
  have c1 : 1 < cosh (h a b w) := one_lt_cosh.2 H0.ne'
  have s0 : 0 < sinh (h a b w) := sinh_pos_iff.2 H0
  have d : ∀ c : ℝ, 0 < c → HasDerivAt (fun x : ℝ => √(c ^ 2 + x ^ 2)) (w / √(c ^ 2 + w ^ 2)) w := fun c hc => by
    have h1 : HasDerivAt (fun x : ℝ => c ^ 2 + x ^ 2) (2 * w) w := by simpa using (hasDerivAt_pow 2 w).const_add (c ^ 2)
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    field_simp; ring
  have X2 := sq_sqrt (show 0 ≤ a ^ 2 + w ^ 2 by positivity)
  have Y2 := sq_sqrt (show 0 ≤ b ^ 2 + w ^ 2 by positivity)
  have X0 : 0 < √(a ^ 2 + w ^ 2) := by positivity
  have Y0 : 0 < √(b ^ 2 + w ^ 2) := by positivity
  have hn := (((d b hb).const_mul a).add ((d a ha).const_mul b)).div ((hasDerivAt_id w).const_mul (b - a))
    (by simp only [id]; positivity)
  have hc : HasDerivAt arcosh (1 / sinh (h a b w))
      ((a * √(b ^ 2 + w ^ 2) + b * √(a ^ 2 + w ^ 2)) / ((b - a) * w)) := by
    have := arcosh_deriv (x := cosh (h a b w)) c1
    rw [← sinh_sq, sqrt_sq s0.le] at this
    rwa [← e]
  have t := HasDerivAt.comp w hc hn
  refine (t.congr_deriv ?_)
  simp only [id, Pi.add_apply]
  rw [tanh_eq_sinh_div_cosh, e]
  generalize √(a ^ 2 + w ^ 2) = X at *
  generalize √(b ^ 2 + w ^ 2) = Y at *
  generalize sinh (h a b w) = s at *
  have N0 : 0 < a * Y + b * X := by positivity
  have k : (a * (w / Y) + b * (w / X)) * w - (a * Y + b * X) = -(a * b * (a * Y + b * X) / (X * Y)) := by
    rw [← neg_div, eq_div_iff (by positivity)]
    linear_combination a * X * w * div_mul_cancel₀ w Y0.ne' + b * Y * w * div_mul_cancel₀ w X0.ne' - a * X * Y2 - b * Y * X2
  have n : (a * (w / Y) + b * (w / X)) * ((b - a) * w) - (a * Y + b * X) * ((b - a) * 1) =
      (b - a) * -(a * b * (a * Y + b * X) / (X * Y)) := by linear_combination (b - a) * k
  rw [n]; field_simp; ring

theorem h_deriv_neg (ha : 0 < a) (hab : a < b) (hw : 0 < w) : deriv (h a b) w < 0 := by
  rw [(h_deriv ha hab hw).deriv]
  have := h_pos ha hab hw
  have : 0 < tanh (h a b w) := by rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.2 this) (cosh_pos _)
  have := ha.trans hab
  have : 0 < a * b / (w * √(a ^ 2 + w ^ 2) * √(b ^ 2 + w ^ 2) * tanh (h a b w)) := by positivity
  linarith

theorem h_strictAnti (ha : 0 < a) (hab : a < b) : StrictAntiOn (h a b) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (h_deriv ha hab hx).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ioi] at hx; exact h_deriv_neg ha hab hx

/-- The noise-free ambiguity of a finite set of frequencies. -/
theorem Delta_finset (ha : 0 < a) (hab : a < b) (W : Finset ℝ) (hW : ∀ x ∈ W, 0 < x) :
    Delta a b W 0 = 1 / cosh (∑ x ∈ W, h a b x) ^ 2 := by
  let ω : Fin #W → ℝ := fun i => (W.equivFin.symm i : ℝ)
  have hωm : ∀ i, ω i ∈ W := fun i => (W.equivFin.symm i).2
  have inj : Function.Injective ω := fun i j hij => W.equivFin.symm.injective (Subtype.ext hij)
  have rg : Set.range ω = W := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact hωm i
    · intro hx; exact ⟨W.equivFin ⟨x, hx⟩, by simp [ω]⟩
  have m := (closed_form ha hab ω (fun j => hW _ (hωm j)) inj).csSup_eq
  rw [← ambiguityOn_range, rg] at m
  have e : ∑ j, h a b (ω j) = ∑ x ∈ W, h a b x := by
    rw [← sum_coe_sort W, ← Equiv.sum_comp W.equivFin.symm]
  rw [← e]; exact m

theorem Delta_range_inj {n : ℕ} (ha : 0 < a) (hab : a < b) {ω : Fin n → ℝ} (hω : ∀ j, 0 < ω j) (inj : Function.Injective ω) :
    Delta a b (Set.range ω) 0 = 1 / cosh (∑ j, h a b (ω j)) ^ 2 := by
  have := (closed_form ha hab ω hω inj).csSup_eq
  rwa [← ambiguityOn_range] at this

/-- One frequency away from `w` is worse, whatever the others are. -/
theorem Delta_away {n : ℕ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) {ρ : ℝ} (hρ : 0 < ρ) {ω : Fin (n + 1) → ℝ}
    (hω : ∀ j, w ≤ ω j) (i : Fin (n + 1)) (hi : w + ρ ≤ ω i) :
    1 / cosh (n * h a b w + h a b (w + ρ)) ^ 2 ≤ Delta a b (Set.range ω) 0 := by
  classical
  have p : ∀ j, 0 < ω j := fun j => hw.trans_le (hω j)
  have e : Set.range ω = ((univ.image ω : Finset ℝ) : Set ℝ) := by simp
  rw [e, Delta_finset ha hab _ (by simpa using p)]
  have n0 : ∀ x ∈ univ.image ω, 0 ≤ h a b x := fun x hx => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx; exact (h_pos ha hab (p j)).le
  have s1 : ∑ x ∈ univ.image ω, h a b x ≤ ∑ j, h a b (ω j) :=
    sum_image_le_of_nonneg fun x hx => n0 x hx
  have s2 : ∑ j, h a b (ω j) ≤ n * h a b w + h a b (w + ρ) := by
    rw [← add_sum_erase _ _ (mem_univ i), add_comm]
    refine add_le_add ((sum_le_card_nsmul _ _ (h a b w) fun j _ => h_anti ha hab hw (hω j)).trans (by simp)) ?_
    exact h_anti ha hab (by linarith) hi
  have s0 := sum_nonneg n0
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (cosh_pos _).le ?_ 2)
  rw [cosh_le_cosh, abs_of_nonneg s0, abs_of_nonneg (s0.trans (s1.trans s2))]; exact s1.trans s2
end RheoOED
