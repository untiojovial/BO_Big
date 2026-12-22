import RheoOED.FreqNondeg
import RheoOED.FreqAmbiguity
/-!
# The constant `A` of the small-noise law

It is found by comparing the universal law without noise with the closed form `sech²(Σ h(ω_j))`.
-/
open Finset Filter Topology
namespace RheoOED

variable {a b w : ℝ}

/-- The price of separating the frequencies: `A = 2 d_n tanh(n h(w)) |h'(w)|`. -/
noncomputable def freqA (a b w : ℝ) (n : ℕ) : ℝ :=
  2 * (1 / Real.cosh (n * h a b w) ^ 2) * Real.tanh (n * h a b w) * |deriv (h a b) w|

theorem freqA_pos (ha : 0 < a) (hab : a < b) (hw : 0 < w) {n : ℕ} (hn : 0 < n) : 0 < freqA a b w n := by
  have h1 := h_pos ha hab hw
  have h2 := abs_pos.2 (h_deriv_neg ha hab hw).ne
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.cosh_pos (n * h a b w)
  have : 0 < Real.tanh (n * h a b w) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (by positivity)) this
  unfold freqA; positivity

theorem slope_le {g : ℝ → ℝ} {D U s₁ : ℝ} (hg : HasDerivAt g D 0) (h1 : 0 < s₁) (H : ∀ s, 0 < s → s ≤ s₁ → g s ≤ g 0 + s * U) :
    D ≤ U := by
  refine le_of_tendsto hg.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT h1] with s hs
  have := H s hs.1 hs.2
  rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hs.1]; linarith

theorem le_slope {g : ℝ → ℝ} {D U s₁ : ℝ} (hg : HasDerivAt g D 0) (h1 : 0 < s₁) (H : ∀ s, 0 < s → s ≤ s₁ → g 0 + s * U ≤ g s) :
    U ≤ D := by
  have := slope_le (U := -U) hg.neg h1 fun s h0 hs => by
    have := H s h0 hs; show -g s ≤ -g 0 + s * -U; linarith
  linarith

/-- First-order change of the noise-free ambiguity when the frequencies separate. -/
theorem closed_deriv (ha : 0 < a) (hab : a < b) (hw : 0 < w) {n : ℕ} (y : Fin n → ℝ) :
    HasDerivAt (fun s => 1 / Real.cosh (∑ j, h a b (w + s * y j)) ^ 2) (freqA a b w n * ∑ j, y j) 0 := by
  have hd := h_deriv ha hab hw
  have dn := h_deriv_neg ha hab hw
  have e := hd.deriv
  rw [← e] at hd
  have h1 : HasDerivAt (fun s => ∑ j, h a b (w + s * y j)) (∑ j, deriv (h a b) w * y j) 0 := by
    refine HasDerivAt.sum fun j _ => ?_
    have i : HasDerivAt (fun s : ℝ => w + s * y j) (y j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y j)).const_add w
    have o : HasDerivAt (h a b) (deriv (h a b) w) (w + 0 * y j) := by simpa using hd
    exact HasDerivAt.comp (0 : ℝ) (h₂ := h a b) (h := fun s => w + s * y j) o i
  have h2 := (h1.cosh.pow 2).inv (pow_ne_zero 2 (Real.cosh_pos _).ne')
  have e0 : ∑ j, h a b (w + 0 * y j) = n * h a b w := by simp
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
  rw [e0, ← mul_sum]
  unfold freqA
  rw [abs_of_neg dn, Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos (n * h a b w)).ne'
  field_simp; ring

theorem freq_slope (ha : 0 < a) (hab : a < b) (hw : 0 < w) {m : ℕ} {η c₀ : ℝ} {c : Bool → Fin (m + 1) → ℝ}
    {r : Fin (2 * (m + 1) + 2) → rates a b} {σ : Fin (2 * (m + 1) + 2) → ℝ}
    (N : Nondegenerate η (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2)) (fun x : rates a b => ind x) (kg a b w) c₀ c r σ) :
    slopeA (kg a b w) c r σ = freqA a b w (m + 1) := by
  haveI := isCompact_iff_compactSpace.mp (target_ind ha hab one_pos).compact
  obtain ⟨y, hy⟩ : ∃ y : Fin (m + 1) → ℝ, y = fun j => (j.val : ℝ) + 1 := ⟨_, rfl⟩
  have ym : StrictMono y := fun i j hij => by
    rw [hy]; have : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simpa using this
  have y0 : ∀ j, 0 < y j := fun j => by rw [hy]; positivity
  have y1 : ∀ j, y j ≤ m + 1 := fun j => by
    rw [hy]; have : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    simpa using this
  have Y0 : 0 < ∑ j, y j := sum_pos (fun j _ => y0 j) univ_nonempty
  have gd := closed_deriv ha hab hw y
  have g0 : 1 / Real.cosh (∑ j, h a b (w + 0 * y j)) ^ 2 = 2 * (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2)) := by
    have : ∑ j, h a b (w + 0 * y j) = (m + 1 : ℕ) * h a b w := by simp
    rw [this]; have := (Real.cosh_pos ((m + 1 : ℕ) * h a b w)).ne'; field_simp
  have am : ∀ s, 0 < s → ambiguity (fun x : rates a b => ind x) (fun s x => kg a b w s x 0) (fun j => s * y j) 0 =
      1 / Real.cosh (∑ j, h a b (w + s * y j)) ^ 2 := fun s hs => by
    have p : ∀ j, 0 < s * y j := fun j => mul_pos hs (y0 j)
    rw [ambiguity_eq hw fun j => (p j).le]
    refine Delta_range_inj ha hab (fun j => by have := p j; positivity) fun i j hij => ym.injective ?_
    exact mul_left_cancel₀ hs.ne' (add_left_cancel hij)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => 1 / Real.cosh (∑ j, h a b (w + s * y j)) ^ 2 := ⟨_, rfl⟩
  have am' : ∀ s, 0 < s → ambiguity (fun x : rates a b => ind x) (fun s x => kg a b w s x 0) (fun j => s * y j) 0 = g s :=
    fun s hs => by rw [am s hs, hg]
  have g0' : g 0 = 2 * (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b w) ^ 2)) := by rw [hg, ← g0]
  rw [← hg] at gd
  -- from the upper bound
  have u : freqA a b w (m + 1) ≤ slopeA (kg a b w) c r σ := by
    refine le_of_mul_le_mul_right (le_of_forall_pos_le_add fun θ hθ => ?_) Y0
    obtain ⟨s₁, s0, H⟩ := upper_law N ym (fun j => (y0 j).le) (le_refl (0 : ℝ)) hθ
    refine slope_le gd s0 fun s h0 hs => ?_
    have := H s h0 hs
    rw [zero_mul, zero_mul, mul_zero, add_zero, am' s h0] at this
    rw [g0']; exact this
  have A0 : 0 < slopeA (kg a b w) c r σ := (freqA_pos ha hab hw (Nat.succ_pos m)).trans_le u
  -- from the lower bound
  refine le_antisymm (le_of_mul_le_mul_right (le_of_forall_pos_le_add fun δ hδ => ?_) Y0) u
  have P := mul_pos A0 Y0
  obtain ⟨ρ, ρ0, -, H⟩ := lower_law N A0 (θ := δ / (slopeA (kg a b w) c r σ * ∑ j, y j)) (by positivity)
  have key : (1 - δ / (slopeA (kg a b w) c r σ * ∑ j, y j)) * (slopeA (kg a b w) c r σ * ∑ j, y j) ≤
      freqA a b w (m + 1) * ∑ j, y j := by
    refine le_slope gd (s₁ := ρ / (m + 1)) (by positivity) fun s h0 hs => ?_
    rw [le_div_iff₀ (by positivity)] at hs
    have := H (fun j => s * y j) (fun i j hij => mul_lt_mul_of_pos_left (ym hij) h0)
      (fun j => ⟨(mul_pos h0 (y0 j)).le, (mul_le_mul_of_nonneg_left (y1 j) h0.le).trans hs⟩) 0 le_rfl
    rw [zero_mul, min_eq_left (by positivity), mul_zero, add_zero, am' s h0, ← g0', ← mul_sum] at this
    refine le_trans (le_of_eq ?_) this; ring
  rw [sub_mul, one_mul, div_mul_cancel₀ _ P.ne'] at key
  linarith
end RheoOED
