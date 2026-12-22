import RheoOED.FreqSlope
/-!
# Theorem 6: optimal frequencies at small noise

`n` frequencies are chosen in `[wm, wM]`, `wm > 0`. As the noise `ε` tends to `0`, the least ambiguity is
`d_n + n A^{1-1/n} (2^{n-1} B ε)^{1/n} (1 + o(1))`, and every family of optimal designs satisfies
`ω_j = wm + 2 s_ε sin²(jπ/2n) + o(ε^{1/n})`, `j = 0, …, n-1`, with `s_ε = (2^{n-1} B ε / A)^{1/n}`.
Here `d_n = sech²(n h(wm))`; `A` is `freqA` and `B` is `freqB`.
-/
open Finset
namespace RheoOED

variable {a b wm wM : ℝ}

/-- The frequencies of the law. -/
noncomputable def freqDesign (a b wm : ℝ) (n : ℕ) (ε : ℝ) (j : Fin n) : ℝ :=
  wm + 2 * lawScale (freqA a b wm n) (freqB a b wm n) n ε * Real.sin (j * Real.pi / (2 * n)) ^ 2

/-- The least ambiguity to first order, with a relative change `t` of the excess over `d_n`. -/
noncomputable def lawValue (a b wm : ℝ) (n : ℕ) (ε t : ℝ) : ℝ :=
  1 / Real.cosh (n * h a b wm) ^ 2 +
    n * freqA a b wm n ^ (1 - 1 / (n : ℝ)) * (2 ^ (n - 1) * freqB a b wm n * ε) ^ (1 / (n : ℝ)) * (1 + t)

theorem scale_value {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (n : ℕ) :
    A * lawScale A B n ε = A ^ (1 - 1 / (n : ℝ)) * (2 ^ (n - 1) * B * ε) ^ (1 / (n : ℝ)) := by
  unfold lawScale
  rw [Real.div_rpow (by positivity) hA.le, Real.rpow_sub hA, Real.rpow_one]
  have : 0 < A ^ (1 / (n : ℝ)) := by positivity
  field_simp

theorem freqDesign_eq (a b wm : ℝ) (m : ℕ) (ε : ℝ) (j : Fin (m + 1)) : freqDesign a b wm (m + 1) ε j =
    wm + lawScale (freqA a b wm (m + 1)) (freqB a b wm (m + 1)) (m + 1) ε * (1 - Real.cos (j * Real.pi / (m + 1))) := by
  unfold freqDesign
  rw [show (j : ℝ) * Real.pi / (m + 1) = 2 * (j * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) by push_cast; field_simp; ring,
    Real.cos_two_mul, Real.cos_sq']
  ring

/-- All the ingredients at once. -/
theorem freq_law (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) (m : ℕ) : 0 < freqB a b wm (m + 1) ∧
    (∀ tol > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ ω : Fin (m + 1) → ℝ, (∀ j, ω j ∈ Set.Icc wm wM) → lawValue a b wm (m + 1) ε (-tol) ≤ Delta a b (Set.range ω) ε) ∧
      (∀ j, freqDesign a b wm (m + 1) ε j ∈ Set.Icc wm wM) ∧
      Delta a b (Set.range (freqDesign a b wm (m + 1) ε)) ε ≤ lawValue a b wm (m + 1) ε tol) ∧
    ∀ tol > 0, ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ω : Fin (m + 1) → ℝ, Monotone ω → (∀ j, ω j ∈ Set.Icc wm wM) →
      Delta a b (Set.range ω) ε ≤ lawValue a b wm (m + 1) ε θ →
        ∀ j, |ω j - freqDesign a b wm (m + 1) ε j| <
          tol * lawScale (freqA a b wm (m + 1)) (freqB a b wm (m + 1)) (m + 1) ε := by
  haveI := isCompact_iff_compactSpace.mp (target_ind ha hab one_pos).compact
  have η0 : 0 < wM - wm := by linarith
  obtain ⟨c₀, c, r, σ, N, nB, -⟩ := freq_nondegenerate ha hab hw m η0
  have H := freq_concentrates ha hab hw m (wM - wm)
  have sA := freq_slope ha hab hw N
  have A0 := freqA_pos ha hab hw (Nat.succ_pos m)
  have hA : 0 < slopeA (kg a b wm) c r σ := by rw [sA]; exact A0
  have B0 : 0 < freqB a b wm (m + 1) := by rw [← nB]; exact noiseB_pos hA
  have E2 : 2 * (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b wm) ^ 2)) = 1 / Real.cosh ((m + 1 : ℕ) * h a b wm) ^ 2 := by
    have := Real.cosh_pos ((m + 1 : ℕ) * h a b wm); field_simp
  have val : ∀ ε, 0 < ε → ∀ t, lawValue a b wm (m + 1) ε t = 2 * (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b wm) ^ 2)) +
      (m + 1) * freqA a b wm (m + 1) * lawScale (freqA a b wm (m + 1)) (freqB a b wm (m + 1)) (m + 1) ε * (1 + t) := by
    intro ε hε t
    unfold lawValue
    rw [E2, mul_assoc ((m : ℝ) + 1), scale_value A0 B0 hε, Nat.cast_add_one]; ring
  have amb : ∀ (ω : Fin (m + 1) → ℝ), (∀ j, wm ≤ ω j) → ∀ ε,
      ambiguity (fun x : rates a b => ind x) (fun s x => kg a b wm s x 0) (fun j => ω j - wm) ε = Delta a b (Set.range ω) ε := by
    intro ω hω ε
    rw [ambiguity_eq hw fun j => sub_nonneg.2 (hω j)]
    simp only [add_sub_cancel]
  refine ⟨B0, fun tol ht => ?_, fun tol ht => ?_⟩
  · obtain ⟨ε₀, e0, U⟩ := universal_value N H hA ht
    refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := U ε hε hεε
    rw [sA, nB] at h1 h2 h3
    refine ⟨fun ω hω => ?_, fun j => ?_, ?_⟩
    · have := h1 (fun j => ω j - wm) fun j => ⟨sub_nonneg.2 (hω j).1, sub_le_sub_right (hω j).2 wm⟩
      rw [amb ω fun j => (hω j).1] at this
      rw [val ε hε, ← sub_eq_add_neg]; exact this
    · rw [freqDesign_eq]; have := h2 j; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [val ε hε, ← amb _ fun j => by rw [freqDesign_eq]; linarith [(h2 j).1]]
      simp only [freqDesign_eq, add_sub_cancel_left]; exact h3
  · obtain ⟨θ, θ0, ε₀, e0, U⟩ := universal_design N H hA ht
    refine ⟨θ, θ0, ε₀, e0, fun ε hε hεε ω hm hω hc j => ?_⟩
    have := U ε hε hεε
    rw [sA, nB] at this
    rw [val ε hε, ← amb ω fun j => (hω j).1] at hc
    have := this (fun j => ω j - wm) (fun i j hij => sub_le_sub_right (hm hij) wm)
      (fun j => ⟨sub_nonneg.2 (hω j).1, sub_le_sub_right (hω j).2 wm⟩) hc j
    rw [freqDesign_eq, ← sub_sub]; exact this

/-- **Theorem 6, value.** For every `tol > 0` and all small `ε > 0`, no choice of `n` frequencies in `[wm, wM]` has
ambiguity below `d_n + n A^{1-1/n} (2^{n-1} B ε)^{1/n} (1 - tol)`, and the frequencies `freqDesign` lie in the
band and stay below the same expression with `1 + tol`. -/
theorem small_noise_value (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n) {tol : ℝ} (ht : 0 < tol) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ ω : Fin n → ℝ, (∀ j, ω j ∈ Set.Icc wm wM) → lawValue a b wm n ε (-tol) ≤ Delta a b (Set.range ω) ε) ∧
      (∀ j, freqDesign a b wm n ε j ∈ Set.Icc wm wM) ∧
      Delta a b (Set.range (freqDesign a b wm n ε)) ε ≤ lawValue a b wm n ε tol := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (freq_law ha hab hw hM m).2.1 tol ht

/-- **Theorem 6, designs.** For every `tol > 0` and all small `ε > 0`, every optimal choice of `n` frequencies in
`[wm, wM]`, listed in increasing order, is within `tol ε^{1/n}` of `wm + 2 s_ε sin²(jπ/2n)`. The same holds for the
nearly optimal ones, whose excess over `d_n` is within a factor `1 + θ` of the least one. -/
theorem small_noise_design (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n) {tol : ℝ} (ht : 0 < tol) :
    ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ω : Fin n → ℝ, Monotone ω → (∀ j, ω j ∈ Set.Icc wm wM) →
      ((∀ ω' : Fin n → ℝ, (∀ j, ω' j ∈ Set.Icc wm wM) → Delta a b (Set.range ω) ε ≤ Delta a b (Set.range ω') ε) ∨
        Delta a b (Set.range ω) ε ≤ lawValue a b wm n ε θ) →
      ∀ j, |ω j - freqDesign a b wm n ε j| < tol * ε ^ (1 / (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨B0, V, D⟩ := freq_law ha hab hw hM m
  have A0 := freqA_pos ha hab hw (Nat.succ_pos m)
  obtain ⟨K, hK⟩ : ∃ K, K = (2 ^ (m + 1 - 1) * freqB a b wm (m + 1) / freqA a b wm (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨θ, θ0, ε₁, e1, D⟩ := D (tol / K) (by positivity)
  obtain ⟨ε₂, e2, V⟩ := V θ θ0
  refine ⟨θ, θ0, min ε₁ ε₂, lt_min e1 e2, fun ε hε hεε ω hm hω hc j => ?_⟩
  obtain ⟨-, v2, v3⟩ := V ε hε (hεε.trans (min_le_right _ _))
  have := D ε hε (hεε.trans (min_le_left _ _)) ω hm hω (hc.elim (fun h => (h _ v2).trans v3) id) j
  refine this.trans_le (le_of_eq ?_)
  have : lawScale (freqA a b wm (m + 1)) (freqB a b wm (m + 1)) (m + 1) ε = K * ε ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
    rw [hK, ← Real.mul_rpow (by positivity) hε.le]; unfold lawScale; congr 1; ring
  show tol / K * lawScale (freqA a b wm (m + 1)) (freqB a b wm (m + 1)) (m + 1) ε = _
  rw [this, ← mul_assoc, div_mul_cancel₀ _ K0.ne']
end RheoOED
