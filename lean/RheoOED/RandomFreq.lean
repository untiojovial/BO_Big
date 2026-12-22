import RheoOED.RandomDesign
import RheoOED.SmallNoise
import RheoOED.Repetitions
/-!
# Corollary 8: random errors and repetitions

Each reading has independent errors of variance `ς²` in both components and a fraction `p_j` of the `N` readings is taken
at `ω_j`. By `rule_error`, bias plus `z` standard errors is `randomWidth` with `ε = z ς / √N`. Its least value, over
rules, frequencies and fractions, follows Theorem 6 with `B = 2|Γ| = freqC`.
-/
open Finset
namespace RheoOED

variable {a b wm wM : ℝ}

/-- The rule `c + Σ (α_j G'(ω_j) + β_j G''(ω_j))` estimates the permanent fraction with bias at most `e`. -/
def IsFreqRule {n : ℕ} (a b : ℝ) (ω : Fin n → ℝ) (c : ℝ) (α β : Fin n → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ rates a b, |ind r - comb ω c α β r| ≤ e

/-- Bias plus `z` standard errors, `ε = z ς / √N`. -/
noncomputable def randomWidth {n : ℕ} (α β p : Fin n → ℝ) (e ε : ℝ) : ℝ := e + ε * √(∑ j, (α j ^ 2 + β j ^ 2) / p j)

/-- The frequencies of the law for random errors. -/
noncomputable def randomFreq (a b wm : ℝ) (n : ℕ) (ε : ℝ) (j : Fin n) : ℝ :=
  wm + 2 * lawScale (freqA a b wm n) (freqC a b wm n) n ε * Real.sin (j * Real.pi / (2 * n)) ^ 2

/-- Twice the least width to first order. -/
noncomputable def randomValue (a b wm : ℝ) (n : ℕ) (ε t : ℝ) : ℝ :=
  1 / Real.cosh (n * h a b wm) ^ 2 +
    n * freqA a b wm n ^ (1 - 1 / (n : ℝ)) * (2 ^ (n - 1) * freqC a b wm n * ε) ^ (1 / (n : ℝ)) * (1 + t)

theorem randomFreq_eq (a b wm : ℝ) (m : ℕ) (ε : ℝ) (j : Fin (m + 1)) : randomFreq a b wm (m + 1) ε j =
    wm + lawScale (freqA a b wm (m + 1)) (freqC a b wm (m + 1)) (m + 1) ε * (1 - Real.cos (j * Real.pi / (m + 1))) := by
  unfold randomFreq
  rw [show (j : ℝ) * Real.pi / (m + 1) = 2 * (j * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) by push_cast; field_simp; ring,
    Real.cos_two_mul, Real.cos_sq']
  ring

theorem freqRule_iff (hw : 0 < wm) {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ j, wm ≤ ω j) {c e : ℝ} (g : Bool → Fin n → ℝ) :
    IsRule (fun x : rates a b => ind x) (kg a b wm) (fun j => ω j - wm) c g e ↔ IsFreqRule a b ω c (g false) (g true) e := by
  have key : ∀ x : rates a b, c + ∑ s, ∑ j, g s j * kg a b wm s x 0 (ω j - wm) = comb ω c (g false) (g true) x := fun x => by
    unfold comb
    rw [Fintype.sum_bool, add_comm (∑ j, g true j * _), ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨k1, k2⟩ := kc_zero x (hw.trans_le (hω j))
    simp only [kg, if_true, Bool.false_eq_true, if_false, add_sub_cancel, k1, k2]
  constructor
  · intro H r hr; have := H ⟨r, hr⟩; rwa [key ⟨r, hr⟩] at this
  · intro H x; rw [key]; exact H x x.2

theorem width_eq {n : ℕ} (g : Bool → Fin n → ℝ) (p : Fin n → ℝ) (e ε : ℝ) :
    halfWidth g p e ε = randomWidth (g false) (g true) p e ε := by
  unfold halfWidth randomWidth
  simp only [Fintype.sum_bool, add_comm (g true _ ^ 2)]

open MeasureTheory ProbabilityTheory in
/-- `randomWidth` is bias plus `z` standard errors: the frequency `ω_j` is measured `N_j` times, `M = Σ N_j`, and the errors
`Z` of all readings of `G'` (`false`) and `G''` (`true`) are pairwise independent with variance `ς²`. -/
theorem randomWidth_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Fin n → ℕ}
    (hN : ∀ j, 0 < N j) {Z : (Σ _ : Bool, Σ j : Fin n, Fin (N j)) → Ω → ℝ} (h2 : ∀ i, MemLp (Z i) 2 P)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) P) {ς : ℝ} (hς : 0 ≤ ς) (hv : ∀ i, variance (Z i) P = ς ^ 2)
    (α β : Fin n → ℝ) (e z : ℝ) {M : ℕ} (hM : 0 < M) :
    e + z * √(variance (fun o => ∑ j, (α j * ((∑ i, Z ⟨false, j, i⟩ o) / N j) + β j * ((∑ i, Z ⟨true, j, i⟩ o) / N j))) P) =
      randomWidth α β (fun j => (N j : ℝ) / M) e (z * ς / √M) := by
  have := rule_error hN h2 hi hς hv (fun s => if s then β else α) hM z
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  unfold randomWidth
  simp only [sum_add_distrib, add_comm (α _ ^ 2)]
  rw [← this]; simp only [add_comm (∑ j, α j * _)]

/-- All the ingredients at once. -/
theorem random_law (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) (m : ℕ) : 0 < freqC a b wm (m + 1) ∧
    (∀ tol > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ ω p : Fin (m + 1) → ℝ, (∀ j, ω j ∈ Set.Icc wm wM) → (∀ j, 0 < p j) → ∑ j, p j = 1 → ∀ c α β e,
        IsFreqRule a b ω c α β e → randomValue a b wm (m + 1) ε (-tol) ≤ 2 * randomWidth α β p e ε) ∧
      (∀ j, randomFreq a b wm (m + 1) ε j ∈ Set.Icc wm wM) ∧
      ∃ c α β e, IsFreqRule a b (randomFreq a b wm (m + 1) ε) c α β e ∧
        2 * randomWidth α β (optWeight (m + 1)) e ε ≤ randomValue a b wm (m + 1) ε tol) ∧
    ∀ tol > 0, ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ω p : Fin (m + 1) → ℝ, Monotone ω → (∀ j, ω j ∈ Set.Icc wm wM) →
      (∀ j, 0 < p j) → ∑ j, p j = 1 → ∀ c α β e, IsFreqRule a b ω c α β e →
      2 * randomWidth α β p e ε ≤ randomValue a b wm (m + 1) ε θ →
        ∀ j, |ω j - randomFreq a b wm (m + 1) ε j| <
          tol * lawScale (freqA a b wm (m + 1)) (freqC a b wm (m + 1)) (m + 1) ε ∧ |p j - optWeight (m + 1) j| < tol := by
  haveI := isCompact_iff_compactSpace.mp (target_ind ha hab one_pos).compact
  have η0 : 0 < wM - wm := by linarith
  obtain ⟨c₀, c, r, σ, N, -, nC⟩ := freq_nondegenerate ha hab hw m η0
  have H := freq_concentrates ha hab hw m (wM - wm)
  have sA := freq_slope ha hab hw N
  have A0 := freqA_pos ha hab hw (Nat.succ_pos m)
  have hA : 0 < slopeA (kg a b wm) c r σ := by rw [sA]; exact A0
  have nR : noiseR c = freqC a b wm (m + 1) := nC
  have C0 : 0 < freqC a b wm (m + 1) := by rw [← nR]; exact noiseR_pos hA
  have E2 : 2 * (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b wm) ^ 2)) = 1 / Real.cosh ((m + 1 : ℕ) * h a b wm) ^ 2 := by
    have := Real.cosh_pos ((m + 1 : ℕ) * h a b wm); field_simp
  have val : ∀ ε, 0 < ε → ∀ t, randomValue a b wm (m + 1) ε t = 2 * (1 / (2 * Real.cosh ((m + 1 : ℕ) * h a b wm) ^ 2)) +
      (m + 1) * freqA a b wm (m + 1) * lawScale (freqA a b wm (m + 1)) (freqC a b wm (m + 1)) (m + 1) ε * (1 + t) := by
    intro ε hε t
    unfold randomValue
    rw [E2, mul_assoc ((m : ℝ) + 1), scale_value A0 C0 hε, Nat.cast_add_one]; ring
  have rule : ∀ {ω : Fin (m + 1) → ℝ} {c α β e}, (∀ j, wm ≤ ω j) → IsFreqRule a b ω c α β e →
      IsRule (fun x : rates a b => ind x) (kg a b wm) (fun j => ω j - wm) c (fun s => if s then β else α) e :=
    fun hω hr => (freqRule_iff hw hω _).2 (by simpa using hr)
  refine ⟨C0, fun tol ht => ?_, fun tol ht => ?_⟩
  · obtain ⟨ε₀, e0, U⟩ := random_value N H hA ht
    refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := U ε hε hεε
    rw [sA, nR] at h1 h2 h3
    refine ⟨fun ω p hω hp p1 c α β e hr => ?_, fun j => ?_, ?_⟩
    · have := h1 (fun j => ω j - wm) (fun j => ⟨sub_nonneg.2 (hω j).1, sub_le_sub_right (hω j).2 wm⟩) p hp p1 c _ e
        (rule (fun j => (hω j).1) hr)
      rw [width_eq] at this
      rw [val ε hε, ← sub_eq_add_neg]; simpa using this
    · rw [randomFreq_eq]; have := h2 j; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · obtain ⟨c', g, e, hr, hc⟩ := h3
      refine ⟨c', g false, g true, e, (freqRule_iff hw (fun j => by rw [randomFreq_eq]; linarith [(h2 j).1]) g).1 ?_, ?_⟩
      · simp only [randomFreq_eq, add_sub_cancel_left]; exact hr
      · rw [val ε hε, ← width_eq]; exact hc
  · obtain ⟨θ, θ0, ε₀, e0, U⟩ := random_design N H hA ht
    refine ⟨θ, θ0, ε₀, e0, fun ε hε hεε ω p hm hω hp p1 c α β e hr hc j => ?_⟩
    have := U ε hε hεε
    rw [sA, nR] at this
    rw [val ε hε] at hc
    have := this (fun j => ω j - wm) (fun i j hij => sub_le_sub_right (hm hij) wm)
      (fun j => ⟨sub_nonneg.2 (hω j).1, sub_le_sub_right (hω j).2 wm⟩) p hp p1 c _ e (rule (fun j => (hω j).1) hr)
      (by rw [width_eq]; simpa using hc) j
    rw [randomFreq_eq, ← sub_sub]; exact this

/-- **Corollary 8, value.** For every `tol > 0` and all small `ε = z ς / √N > 0`: twice the width of any rule, for any `n`
frequencies in the band and any fractions, is at least `d_n + n A^{1-1/n} (2^{n-1} · 2|Γ| ε)^{1/n} (1 - tol)`; the frequencies
`randomFreq` with the fractions `optWeight` have a rule below the same expression with `1 + tol`. -/
theorem random_errors_value (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n) {tol : ℝ} (ht : 0 < tol) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ ω p : Fin n → ℝ, (∀ j, ω j ∈ Set.Icc wm wM) → (∀ j, 0 < p j) → ∑ j, p j = 1 → ∀ c α β e,
        IsFreqRule a b ω c α β e → randomValue a b wm n ε (-tol) ≤ 2 * randomWidth α β p e ε) ∧
      (∀ j, randomFreq a b wm n ε j ∈ Set.Icc wm wM) ∧
      ∃ c α β e, IsFreqRule a b (randomFreq a b wm n ε) c α β e ∧
        2 * randomWidth α β (optWeight n) e ε ≤ randomValue a b wm n ε tol := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (random_law ha hab hw hM m).2.1 tol ht

/-- **Corollary 8, designs.** For every `tol > 0` and all small `ε > 0`, every optimal choice of frequencies (in increasing
order), fractions and rule has frequencies within `tol ε^{1/n}` of `wm + 2 s_ε sin²(jπ/2n)` and fractions within `tol` of
`1/n` (`j = 0`) and `(2/n) cos²(jπ/2n)` (`j ≥ 1`). The same holds for the nearly optimal ones. -/
theorem random_errors_design (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n) {tol : ℝ} (ht : 0 < tol) :
    ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ω p : Fin n → ℝ, Monotone ω → (∀ j, ω j ∈ Set.Icc wm wM) →
      (∀ j, 0 < p j) → ∑ j, p j = 1 → ∀ c α β e, IsFreqRule a b ω c α β e →
      ((∀ ω' p' : Fin n → ℝ, (∀ j, ω' j ∈ Set.Icc wm wM) → (∀ j, 0 < p' j) → ∑ j, p' j = 1 → ∀ c' α' β' e',
          IsFreqRule a b ω' c' α' β' e' → randomWidth α β p e ε ≤ randomWidth α' β' p' e' ε) ∨
        2 * randomWidth α β p e ε ≤ randomValue a b wm n ε θ) →
      ∀ j, |ω j - randomFreq a b wm n ε j| < tol * ε ^ (1 / (n : ℝ)) ∧ |p j - optWeight n j| < tol := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C0, V, D⟩ := random_law ha hab hw hM m
  have A0 := freqA_pos ha hab hw (Nat.succ_pos m)
  obtain ⟨K, hK⟩ : ∃ K, K = (2 ^ (m + 1 - 1) * freqC a b wm (m + 1) / freqA a b wm (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨θ, θ0, ε₁, e1, D⟩ := D (min tol (tol / K)) (by positivity)
  obtain ⟨ε₂, e2, V⟩ := V θ θ0
  refine ⟨θ, θ0, min ε₁ ε₂, lt_min e1 e2, fun ε hε hεε ω p hm hω hp p1 c α β e hr hc j => ?_⟩
  obtain ⟨-, v2, c', α', β', e', v3, v4⟩ := V ε hε (hεε.trans (min_le_right _ _))
  obtain ⟨d1, d2⟩ := D ε hε (hεε.trans (min_le_left _ _)) ω p hm hω hp p1 c α β e hr (hc.elim (fun h => by
    have := h _ _ v2 (optWeight_pos (Nat.succ_pos m)) (optWeight_sum (Nat.succ_pos m)) c' α' β' e' v3
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans v4) id) j
  refine ⟨d1.trans_le ?_, d2.trans_le (min_le_left _ _)⟩
  have sc : lawScale (freqA a b wm (m + 1)) (freqC a b wm (m + 1)) (m + 1) ε = K * ε ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
    rw [hK, ← Real.mul_rpow (by positivity) hε.le]; unfold lawScale; congr 1; ring
  show min tol (tol / K) * lawScale (freqA a b wm (m + 1)) (freqC a b wm (m + 1)) (m + 1) ε ≤ _
  rw [sc]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ K0.ne']
end RheoOED
