import RheoOED.EqualGaps
import RheoOED.SmallNoise
/-!
# Corollary 7: equal gaps
-/
open Finset
namespace RheoOED

variable {a b wm wM : ℝ}

/-- The excess of the optimal design over `d_n`, to first order. -/
noncomputable def lawExcess (a b wm : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  n * freqA a b wm n ^ (1 - 1 / (n : ℝ)) * (2 ^ (n - 1) * freqB a b wm n * ε) ^ (1 / (n : ℝ))

theorem lawValue_eq (a b wm : ℝ) (n : ℕ) (ε t : ℝ) :
    lawValue a b wm n ε t = 1 / Real.cosh (n * h a b wm) ^ 2 + lawExcess a b wm n ε * (1 + t) := rfl

/-- **Corollary 7.** For small noise, every design `u, u + d, …, u + (n-1) d` in the band has excess over `d_n` at least
`R_n (1 - tol)` times that of Theorem 6, and some design `wm, wm + d, …` has at most `R_n (1 + tol)` times it, where
`R_n = (n/2) (2/n!)^{1/n}`. -/
theorem equal_gaps (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n) {tol : ℝ} (ht : 0 < tol) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ u d : ℝ, 0 < d → (∀ j : Fin n, u + j.val * d ∈ Set.Icc wm wM) →
        1 / Real.cosh (n * h a b wm) ^ 2 + equalRatio n * lawExcess a b wm n ε * (1 - tol) ≤
          Delta a b (Set.range fun j : Fin n => u + j.val * d) ε) ∧
      ∃ d : ℝ, 0 < d ∧ (∀ j : Fin n, wm + j.val * d ∈ Set.Icc wm wM) ∧
        Delta a b (Set.range fun j : Fin n => wm + j.val * d) ε ≤
          1 / Real.cosh (n * h a b wm) ^ 2 + equalRatio n * lawExcess a b wm n ε * (1 + tol) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one]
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
  obtain ⟨ε₀, e0, U⟩ := equal_gaps_law N H hA ht
  refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
  have ex : (m + 1) * freqA a b wm (m + 1) * lawScale (freqA a b wm (m + 1)) (freqB a b wm (m + 1)) (m + 1) ε =
      lawExcess a b wm (m + 1) ε := by
    unfold lawExcess
    rw [mul_assoc ((m : ℝ) + 1), scale_value A0 B0 hε, Nat.cast_add_one]; ring
  obtain ⟨h1, d, d0, h2, h3⟩ := U ε hε hεε
  rw [sA, nB, ex, E2, mul_comm (lawExcess _ _ _ _ _)] at h1 h3
  refine ⟨fun u d hd hW => ?_, d, d0, fun j => ?_, ?_⟩
  · have e : (fun j : Fin (m + 1) => u - wm + j.val * d) = fun j => (u + j.val * d) - wm := by funext j; ring
    have := h1 (u - wm) d hd fun j => ⟨by linarith [(hW j).1], by linarith [(hW j).2]⟩
    rw [e, ambiguity_eq hw fun j => sub_nonneg.2 (hW j).1] at this
    simpa only [add_sub_cancel] using this
  · have := h2 j; rw [zero_add] at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [ambiguity_eq hw fun j => (h2 j).1] at h3
    simpa only [zero_add] using h3
end RheoOED
