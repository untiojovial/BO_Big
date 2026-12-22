import RheoOED.Relaxation

/-!
# Optimal times of a relaxation test: final statements (Theorem 13)
-/

open Finset MeasureTheory
namespace RheoOED

/-- Reading at time `t` of a material with a single rate `x`. -/
noncomputable def relax (X : Set ℝ) : Unit → X → ℝ → ℝ := fun _ x t => Real.exp (-(t * x))

/-- `4 (ε/M)^{1/n} sin²(jπ/2n)`: distance of the `j`-th optimal time to the latest one, `n = m+1`. -/
noncomputable def timeGap (M ε : ℝ) (m j : ℕ) : ℝ :=
  4 * (ε / M) ^ (1 / ((m : ℝ) + 1)) * Real.sin (j * Real.pi / (2 * ((m : ℝ) + 1))) ^ 2

theorem gap_eq (M ε : ℝ) (m j : ℕ) : 2 * (ε / M) ^ (1 / ((m : ℝ) + 1)) * (1 - Real.cos (j * Real.pi / ((m : ℝ) + 1))) = timeGap M ε m j := by
  have h : (j : ℝ) * Real.pi / ((m : ℝ) + 1) = 2 * (j * Real.pi / (2 * ((m : ℝ) + 1))) := by field_simp; ring
  unfold timeGap
  rw [h, Real.cos_two_mul, Real.cos_sq']; ring

/-- The conclusion of Theorem 13 for a set `X` of rates, a target `f`, latest time `τ` and `n = m+1`
readings: `p` is the best rule using `G(τ)` and its first `m` derivatives, `E` its error, `M` the
modulus of the moment and `κ` that of the last coefficient. The smallest ambiguity is
`2E + 2 n κ M (ε/M)^{1/n} (1+o(1))`, the times `τ - 4(ε/M)^{1/n} sin²(jπ/2n)` attain it, and the times of
every design that is optimal up to a small fraction of the excess are `τ - 4(ε/M)^{1/n} sin²(jπ/2n) + o(ε^{1/n})`. -/
def OptimalTimes (X : Set ℝ) (f : ℝ → ℝ) (τ η : ℝ) (m : ℕ) : Prop :=
  ∃ p E r σ κ, Cert X f (conf τ m) p E r σ ∧ 0 < κ ∧ 0 < |mom τ m r σ| ∧
    (∀ tol > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ t : Fin (m + 1) → ℝ, (∀ j, t j ∈ Set.Icc (τ - η) τ) →
        2 * E + 2 * (m + 1) * κ * |mom τ m r σ| * (ε / |mom τ m r σ|) ^ (1 / ((m : ℝ) + 1)) * (1 - tol) ≤
          ambiguity (fun x : X => f x) (relax X) t ε) ∧
      (∀ j : Fin (m + 1), τ - timeGap |mom τ m r σ| ε m j ∈ Set.Icc (τ - η) τ) ∧
      ambiguity (fun x : X => f x) (relax X) (fun j : Fin (m + 1) => τ - timeGap |mom τ m r σ| ε m j) ε ≤
        2 * E + 2 * (m + 1) * κ * |mom τ m r σ| * (ε / |mom τ m r σ|) ^ (1 / ((m : ℝ) + 1)) * (1 + tol)) ∧
    ∀ tol > 0, ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ t : Fin (m + 1) → ℝ, Antitone t → (∀ j, t j ∈ Set.Icc (τ - η) τ) →
        ambiguity (fun x : X => f x) (relax X) t ε ≤
          2 * E + 2 * (m + 1) * κ * |mom τ m r σ| * (ε / |mom τ m r σ|) ^ (1 / ((m : ℝ) + 1)) * (1 + θ) →
        ∀ j : Fin (m + 1), |t j - (τ - timeGap |mom τ m r σ| ε m j)| < tol * ε ^ (1 / ((m : ℝ) + 1))

theorem Target.law {X : Set ℝ} {f : ℝ → ℝ} {τ : ℝ} (T : Target X f τ) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) (hητ : η ≤ τ) (m : ℕ) :
    OptimalTimes X f τ η m := by
  classical
  haveI := isCompact_iff_compactSpace.mp T.compact
  obtain ⟨p, E, r, σ, C⟩ := T.cert (conf_le hτ m)
  obtain ⟨c₀, c, hc, hκ⟩ := conf_rule (X := X) hτ C.mem
  have N := T.nondegenerate hτ hη C hc
  have H := T.concentrates hτ hητ C
  have s1 := (T.sign m p E r σ C).2 (c m) hκ
  have s2 := T.mom_sign hτ C
  set M := mom τ m r σ with hM
  have mo : ∀ u, moment (kr X τ) (fun i => (⟨r i, C.inX i⟩ : X)) σ m u = M := by
    intro u
    unfold moment; rw [hM]; unfold mom
    have f0 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff f0, sum_mul]
    exact sum_congr rfl fun i _ => by rw [kr_pe]; ring
  have neg : c m * M < 0 := by
    have : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    have := mul_neg_of_pos_of_neg s1 s2
    have e : (-1) ^ m * c m * ((-1) ^ m * M) = ((-1) ^ m * (-1) ^ m) * (c m * M) := by ring
    rw [e, ‹((-1 : ℝ) ^ m) * (-1) ^ m = 1›, one_mul] at this; exact this
  have M0 : 0 < |M| := abs_pos.mpr fun e => by rw [e, mul_zero] at neg; exact lt_irrefl _ neg
  have κ0 : 0 < |c m| := abs_pos.mpr fun e => by rw [e, zero_mul] at neg; exact lt_irrefl _ neg
  have hAe : slopeA (kr X τ) (fun _ (l : Fin (m + 1)) => c l) (fun i => (⟨r i, C.inX i⟩ : X)) σ = |c m| * |M| := by
    unfold slopeA
    simp only [univ_unique, sum_singleton, mo, Fin.val_last]
    rw [← abs_mul, abs_of_neg neg]
  have hBe : noiseB (fun (_ : Unit) (l : Fin (m + 1)) => c l) = 2 * |c m| := by
    unfold noiseB; simp
  have hA : 0 < slopeA (kr X τ) (fun _ (l : Fin (m + 1)) => c l) (fun i => (⟨r i, C.inX i⟩ : X)) σ := by rw [hAe]; positivity
  have sc : ∀ ε, 0 < ε → lawScale (|c m| * |M|) (2 * |c m|) (m + 1) ε = 2 * (ε / |M|) ^ (1 / ((m : ℝ) + 1)) := by
    intro ε hε
    unfold lawScale
    have e : 2 ^ (m + 1 - 1) * (2 * |c m|) * ε / (|c m| * |M|) = 2 ^ (m + 1) * (ε / |M|) := by
      rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · rw [one_div]; exact Real.pow_rpow_inv_natCast (by norm_num) (Nat.succ_ne_zero m)
    · push_cast; rfl
  -- translation between times and offsets
  have am : ∀ (W : Fin (m + 1) → ℝ) ε, ambiguity (fun x : X => f x) (fun a x => kr X τ a x 0) W ε =
      ambiguity (fun x : X => f x) (relax X) (fun j => τ - W j) ε := by
    intro W ε
    have : ∀ a (x : X) w, kr X τ a x 0 w = relax X a x (τ - w) := fun a x w => by simp [kr, relax]
    simp only [ambiguity, confusable, this]
  refine ⟨p, E, r, σ, |c m|, C, κ0, M0, fun tol htol => ?_, fun tol htol => ?_⟩
  · obtain ⟨ε₀, e0, h⟩ := universal_value N H hA htol
    refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h ε hε hεε
    simp only [hAe, hBe, sc ε hε, gap_eq] at h1 h2 h3
    have ar : ∀ u, 2 * E + (m + 1) * (|c m| * |M|) * (2 * (ε / |M|) ^ (1 / ((m : ℝ) + 1))) * u =
        2 * E + 2 * (m + 1) * |c m| * |M| * (ε / |M|) ^ (1 / ((m : ℝ) + 1)) * u := fun u => by ring
    rw [am, ar] at h3
    refine ⟨fun t ht => ?_, fun j => ⟨by linarith [(h2 j).2], by linarith [(h2 j).1]⟩, h3⟩
    have := h1 (fun j => τ - t j) fun j => ⟨by show 0 ≤ τ - t j; linarith [(ht j).2], by show τ - t j ≤ η; linarith [(ht j).1]⟩
    rw [am, ar] at this
    simpa only [sub_sub_cancel] using this
  · have g0 : 0 < (1 / |M|) ^ (1 / ((m : ℝ) + 1)) := by positivity
    obtain ⟨θ, θ0, ε₀, e0, h⟩ := universal_design N H hA (τ := tol / (2 * (1 / |M|) ^ (1 / ((m : ℝ) + 1)))) (by positivity)
    refine ⟨θ, θ0, ε₀, e0, fun ε hε hεε t ht htI hc' j => ?_⟩
    have h' := h ε hε hεε
    simp only [hAe, hBe, sc ε hε, gap_eq] at h'
    have := h' (fun j => τ - t j) (fun i j hij => sub_le_sub_left (ht hij) τ)
      (fun j => ⟨by show 0 ≤ τ - t j; linarith [(htI j).2], by show τ - t j ≤ η; linarith [(htI j).1]⟩) (by
        rw [am]; simp only [sub_sub_cancel]
        exact hc'.trans (le_of_eq (by ring))) j
    have e1 : |t j - (τ - timeGap |M| ε m j)| = |τ - t j - timeGap |M| ε m j| := by
      rw [abs_sub_comm]; congr 1; ring
    rw [e1]
    refine this.trans_le (le_of_eq ?_)
    have e2 : (ε / |M|) ^ (1 / ((m : ℝ) + 1)) = ε ^ (1 / ((m : ℝ) + 1)) * (1 / |M|) ^ (1 / ((m : ℝ) + 1)) := by
      rw [← Real.mul_rpow hε.le (by positivity)]; congr 1; ring
    rw [e2]; field_simp; ring

/-- **Theorem 13, prediction.** Rates in `[a,b]`, `n = m+1` readings at times in `[τ-η, τ]`, target
`G(T) = ∫ e^{-Tx} dμ` with `T > τ`. -/
theorem prediction {a b T τ η : ℝ} (hab : a < b) (hτ : 0 < τ) (hT : τ < T) (hη : 0 < η) (hητ : η ≤ τ) (m : ℕ) :
    OptimalTimes (Set.Icc a b) (fun x => Real.exp (-(T * x))) τ η m :=
  (target_exp hab hτ hT).law hτ hη hητ m

/-- **Theorem 13, permanent part.** Rates `0` or in `[a,b]`, `a > 0`, target `μ({0})`. -/
theorem permanent_part {a b τ η : ℝ} (ha : 0 < a) (hab : a < b) (hτ : 0 < τ) (hη : 0 < η) (hητ : η ≤ τ) (m : ℕ) :
    OptimalTimes ({0} ∪ Set.Icc a b) (fun x => if x = 0 then 1 else 0) τ η m :=
  (target_ind ha hab hτ).law hτ hη hητ m

end RheoOED
