import RheoOED.Ambiguity
/-!
# The ambiguity of a set of frequencies, and Theorem 13 (iii)
-/
open MeasureTheory Finset
namespace RheoOED

/-- Differences of permanent fraction between two materials whose readings at every frequency of `W`
differ by at most `2ε`. -/
def ambiguityOn (a b : ℝ) (W : Set ℝ) (ε : ℝ) : Set ℝ :=
  {d | ∃ μ ν : Measure ℝ, IsMaterial a b μ ∧ IsMaterial a b ν ∧
    (∀ x ∈ W, |storageModulus μ x - storageModulus ν x| ≤ 2 * ε ∧
          |lossModulus μ x - lossModulus ν x| ≤ 2 * ε) ∧
    d = permanent μ - permanent ν}

/-- The ambiguity `Δ_ε(W)`. -/
noncomputable def Delta (a b : ℝ) (W : Set ℝ) (ε : ℝ) : ℝ := sSup (ambiguityOn a b W ε)

variable {a b ε : ℝ} {W : Set ℝ}

theorem ambiguityOn_bdd (a b : ℝ) (W : Set ℝ) (ε : ℝ) : BddAbove (ambiguityOn a b W ε) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨μ, ν, ⟨h1, -⟩, -, -, rfl⟩
  have := permanent_nonneg ν
  have : permanent μ ≤ 1 := by
    unfold permanent; exact measureReal_le_one
  linarith

theorem le_Delta {d : ℝ} (h : d ∈ ambiguityOn a b W ε) : d ≤ Delta a b W ε :=
  le_csSup (ambiguityOn_bdd a b W ε) h

theorem zero_mem (hab : a ≤ b) (hε : 0 ≤ ε) : (0 : ℝ) ∈ ambiguityOn a b W ε := by
  have m : IsMaterial a b (Measure.dirac a) := ⟨inferInstance, by
    rw [ae_dirac_iff]
    · exact Or.inr ⟨le_rfl, hab⟩
    · exact (measurableSet_singleton 0).union measurableSet_Icc⟩
  refine ⟨_, _, m, m, fun x _ => ?_, by rw [sub_self]⟩
  rw [sub_self, sub_self, abs_zero]; constructor <;> positivity

theorem Delta_le {C : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε) (h : ∀ d ∈ ambiguityOn a b W ε, d ≤ C) :
    Delta a b W ε ≤ C := csSup_le ⟨0, zero_mem hab hε⟩ h

theorem ambiguityOn_mono {W' : Set ℝ} {ε' : ℝ} (hW : W ⊆ W') (hε : ε' ≤ ε) :
    ambiguityOn a b W' ε' ⊆ ambiguityOn a b W ε := by
  rintro _ ⟨μ, ν, h1, h2, h3, rfl⟩
  exact ⟨μ, ν, h1, h2, fun x hx => ⟨(h3 x (hW hx)).1.trans (by linarith),
    (h3 x (hW hx)).2.trans (by linarith)⟩, rfl⟩

theorem Delta_mono {W' : Set ℝ} (hab : a ≤ b) (hε : 0 ≤ ε) (hW : W ⊆ W') :
    Delta a b W' ε ≤ Delta a b W ε :=
  Delta_le hab hε fun _ hd => le_Delta (ambiguityOn_mono hW le_rfl hd)

theorem ambiguityOn_range {n : ℕ} (ω : Fin n → ℝ) :
    ambiguityOn a b (Set.range ω) ε = ambiguitySet a b ω ε := by
  simp only [ambiguityOn, ambiguitySet, Set.forall_mem_range]

theorem arcosh_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : arcosh x ≤ arcosh y := by
  have h2 := Real.sqrt_nonneg (x ^ 2 - 1)
  refine Real.log_le_log (by linarith) (add_le_add hxy (Real.sqrt_le_sqrt ?_))
  nlinarith

/-- `h` decreases with the frequency. -/
theorem h_anti {w x : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) (hx : w ≤ x) : h a b x ≤ h a b w := by
  have x0 := hw.trans_le hx
  have ba : 0 < b - a := by linarith
  have hb := ha.trans hab
  refine arcosh_mono (arg_ge_one ha hab x0) ?_
  have key : ∀ c : ℝ, √(c ^ 2 + x ^ 2) * w ≤ √(c ^ 2 + w ^ 2) * x := fun c => by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hx 2) (sq_nonneg c)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 := mul_le_mul_of_nonneg_left (key b) (mul_pos ha ba).le
  have k2 := mul_le_mul_of_nonneg_left (key a) (mul_pos hb ba).le
  nlinarith

/-- `Δ_ε(W) ≥ e^{-2nh(w)}` for `n` frequencies above `w`. -/
theorem count_lower {w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) (W : Finset ℝ) (hW : ∀ x ∈ W, w ≤ x)
    (hε : 0 ≤ ε) : Real.exp (-(2 * (#W * h a b w))) ≤ Delta a b W ε := by
  let ω : Fin #W → ℝ := fun i => (W.equivFin.symm i : ℝ)
  have hωm : ∀ i, ω i ∈ W := fun i => (W.equivFin.symm i).2
  have inj : Function.Injective ω := fun i j hij => W.equivFin.symm.injective (Subtype.ext hij)
  have rg : Set.range ω = W := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact hωm i
    · intro hx; exact ⟨W.equivFin ⟨x, hx⟩, by simp [ω]⟩
  have m := (closed_form ha hab ω (fun j => hw.trans_le (hW _ (hωm j))) inj).1
  rw [← ambiguityOn_range, rg] at m
  refine le_trans ?_ (le_Delta (ambiguityOn_mono subset_rfl hε m))
  set H := ∑ j, h a b (ω j)
  have h0 : 0 ≤ H := sum_nonneg fun j _ => arcosh_nonneg (arg_ge_one ha hab (hw.trans_le (hW _ (hωm j))))
  have h1 : H ≤ #W * h a b w := by
    calc H ≤ ∑ _j : Fin #W, h a b w := sum_le_sum fun j _ => h_anti ha hab hw (hW _ (hωm j))
      _ = _ := by simp
  have h2 : Real.cosh H ≤ Real.exp H := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -H ≤ H by linarith)
    linarith
  have h3 := Real.cosh_pos H
  calc Real.exp (-(2 * (#W * h a b w))) ≤ Real.exp (-(2 * H)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / Real.exp H ^ 2 := by
        rw [Real.exp_neg, one_div, ← Real.exp_nat_mul]; norm_num
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h3.le h2 2)
end RheoOED
