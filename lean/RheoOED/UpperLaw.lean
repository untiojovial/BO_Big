import RheoOED.Confluent
import RheoOED.UpperTools

/-!
# Upper bound of the universal law

For the design `w_j = s y_j` with noise `ε = β s^n` we give an explicit rule whose worst-case error is
at most `2E + s (A Σ y_j + B β Σ_j Π_l |y_j-y_l|⁻¹ + o(1))`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory Polynomial Filter Topology
namespace RheoOED

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

/-- Coefficient `l` of the `j`-th Lagrange polynomial. -/
noncomputable def lag (y : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (l : ℕ) : ℝ := (Lagrange.basis univ y j).coeff l

theorem lag_pow {y : Fin (m + 1) → ℝ} (hy : Function.Injective y) {p : ℕ} (hp : p ≤ m) (l : ℕ) :
    ∑ j, lag y j l * y j ^ p = if l = p then 1 else 0 := by
  have h := Lagrange.eq_interpolate_of_eval_eq (s := univ) (v := y) (fun i => y i ^ p) (f := X ^ p)
    hy.injOn (by rw [degree_X_pow]; simp only [card_univ, Fintype.card_fin]; exact_mod_cast (by omega : p < m + 1)) fun i _ => by simp
  have := congrArg (fun q => q.coeff l) h
  simp only [coeff_X_pow, Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul] at this
  rw [this]; exact sum_congr rfl fun j _ => mul_comm _ _

theorem lag_last (y : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : lag y j m = ∏ l ∈ univ.erase j, (y j - y l)⁻¹ :=
  basis_coeff y j

theorem lag_top {y : Fin (m + 1) → ℝ} (hy : Function.Injective y) : ∑ j, lag y j m * y j ^ (m + 1) = ∑ j, y j := by
  rw [← dd_pow (Nat.succ_pos m) hy]; unfold dd
  exact sum_congr rfl fun j _ => by rw [lag_last, mul_comm]

/-- Coefficients of the explicit rule, multiplied by `s^m`. -/
noncomputable def gam (y : Fin (m + 1) → ℝ) (c b : Fin (m + 1) → ℝ) (s : ℝ) (j : Fin (m + 1)) : ℝ :=
  ∑ l : Fin (m + 1), (c l + s * b l) * lag y j l * s ^ (m - l)

theorem gam_cont (y c b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : Continuous fun s => gam y c b s j := by
  unfold gam; fun_prop

theorem gam_zero (y c b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : gam y c b 0 j = c (Fin.last m) * lag y j m := by
  unfold gam
  rw [sum_eq_single (Fin.last m)]
  · simp
  · intro l _ hl
    have : l.val < m := lt_of_le_of_ne (by omega) fun z => hl (Fin.ext z)
    rw [zero_pow (by omega), mul_zero]
  · simp

theorem gam_pow {y : Fin (m + 1) → ℝ} (hy : Function.Injective y) (c b : Fin (m + 1) → ℝ) {s : ℝ} (hs : 0 < s)
    (p : Fin (m + 1)) : ∑ j, gam y c b s j / s ^ m * (s * y j) ^ p.val = c p + s * b p := by
  have : ∀ j, gam y c b s j / s ^ m * (s * y j) ^ p.val =
      ∑ l : Fin (m + 1), (c l + s * b l) * (s ^ (m - l) * s ^ p.val / s ^ m) * (lag y j l * y j ^ p.val) := by
    intro j
    unfold gam; rw [sum_div, sum_mul]
    exact sum_congr rfl fun l _ => by rw [mul_pow]; ring
  simp only [this]
  rw [sum_comm]
  simp only [← mul_sum, lag_pow hy (by omega : p.val ≤ m)]
  rw [sum_eq_single p]
  · rw [if_pos rfl, ← pow_add, Nat.sub_add_cancel (by omega), div_self (pow_pos hs m).ne']; ring
  · intro l _ hl; rw [if_neg fun z => hl (Fin.ext z), mul_zero]
  · simp

theorem limitRule_cont (h : Nondegenerate η E f k c₀ c r σ) (b₀ : ℝ) (b : ι → Fin (m + 1) → ℝ) :
    Continuous (limitRule b₀ b k) := by
  unfold limitRule
  refine continuous_const.add (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun l _ => ?_)
  exact continuous_const.mul ((h.cont_x a (by omega) ⟨le_rfl, h.η0.le⟩).div_const _)

/-- The last derivative is close to its value at the end point, uniformly over the materials. -/
theorem unif_deriv (h : Nondegenerate η E f k c₀ c r σ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ w₀ > 0, w₀ ≤ η ∧ ∀ a x, ∀ w ∈ Set.Icc 0 w₀, |k a x (m + 1) w - k a x (m + 1) 0| ≤ τ := by
  have one : ∀ a, ∃ w₀ > 0, ∀ x, ∀ w ∈ Set.Icc 0 η, w < w₀ → |k a x (m + 1) w - k a x (m + 1) 0| ≤ τ := by
    intro a
    have co : ContinuousOn (Function.uncurry fun (w : ℝ) (x : X) => k a x (m + 1) w) (Set.Icc 0 η ×ˢ Set.univ) := by
      have := (h.hk a (m + 1) le_rfl).comp continuous_swap.continuousOn (s := Set.Icc 0 η ×ˢ Set.univ)
        fun p hp => ⟨hp.2, hp.1⟩
      exact this
    obtain ⟨v, hv, hv'⟩ := isCompact_univ.mem_uniformity_of_prod co ⟨le_rfl, h.η0.le⟩ (Metric.dist_mem_uniformity hτ)
    obtain ⟨e, e0, he⟩ := Metric.mem_nhdsWithin_iff.mp hv
    refine ⟨e, e0, fun x w hw hwe => ?_⟩
    have := hv' w (he ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hw.1]; exact hwe, hw⟩) x trivial
    simp only [Set.mem_setOf_eq, Real.dist_eq] at this
    exact this.le
  choose w w0 hw using one
  obtain ⟨u, u0, hu⟩ : ∃ u > 0, ∀ a, u ≤ w a := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · obtain ⟨a, -, ha⟩ := exists_min_image univ w univ_nonempty
      exact ⟨w a, w0 a, fun b => ha b (mem_univ b)⟩
  refine ⟨min (u / 2) η, lt_min (by positivity) h.η0, min_le_right _ _, fun a x z hz => ?_⟩
  exact hw a x z ⟨hz.1, hz.2.trans (min_le_right _ _)⟩
    (by have := hz.2.trans (min_le_left _ _); have := hu a; linarith)

/-- The explicit rule for the design `s y`: its error is `E + s (A Σ y_j / 2 + o(1))` and its coefficients are
`s⁻ᵐ` times continuous functions of `s` with known values at `0`. -/
theorem upper_rule (h : Nondegenerate η E f k c₀ c r σ) {y : Fin (m + 1) → ℝ} (hy : StrictMono y) (y0 : ∀ i, 0 ≤ y i) :
    ∃ G : ι → ℝ → Fin (m + 1) → ℝ, (∀ a j, Continuous fun s => G a s j) ∧ (∀ a j, G a 0 j = c a (Fin.last m) * lag y j m) ∧
      ∀ θ > 0, ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ → (∀ j, s * y j ∈ Set.Icc 0 η) ∧ ∃ c' : ℝ, ∀ x,
        |f x - (c' + ∑ a, ∑ j, G a s j / s ^ m * k a x 0 (s * y j))| ≤ E + s * ((∑ i, y i) * slopeA k c r σ / 2 + θ) := by
  have cP : 0 < Fintype.card P := by rw [h.card]; omega
  haveI : Nonempty P := Fintype.card_pos_iff.mp cP
  haveI : Nonempty X := ⟨r (Classical.arbitrary P)⟩
  have hyi := hy.injective
  set A := slopeA k c r σ with hAA
  set Y := ∑ i, y i with hY
  have Y0 : 0 ≤ Y := sum_nonneg fun i _ => y0 i
  set N : X → ℝ := fun x => ∑ a, c a (Fin.last m) * (k a x (m + 1) 0 / (m + 1).factorial) with hN
  have mz : (0 : ℝ) ∈ Set.Icc 0 η := ⟨le_rfl, h.η0.le⟩
  have Nc : Continuous N := continuous_finset_sum _ fun a _ => continuous_const.mul ((h.cont_x a le_rfl mz).div_const _)
  -- the correction of the limit rule
  obtain ⟨b₀, b, hb⟩ := h.solve_rule (y := fun i => -(sg σ i * (A / 2)) - N (r i)) (by
    have e1 : ∑ i, σ i * N (r i) = -A := by
      rw [hAA]; unfold slopeA moment
      simp only [hN, mul_sum, neg_neg, sum_div]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, σ i * (sg σ i * (A / 2)) = A := by
      have : ∀ i, σ i * (sg σ i * (A / 2)) = |σ i| * (A / 2) := fun i => by rw [← h.sg_mul]; ring
      simp only [this]; rw [← sum_mul, h.tv]; ring
    simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
    rw [e1, e2]; ring)
  set V : X → ℝ := fun x => Y * (limitRule b₀ b k x + N x) with hV
  have Vc : Continuous V := continuous_const.mul ((limitRule_cont h b₀ b).add Nc)
  set e : X → ℝ := fun x => f x - limitRule c₀ c k x with he
  have ec : Continuous e := h.hf.sub (limitRule_cont h c₀ c)
  have pm := fun {τ : ℝ} (hτ : 0 < τ) => perturb_max ec Vc h.E0 (U := Y * A / 2) h.err (fun x hx => by
    obtain ⟨i, rfl⟩ := h.ext x hx
    have e1 := h.err_at i
    have e2 := h.sg_sq i
    simp only [he, hV, hb, e1]
    refine le_of_eq ?_
    linear_combination (E * Y * A / 2) * e2) hτ
  -- limits of the coefficients
  set γ : ι → ℝ → Fin (m + 1) → ℝ := fun a s j => gam y (c a) (fun l => Y * b a l) s j with hγ
  have γc : ∀ a j, Continuous fun s => γ a s j := fun a j => gam_cont _ _ _ _
  have γ0 : ∀ a j, γ a 0 j = c a (Fin.last m) * lag y j m := fun a j => gam_zero _ _ _ _
  refine ⟨γ, γc, γ0, fun θ hθ => ?_⟩
  obtain ⟨sa, sa0, hsa⟩ := pm (τ := θ / 8) (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, ∀ a x, |k a x (m + 1) 0 / (m + 1).factorial| ≤ M := by
    choose M hM using fun a => isCompact_univ.exists_bound_of_continuousOn
      ((h.cont_x a le_rfl mz).div_const ((m + 1).factorial : ℝ)).continuousOn
    exact ⟨∑ a, |M a|, fun a x => (hM a x trivial).trans ((le_abs_self _).trans
      (single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) (mem_univ a)))⟩
  set φ₁ : ℝ → ℝ := fun s => ∑ a, |∑ j, γ a s j * y j ^ (m + 1) - c a (Fin.last m) * Y| * M with hφ₁
  set φ₃ : ℝ → ℝ := fun s => ∑ a, ∑ j, |γ a s j| * y j ^ (m + 1) with hφ₃
  have c1 : Continuous φ₁ := continuous_finset_sum _ fun a _ =>
    (((continuous_finset_sum _ fun j _ => (γc a j).mul continuous_const).sub continuous_const).abs).mul continuous_const
  have c3 : Continuous φ₃ := continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun j _ => (γc a j).abs.mul continuous_const
  have z1 : φ₁ 0 = 0 := by
    simp only [hφ₁]
    refine sum_eq_zero fun a _ => ?_
    have : ∑ j, γ a 0 j * y j ^ (m + 1) = c a (Fin.last m) * Y := by
      simp only [γ0, mul_assoc]; rw [← mul_sum, lag_top hyi]
    rw [this, sub_self, abs_zero, zero_mul]
  have z3 : 0 ≤ φ₃ 0 := sum_nonneg fun a _ => sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (y0 j) _)
  obtain ⟨w₀, w0, wη, hw⟩ := unif_deriv h (τ := θ / 8 / (φ₃ 0 + 1)) (by positivity)
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), φ₁ s < θ / 8 ∧ φ₃ s < φ₃ 0 + 1 ∧ (∀ j, s * y j < w₀) ∧ s < sa := by
    refine (c1.tendsto' 0 _ z1 |>.eventually_lt_const (by positivity)).and ?_
    refine ((c3.tendsto 0).eventually_lt_const (by linarith)).and ?_
    refine (eventually_all.mpr fun j => ?_).and (gt_mem_nhds sa0)
    have : Continuous fun s : ℝ => s * y j := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).eventually_lt_const w0
  obtain ⟨s₁, s10, hs₁⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨s₁ / 2, by positivity, fun s s0 hs => ?_⟩
  obtain ⟨g1, g3, g4, g5⟩ := hs₁ (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos s0]; linarith)
  have sm : 0 < s ^ m := pow_pos s0 m
  have mW : ∀ j, s * y j ∈ Set.Icc 0 w₀ := fun j => ⟨mul_nonneg s0.le (y0 j), (g4 j).le⟩
  -- the rule
  refine ⟨fun j => ⟨(mW j).1, (mW j).2.trans wη⟩, c₀ + s * Y * b₀, fun x => ?_⟩
  have errb : |f x - (c₀ + s * Y * b₀ + ∑ a, ∑ j, γ a s j / s ^ m * k a x 0 (s * y j))| ≤
      E + s * (Y * A / 2 + 3 * (θ / 8)) := by
    set R : ι → Fin (m + 1) → ℝ := fun a j => k a x 0 (s * y j) -
      ∑ l ∈ range (m + 1 + 1), k a x l 0 / l.factorial * (s * y j) ^ l with hR
    have Rb : ∀ a j, |R a j| ≤ θ / 8 / (φ₃ 0 + 1) * (s * y j) ^ (m + 1) := fun a j =>
      jet_taylor (h.jet a x) ⟨(mW j).1, (mW j).2.trans wη⟩ fun z hz => hw a x z ⟨hz.1, hz.2.trans (mW j).2⟩
    have per : ∀ a, ∑ j, γ a s j / s ^ m * k a x 0 (s * y j) =
        ∑ l : Fin (m + 1), (c a l + s * (Y * b a l)) * (k a x l 0 / l.val.factorial) +
          s * (∑ j, γ a s j * y j ^ (m + 1)) * (k a x (m + 1) 0 / (m + 1).factorial) + ∑ j, γ a s j / s ^ m * R a j := by
      intro a
      have : ∀ j, γ a s j / s ^ m * k a x 0 (s * y j) =
          ∑ l : Fin (m + 1), γ a s j / s ^ m * (s * y j) ^ l.val * (k a x l 0 / l.val.factorial) +
          s * (γ a s j * y j ^ (m + 1)) * (k a x (m + 1) 0 / (m + 1).factorial) + γ a s j / s ^ m * R a j := by
        intro j
        have e1 : k a x 0 (s * y j) = ∑ l : Fin (m + 1), k a x l 0 / l.val.factorial * (s * y j) ^ l.val +
            k a x (m + 1) 0 / (m + 1).factorial * (s * y j) ^ (m + 1) + R a j := by
          simp only [hR]; rw [sum_range_succ, Finset.sum_range]; ring
        rw [e1, mul_add, mul_add, mul_sum]
        congr 1; congr 1
        · exact sum_congr rfl fun l _ => by ring
        · rw [mul_pow, pow_succ]; field_simp; ring
      simp only [this, sum_add_distrib]
      congr 1; congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_mul]; congr 1
        exact gam_pow hyi (c a) (fun l => Y * b a l) s0 l
      · rw [← sum_mul, ← mul_sum]
    have tot : f x - (c₀ + s * Y * b₀ + ∑ a, ∑ j, γ a s j / s ^ m * k a x 0 (s * y j)) =
        (e x - s * V x) - s * ∑ a, (∑ j, γ a s j * y j ^ (m + 1) - c a (Fin.last m) * Y) * (k a x (m + 1) 0 / (m + 1).factorial)
          - ∑ a, ∑ j, γ a s j / s ^ m * R a j := by
      simp only [per, he, hV, hN, limitRule, sum_add_distrib, add_mul, sub_mul, sum_sub_distrib, mul_add, mul_sum, mul_sub]
      have a1 : ∑ a, ∑ l : Fin (m + 1), s * (Y * b a l) * (k a x l 0 / l.val.factorial) =
          ∑ a, ∑ l : Fin (m + 1), s * (Y * (b a l * (k a x l 0 / l.val.factorial))) :=
        sum_congr rfl fun a _ => sum_congr rfl fun l _ => by ring
      have a2 : ∑ a, s * (c a (Fin.last m) * Y * (k a x (m + 1) 0 / (m + 1).factorial)) =
          ∑ a, s * (Y * (c a (Fin.last m) * (k a x (m + 1) 0 / (m + 1).factorial))) :=
        sum_congr rfl fun a _ => by ring
      have a3 : ∑ a, (∑ j, s * (γ a s j * y j ^ (m + 1))) * (k a x (m + 1) 0 / (m + 1).factorial) =
          ∑ a, s * ((∑ j, γ a s j * y j ^ (m + 1)) * (k a x (m + 1) 0 / (m + 1).factorial)) :=
        sum_congr rfl fun a _ => by rw [← mul_sum, mul_assoc]
      rw [a1, a2, a3]; ring
    rw [tot]
    have b1 := hsa s s0 g5.le x
    have b2 : |s * ∑ a, (∑ j, γ a s j * y j ^ (m + 1) - c a (Fin.last m) * Y) * (k a x (m + 1) 0 / (m + 1).factorial)| ≤ s * (θ / 8) := by
      rw [abs_mul, abs_of_pos s0]
      refine mul_le_mul_of_nonneg_left (((abs_sum_le_sum_abs _ _).trans ?_).trans g1.le) s0.le
      exact sum_le_sum fun a _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM a x) (abs_nonneg _)
    have b3 : |∑ a, ∑ j, γ a s j / s ^ m * R a j| ≤ s * (θ / 8) := by
      have : |∑ a, ∑ j, γ a s j / s ^ m * R a j| ≤ s * (θ / 8 / (φ₃ 0 + 1)) * φ₃ s := by
        simp only [hφ₃, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_div, abs_of_pos sm]
        refine (mul_le_mul_of_nonneg_left (Rb a j) (by positivity)).trans (le_of_eq ?_)
        rw [mul_pow, pow_succ s m]; field_simp; ring
      refine this.trans ?_
      have : s * (θ / 8 / (φ₃ 0 + 1)) * φ₃ s ≤ s * (θ / 8 / (φ₃ 0 + 1)) * (φ₃ 0 + 1) :=
        mul_le_mul_of_nonneg_left g3.le (by positivity)
      refine this.trans (le_of_eq ?_); field_simp; ring
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3).trans (le_of_eq ?_))
    ring
  refine errb.trans ?_
  have : s * (Y * A / 2 + 3 * (θ / 8)) ≤ s * (Y * A / 2 + θ) := mul_le_mul_of_nonneg_left (by linarith) s0.le
  linarith

theorem upper_law (h : Nondegenerate η E f k c₀ c r σ) {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (y0 : ∀ i, 0 ≤ y i) {β : ℝ} (hβ : 0 ≤ β) {θ : ℝ} (hθ : 0 < θ) :
    ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ → ambiguity f (fun a x => k a x 0) (fun j => s * y j) (β * s ^ (m + 1)) ≤
      2 * E + s * (slopeA k c r σ * ∑ i, y i + noiseB c * (β * ∑ i, nodeWeight y i) + θ) := by
  have cP : 0 < Fintype.card P := by rw [h.card]; omega
  haveI : Nonempty P := Fintype.card_pos_iff.mp cP
  haveI : Nonempty X := ⟨r (Classical.arbitrary P)⟩
  obtain ⟨G, Gc, G0, H⟩ := upper_rule h hy y0
  obtain ⟨s₁, s10, H⟩ := H (θ / 4) (by positivity)
  set φ : ℝ → ℝ := fun s => 2 * β * ∑ a, ∑ j, |G a s j| with hφ
  have c2 : Continuous φ := continuous_const.mul
    (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun j _ => (Gc a j).abs)
  have z2 : φ 0 = noiseB c * (β * ∑ i, nodeWeight y i) := by
    simp only [hφ, G0, abs_mul, lag_last, nodeWeight_abs, ← mul_sum, ← sum_mul]
    unfold noiseB; ring
  obtain ⟨s₂, s20, hs₂⟩ := Metric.eventually_nhds_iff.mp ((c2.tendsto 0).eventually_lt_const (by linarith : φ 0 < φ 0 + θ / 4))
  refine ⟨min s₁ (s₂ / 2), lt_min s10 (by positivity), fun s s0 hs => ?_⟩
  have g2 := hs₂ (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos s0]; linarith [hs.trans (min_le_right _ _)])
  obtain ⟨mW, c', errb⟩ := H s s0 (hs.trans (min_le_left _ _))
  have sm : 0 < s ^ m := pow_pos s0 m
  have fin := ambiguity_le h.hf (k := fun a x => k a x 0) (W := fun j => s * y j) (ε := β * s ^ (m + 1))
    (fun a j => h.cont_x a (Nat.zero_le _) (mW j)) (by positivity) (g := fun a j => G a s j / s ^ m) errb
  refine fin.trans ?_
  have g2' : 2 * (β * s ^ (m + 1)) * ∑ a, ∑ j, |G a s j / s ^ m| = s * φ s := by
    simp only [hφ, abs_div, abs_of_pos sm, ← sum_div]
    rw [pow_succ]; field_simp; ring
  rw [g2', ← z2]
  have := mul_le_mul_of_nonneg_left g2.le s0.le
  nlinarith

end RheoOED
