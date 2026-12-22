import RheoOED.LowerLaw
import RheoOED.UpperLaw

/-!
# The universal law for optimal settings under noise

As the noise `ε` tends to `0`, the best `n` settings of any smooth measurement whose limit problem is
nondegenerate merge at the end point following the Chebyshev pattern `s (1 - cos (jπ/n))`, with
`A sⁿ = 2ⁿ⁻¹ B ε`, and the ambiguity is `2E + n A s (1 + o(1))`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory Filter Topology
namespace RheoOED

/-! ### Stability of the optimal pattern -/

theorem pattern_nonneg {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (j : Fin n) : 0 ≤ s * (1 - Real.cos (j * Real.pi / n)) :=
  mul_nonneg hs (by linarith [Real.cos_le_one (j * Real.pi / n)])

theorem weight_prod {n : ℕ} (δ : Fin n → ℝ) (j : Fin n) : nodeWeight δ j = (∏ l ∈ univ.erase j, |δ j - δ l|)⁻¹ := by
  unfold nodeWeight; rw [prod_inv_distrib]

/-- A design whose normalised cost is almost minimal is close to the optimal pattern. -/
theorem pattern_stable {n : ℕ} (hn : 0 < n) {A B : ℝ} (hA : 0 < A) (hAB : A * 1 ^ n = 2 ^ (n - 1) * B) {τ : ℝ} (hτ : 0 < τ) :
    ∃ θ > 0, ∀ δ : Fin n → ℝ, StrictMono δ → (∀ i, 0 ≤ δ i) → patternCost A B δ ≤ n * A * (1 + θ) →
      ∀ j, |δ j - (1 - Real.cos (j * Real.pi / n))| < τ := by
  have hB : 0 < B := by
    have : 0 < 2 ^ (n - 1) * B := by rw [← hAB]; simpa using hA
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  have hnA : 0 < n * A := by positivity
  -- compact set of competitors
  set L : ℝ := 2 * n with hL
  have L1 : 1 ≤ L := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [hL]; linarith
  set g : ℝ := (B / (2 * (n * A))) / L ^ n with hg
  have g0 : 0 < g := by positivity
  set K : Set (Fin n → ℝ) := {δ | (∀ i, δ i ∈ Set.Icc 0 L) ∧ (∀ i j, i < j → g ≤ δ j - δ i) ∧
    ∃ j : Fin n, τ ≤ |δ j - (1 - Real.cos (j * Real.pi / n))|} with hK
  have Kc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := L)) ?_
      fun δ hδ i _ => hδ.1 i
    have e : K = (⋂ i, {δ | δ i ∈ Set.Icc 0 L}) ∩ ((⋂ i, ⋂ j, ⋂ (_ : i < j), {δ : Fin n → ℝ | g ≤ δ j - δ i}) ∩
        ⋃ j : Fin n, {δ | τ ≤ |δ j - (1 - Real.cos (j * Real.pi / n))|}) := by
      ext δ; simp only [hK, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    rw [e]
    refine (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))).inter
      (isClosed_iUnion_of_finite fun j => isClosed_le continuous_const ((continuous_apply j).sub continuous_const).abs))
  have Kin : ∀ δ : Fin n → ℝ, StrictMono δ → (∀ i, 0 ≤ δ i) → patternCost A B δ ≤ 2 * (n * A) →
      (∀ i, δ i ∈ Set.Icc 0 L) ∧ ∀ i j, i < j → g ≤ δ j - δ i := by
    intro δ hδ d0 hc
    have w0 : 0 ≤ B * ∑ i, nodeWeight δ i := mul_nonneg hB.le (sum_nonneg fun i _ => (nodeWeight_pos hδ i).le)
    have s0 : 0 ≤ A * ∑ i, δ i := mul_nonneg hA.le (sum_nonneg fun i _ => d0 i)
    unfold patternCost at hc
    have up : ∀ i, δ i ≤ L := by
      intro i
      have a := single_le_sum (fun i _ => d0 i) (mem_univ i)
      have b : A * δ i ≤ A * L := by rw [hL]; nlinarith [mul_le_mul_of_nonneg_left a hA.le]
      exact le_of_mul_le_mul_left b hA
    refine ⟨fun i => ⟨d0 i, up i⟩, fun i j hij => ?_⟩
    have wj : B * nodeWeight δ j ≤ 2 * (n * A) := by
      have a := single_le_sum (fun i _ => (nodeWeight_pos hδ i).le) (mem_univ j)
      nlinarith [mul_le_mul_of_nonneg_left a hB.le]
    rw [weight_prod] at wj
    have pp : 0 < ∏ l ∈ univ.erase j, |δ j - δ l| :=
      prod_pos fun l hl => abs_pos.mpr (sub_ne_zero.mpr fun e => ne_of_mem_erase hl (hδ.injective e).symm)
    rw [← div_eq_mul_inv, div_le_iff₀ pp] at wj
    have b1 : B / (2 * (n * A)) ≤ ∏ l ∈ univ.erase j, |δ j - δ l| := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have ij : i ∈ univ.erase j := mem_erase.mpr ⟨hij.ne, mem_univ i⟩
    rw [← mul_prod_erase _ _ ij, abs_of_pos (sub_pos.mpr (hδ hij))] at b1
    have b2 : ∏ l ∈ (univ.erase j).erase i, |δ j - δ l| ≤ L ^ n := by
      refine (prod_le_prod (fun _ _ => abs_nonneg _) fun l _ => (abs_sub_le_iff.mpr ⟨?_, ?_⟩ : _ ≤ L)).trans ?_
      · linarith [up j, d0 l]
      · linarith [up l, d0 j]
      · rw [prod_const]
        refine pow_le_pow_right₀ L1 ?_
        exact (card_le_univ _).trans (by simp)
    rw [hg, div_le_iff₀ (by positivity)]
    exact b1.trans (mul_le_mul_of_nonneg_left b2 (sub_pos.mpr (hδ hij)).le)
  have smK : ∀ δ ∈ K, StrictMono δ := fun δ hδ i j hij => by have := hδ.2.1 i j hij; linarith
  have key : ∃ θ > 0, ∀ δ ∈ K, n * A * (1 + θ) < patternCost A B δ := by
    rcases K.eq_empty_or_nonempty with em | ne
    · exact ⟨1, one_pos, fun δ hδ => by rw [em] at hδ; exact hδ.elim⟩
    · have co : ContinuousOn (patternCost A B) K := by
        unfold patternCost nodeWeight
        refine (continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => (continuous_apply i).continuousOn)).add
          (continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => continuousOn_finset_prod _ fun l hl => ?_))
        refine ContinuousOn.inv₀ (((continuous_apply i).sub (continuous_apply l)).abs.continuousOn) fun δ hδ => ?_
        exact abs_ne_zero.mpr (sub_ne_zero.mpr fun e => ne_of_mem_erase hl ((smK δ hδ).injective e).symm)
      obtain ⟨δ, hδ, mn⟩ := Kc.exists_isMinOn ne co
      have op := optimal_pattern hn hA one_pos hAB δ (smK δ hδ) (hδ.1 _).1
      rw [mul_one] at op
      have lt : n * A < patternCost A B δ := by
        refine op.1.lt_of_ne fun e => ?_
        obtain ⟨j, hj⟩ := hδ.2.2
        have := op.2.mp e.symm j
        rw [one_mul] at this
        rw [this, sub_self, abs_zero] at hj; linarith
      refine ⟨(patternCost A B δ / (n * A) - 1) / 2, ?_, fun δ' hδ' => ?_⟩
      · have : 1 < patternCost A B δ / (n * A) := by rwa [one_lt_div hnA]
        linarith
      · have a : patternCost A B δ ≤ patternCost A B δ' := mn hδ'
        have b : n * A * (1 + (patternCost A B δ / (n * A) - 1) / 2) = (n * A + patternCost A B δ) / 2 := by
          field_simp; ring
        rw [b]; linarith
  obtain ⟨θ, θ0, hθ⟩ := key
  refine ⟨min θ 1, lt_min θ0 one_pos, fun δ hδ d0 hc j => ?_⟩
  by_contra hj
  have m1 : n * A * (1 + min θ 1) ≤ 2 * (n * A) := by nlinarith [min_le_right θ 1]
  have m2 : n * A * (1 + min θ 1) ≤ n * A * (1 + θ) := by nlinarith [min_le_left θ 1]
  have k := Kin δ hδ d0 (hc.trans m1)
  have := hθ δ ⟨k.1, k.2, j, not_lt.mp hj⟩
  linarith

theorem nodeWeight_smul {n : ℕ} {s : ℝ} (hs : 0 < s) (δ : Fin n → ℝ) (j : Fin n) :
    nodeWeight (fun i => s * δ i) j = (s ^ (n - 1))⁻¹ * nodeWeight δ j := by
  rw [weight_prod, weight_prod, ← mul_inv]
  congr 1
  simp only [← mul_sub, abs_mul, abs_of_pos hs]
  rw [prod_mul_distrib, prod_const]; simp

variable {X ι P : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Fintype P] {m : ℕ}
variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

/-- Part (M) of the hypotheses: designs with some setting away from the end point are worse, with a
uniform gap, already without noise. -/
def Concentrates (η E : ℝ) (f : X → ℝ) (k : ι → X → ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ ρ > 0, ∃ g > 0, ∀ W : Fin (m + 1) → ℝ, (∀ i, W i ∈ Set.Icc 0 η) → (∃ i, ρ ≤ W i) →
    2 * E + g ≤ ambiguity f (fun a x => k a x 0) W 0

/-- Fewer distinct settings cannot help. -/
theorem ambiguity_sub [Nonempty X] {f : X → ℝ} (hf : Continuous f) {k : ι → X → ℝ → ℝ} {n n' : ℕ} {W : Fin n → ℝ} {W' : Fin n' → ℝ}
    (h : ∀ i, ∃ j, W' j = W i) {ε : ℝ} (hε : 0 ≤ ε) : ambiguity f k W' ε ≤ ambiguity f k W ε := by
  refine csSup_le_csSup (confusable_bdd hf k W ε) (confusable_nonempty f k W' hε) ?_
  rintro d ⟨μ, ν, pμ, pν, hr, e⟩
  refine ⟨μ, ν, pμ, pν, fun a j => ?_, e⟩
  obtain ⟨i, hi⟩ := h j
  rw [← hi]; exact hr a i

/-- Any design inside `[0,ρ]` is contained in one with `n` different settings, and if it repeats a
setting the extra one can be placed at `ρ`. -/
theorem complete_design {n : ℕ} {W : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ i, W i ∈ Set.Icc 0 ρ) :
    ∃ W' : Fin n → ℝ, StrictMono W' ∧ (∀ i, W' i ∈ Set.Icc 0 ρ) ∧ (∀ i, ∃ j, W' j = W i) ∧
      (Function.Injective W ∨ ∃ j, W' j = ρ) := by
  by_cases inj : Function.Injective W
  · have c : (univ.image W).card = n := by rw [card_image_of_injective _ inj]; simp
    refine ⟨(univ.image W).orderEmbOfFin c, OrderEmbedding.strictMono _, fun i => ?_, fun i => ?_, Or.inl inj⟩
    · obtain ⟨j, -, hj⟩ := mem_image.mp ((univ.image W).orderEmbOfFin_mem c i)
      rw [← hj]; exact h j
    · have : W i ∈ Set.range ((univ.image W).orderEmbOfFin c) := by
        rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_image_of_mem W (mem_univ i))
      exact this
  · have lt : (univ.image W).card < n := by
      have a : (univ.image W).card ≤ n := card_image_le.trans (by simp)
      refine a.lt_of_ne fun e => inj ?_
      have := card_image_iff.mp (e.trans (by simp : n = (univ : Finset (Fin n)).card))
      exact fun x y hxy => this (mem_coe.mpr (mem_univ x)) (mem_coe.mpr (mem_univ y)) hxy
    have c1 : (insert ρ (univ.image W)).card ≤ n := (card_insert_le _ _).trans lt
    have s1 : (↑(insert ρ (univ.image W)) : Set ℝ) ⊆ Set.Icc 0 ρ := by
      intro x hx
      rcases mem_insert.mp (mem_coe.mp hx) with e | e
      · subst e; exact ⟨hρ.le, le_rfl⟩
      · obtain ⟨j, -, hj⟩ := mem_image.mp e; rw [← hj]; exact h j
    obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : Finset ℝ, insert ρ (univ.image W) ⊆ T ∧ (↑T : Set ℝ) ⊆ Set.Icc 0 ρ ∧ T.card = n := by
      obtain ⟨t, ht, tc⟩ := ((Set.Icc_infinite hρ).diff (finite_toSet (insert ρ (univ.image W)))).exists_subset_card_eq
        (n - (insert ρ (univ.image W)).card)
      refine ⟨insert ρ (univ.image W) ∪ t, subset_union_left, ?_, ?_⟩
      · rw [coe_union]; exact Set.union_subset s1 fun x hx => (ht hx).1
      · rw [card_union_of_disjoint, tc, Nat.add_sub_cancel' c1]
        exact disjoint_left.mpr fun x hx hx' => (ht (mem_coe.mpr hx')).2 (mem_coe.mpr hx)
    have mem : ∀ x ∈ T, ∃ j, T.orderEmbOfFin hT3 j = x := fun x hx => by
      have : x ∈ Set.range (T.orderEmbOfFin hT3) := by rw [range_orderEmbOfFin]; exact mem_coe.mpr hx
      exact this
    exact ⟨T.orderEmbOfFin hT3, OrderEmbedding.strictMono _, fun i => hT2 (T.orderEmbOfFin_mem hT3 i),
      fun i => mem _ (hT1 (mem_insert_of_mem (mem_image_of_mem W (mem_univ i)))),
      Or.inr (mem _ (hT1 (mem_insert_self _ _)))⟩

/-- The scale of the optimal design: `A sⁿ = 2ⁿ⁻¹ B ε`. -/
noncomputable def lawScale (A B : ℝ) (n : ℕ) (ε : ℝ) : ℝ := (2 ^ (n - 1) * B * ε / A) ^ (1 / (n : ℝ))

theorem lawScale_pow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    A * lawScale A B n ε ^ n = 2 ^ (n - 1) * B * ε := by
  unfold lawScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  field_simp

theorem lawScale_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {n : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < lawScale A B n ε := by
  unfold lawScale; positivity

theorem lawScale_small {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → lawScale A B n ε ≤ u := by
  refine ⟨A * u ^ n / (2 ^ (n - 1) * B), by positivity, fun ε h0 hε => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hε
  have e := lawScale_pow hA hB hn h0.le
  have : lawScale A B n ε ^ n ≤ u ^ n := le_of_mul_le_mul_left (by rw [e]; linarith) hA
  exact le_of_pow_le_pow_left₀ hn.ne' hu.le this

/-- Lower bound for every design, in terms of the cost of a completed design. -/
theorem all_designs (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) : ∃ ρ₁ > 0, ∃ g > 0, ∀ ε, 0 ≤ ε → ∀ W : Fin (m + 1) → ℝ, (∀ i, W i ∈ Set.Icc 0 η) →
      2 * E + g ≤ ambiguity f (fun a x => k a x 0) W ε ∨
      ∃ W' : Fin (m + 1) → ℝ, StrictMono W' ∧ (∀ i, 0 ≤ W' i) ∧ (∀ i, ∃ j, W' j = W i) ∧
        (Function.Injective W ∨ ∃ j, W' j = ρ₁) ∧
        2 * E + (1 - θ) * patternCost (slopeA k c r σ) (noiseB c * ε) W' ≤ ambiguity f (fun a x => k a x 0) W ε := by
  have cP : 0 < Fintype.card P := by rw [h.card]; omega
  haveI : Nonempty P := Fintype.card_pos_iff.mp cP
  haveI : Nonempty X := ⟨r (Classical.arbitrary P)⟩
  have hB := noiseB_pos hA
  obtain ⟨ρ₁, ρ0, ρη, hl⟩ := lower_law h hA hθ
  obtain ⟨g, g0, hg⟩ := hM ρ₁ ρ0
  have t1 : 0 < 1 - θ := by linarith
  refine ⟨ρ₁, ρ0, min g ((1 - θ) * (noiseB c * (ρ₁ / 2))), lt_min g0 (by positivity), fun ε hε W hW => ?_⟩
  by_cases far : ∃ i, ρ₁ ≤ W i
  · left
    have := (hg W hW far).trans (ambiguity_mono h.hf (fun a x => k a x 0) W le_rfl hε)
    linarith [min_le_left g ((1 - θ) * (noiseB c * (ρ₁ / 2)))]
  · push_neg at far
    obtain ⟨W', w1, w2, w3, w4⟩ := complete_design ρ0 fun i => ⟨(hW i).1, (far i).le⟩
    have lb := (hl W' w1 w2 ε hε).trans (ambiguity_sub h.hf w3 hε)
    have S0 : 0 ≤ slopeA k c r σ * ∑ i, W' i := mul_nonneg hA.le (sum_nonneg fun i _ => (w2 i).1)
    rcases le_total (ε * ∑ i, nodeWeight W' i) (ρ₁ / 2) with c1 | c1
    · right
      rw [min_eq_left c1] at lb
      refine ⟨W', w1, fun i => (w2 i).1, w3, w4, ?_⟩
      unfold patternCost; rwa [mul_assoc (noiseB c)]
    · left
      rw [min_eq_right c1] at lb
      have := min_le_right g ((1 - θ) * (noiseB c * (ρ₁ / 2)))
      nlinarith [mul_nonneg t1.le S0]

/-- Two increasing designs with the same number of settings, one contained in the other, are equal. -/
theorem eq_of_sorted {n : ℕ} {W W' : Fin n → ℝ} (h : StrictMono W) (h' : StrictMono W') (hs : ∀ i, ∃ j, W' j = W i) : W = W' := by
  have im : univ.image W ⊆ univ.image W' := by
    intro x hx
    obtain ⟨i, -, hi⟩ := mem_image.mp hx
    obtain ⟨j, hj⟩ := hs i
    exact mem_image.mpr ⟨j, mem_univ j, hj.trans hi⟩
  have c1 : (univ.image W).card = n := by rw [card_image_of_injective _ h.injective]; simp
  have c2 : (univ.image W').card = n := by rw [card_image_of_injective _ h'.injective]; simp
  have ie := eq_of_subset_of_card_le im (by rw [c1, c2])
  have u1 := orderEmbOfFin_unique c2 (f := W) (fun i => ie ▸ mem_image_of_mem W (mem_univ i)) h
  have u2 := orderEmbOfFin_unique c2 (f := W') (fun i => mem_image_of_mem W' (mem_univ i)) h'
  exact u1.trans u2.symm

/-- A design whose cost is almost minimal is close to the optimal pattern, at every scale. -/
theorem cost_near {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ θ > 0, ∀ s ε, 0 < s → A * s ^ (m + 1) = 2 ^ m * B * ε → ∀ W' : Fin (m + 1) → ℝ, StrictMono W' → (∀ i, 0 ≤ W' i) →
      patternCost A (B * ε) W' ≤ (m + 1) * A * s * (1 + θ) →
      ∀ i : Fin (m + 1), |W' i - s * (1 - Real.cos (i * Real.pi / (m + 1)))| < τ * s := by
  have mm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  set β := A / (2 ^ m * B) with hβ
  have hAB : A * 1 ^ (m + 1) = 2 ^ (m + 1 - 1) * (B * β) := by
    rw [one_pow, mul_one, hβ, Nat.add_sub_cancel]; field_simp; ring
  obtain ⟨θ, θ0, st⟩ := pattern_stable (Nat.succ_pos m) hA hAB hτ
  refine ⟨θ, θ0, fun s ε s0 sp W' w1 w2 pc i => ?_⟩
  have sc2 : patternCost A (B * ε) W' = s * patternCost A (B * β) fun i => s⁻¹ * W' i := by
    unfold patternCost
    have e1 : β * s ^ (m + 1) = ε := by rw [hβ, div_mul_eq_mul_div, sp]; field_simp
    simp only [nodeWeight_smul (inv_pos.mpr s0), ← mul_sum, Nat.add_sub_cancel]
    rw [← e1, inv_pow, inv_inv, pow_succ]; field_simp; ring
  have := st (fun i => s⁻¹ * W' i) (fun a b hab => mul_lt_mul_of_pos_left (w1 hab) (inv_pos.mpr s0))
    (fun i => mul_nonneg (inv_pos.mpr s0).le (w2 i)) (by
      rw [mm]; rw [sc2] at pc
      exact le_of_mul_le_mul_left (pc.trans (le_of_eq (by ring))) s0) i
  rw [mm] at this
  have e2 : W' i - s * (1 - Real.cos (i * Real.pi / (m + 1))) =
      s * (s⁻¹ * W' i - (1 - Real.cos (i * Real.pi / (m + 1)))) := by field_simp
  rw [e2, abs_mul, abs_of_pos s0, mul_comm]
  exact mul_lt_mul_of_pos_right this s0

/-- **Universal law, value.** With `n = m+1` settings, the least ambiguity is `2E + n A s (1+o(1))`,
`s = (2ⁿ⁻¹ B ε / A)^{1/n}`, and the Chebyshev pattern attains it. -/
theorem universal_value (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let s := lawScale (slopeA k c r σ) (noiseB c) (m + 1) ε
      (∀ W : Fin (m + 1) → ℝ, (∀ i, W i ∈ Set.Icc 0 η) →
        2 * E + (m + 1) * slopeA k c r σ * s * (1 - τ) ≤ ambiguity f (fun a x => k a x 0) W ε) ∧
      (∀ j : Fin (m + 1), s * (1 - Real.cos (j * Real.pi / (m + 1))) ∈ Set.Icc 0 η) ∧
      ambiguity f (fun a x => k a x 0) (fun j : Fin (m + 1) => s * (1 - Real.cos (j * Real.pi / (m + 1)))) ε ≤
        2 * E + (m + 1) * slopeA k c r σ * s * (1 + τ) := by
  have hB := noiseB_pos hA
  have mm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  set A := slopeA k c r σ with hAA
  set B := noiseB c with hBB
  obtain ⟨ρ₁, ρ0, g, g0, all⟩ := all_designs h hM hA (θ := min τ (1 / 2)) (by positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  set β := A / (2 ^ m * B) with hβ
  have β0 : 0 < β := by positivity
  set y : Fin (m + 1) → ℝ := fun j => 1 - Real.cos (j * Real.pi / (m + 1)) with hy
  have ym : StrictMono y := by
    have := pattern_mono (n := m + 1) (s := 1) one_pos
    intro i j hij
    have := this hij
    simp only [pattern, one_mul, mm] at this; simpa only [hy] using this
  have y0 : ∀ i, 0 ≤ y i := fun i => by simp only [hy]; linarith [Real.cos_le_one (i * Real.pi / (m + 1))]
  have opt : A * ∑ i, y i + B * (β * ∑ i, nodeWeight y i) = (m + 1) * A := by
    have := (optimal_pattern (n := m + 1) (Nat.succ_pos m) hA one_pos (B := B * β) (by
      rw [one_pow, mul_one, hβ, Nat.add_sub_cancel]; field_simp; ring) y ym (y0 _)).2.mpr fun j => by
        simp only [hy, one_mul, mm]
    unfold patternCost at this
    rw [mm, mul_one] at this; rw [← mul_assoc]; exact this
  obtain ⟨s₁, s10, up⟩ := upper_law h ym y0 β0.le (θ := (m + 1) * A * τ) (by positivity)
  obtain ⟨ε₀, e0, small⟩ := lawScale_small hA hB (Nat.succ_pos m) (u := min (min s₁ (η / 2)) (g / ((m + 1) * A)))
    (lt_min (lt_min s10 (by have := h.η0; positivity)) (by positivity))
  refine ⟨ε₀, e0, fun ε hε hεε => ?_⟩
  intro s
  have s0 : 0 < s := lawScale_pos hA hB hε
  have sp : A * s ^ (m + 1) = 2 ^ m * B * ε := lawScale_pow hA hB (Nat.succ_pos m) hε.le
  have sm := small ε hε hεε
  have sa : s ≤ s₁ := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sb : s ≤ η / 2 := sm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have sc : (m + 1) * A * s ≤ g := by
    have := sm.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have M0 : 0 < (m + 1) * A * s := by positivity
  refine ⟨fun W hW => ?_, fun j => ⟨mul_nonneg s0.le (y0 j), ?_⟩, ?_⟩
  · rcases all ε hε.le W hW with b | ⟨W', w1, w2, -, -, b⟩
    · nlinarith
    · have := (optimal_pattern (n := m + 1) (Nat.succ_pos m) hA s0 (B := B * ε) (by
        rw [sp, Nat.add_sub_cancel]; ring) W' w1 (w2 _)).1
      rw [mm] at this
      have t1 : (0:ℝ) < 1 - min τ (1 / 2) := by linarith [min_le_right τ (1 / 2)]
      have := mul_le_mul_of_nonneg_left this t1.le
      nlinarith [min_le_left τ (1 / 2)]
  · nlinarith [Real.neg_one_le_cos (j * Real.pi / (m + 1))]
  · have := up s s0 sa
    have e1 : β * s ^ (m + 1) = ε := by rw [hβ, div_mul_eq_mul_div, sp]; field_simp
    rw [opt, e1] at this
    refine this.trans (le_of_eq ?_); ring

/-- **Universal law, designs.** Every design whose ambiguity is within a small fraction of the
optimal excess is close to the Chebyshev pattern; in particular so are the optimal designs. -/
theorem universal_design (h : Nondegenerate η E f k c₀ c r σ) (hM : Concentrates η E f k m) (hA : 0 < slopeA k c r σ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ θ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let s := lawScale (slopeA k c r σ) (noiseB c) (m + 1) ε
      ∀ W : Fin (m + 1) → ℝ, Monotone W → (∀ i, W i ∈ Set.Icc 0 η) →
        ambiguity f (fun a x => k a x 0) W ε ≤ 2 * E + (m + 1) * slopeA k c r σ * s * (1 + θ) →
        ∀ j : Fin (m + 1), |W j - s * (1 - Real.cos (j * Real.pi / (m + 1)))| < τ * s := by
  have hB := noiseB_pos hA
  have mm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  set A := slopeA k c r σ with hAA
  set B := noiseB c with hBB
  obtain ⟨θ, θ0, st⟩ := cost_near hA hB m (τ := min τ 1) (lt_min hτ one_pos)
  -- share of the tolerance
  set ϑ := min (θ / 4) (1 / 4) with hϑ
  have ϑ0 : 0 < ϑ := by positivity
  have ϑ1 : ϑ ≤ θ / 4 := min_le_left _ _
  have ϑ2 : ϑ ≤ 1 / 4 := min_le_right _ _
  have share : (1 + ϑ) ≤ (1 - ϑ) * (1 + θ) := by nlinarith
  obtain ⟨ρ₁, ρ0, g, g0, all⟩ := all_designs h hM hA (θ := ϑ) ϑ0 (by linarith)
  obtain ⟨ε₀, e0, small⟩ := lawScale_small hA hB (Nat.succ_pos m) (u := min (ρ₁ / 4) (g / (4 * ((m + 1) * A))))
    (lt_min (by positivity) (by positivity))
  refine ⟨ϑ, ϑ0, ε₀, e0, fun ε hε hεε => ?_⟩
  intro s W hWm hW hc j
  have s0 : 0 < s := lawScale_pos hA hB hε
  have sp : A * s ^ (m + 1) = 2 ^ m * B * ε := lawScale_pow hA hB (Nat.succ_pos m) hε.le
  have sm := small ε hε hεε
  have sa : s ≤ ρ₁ / 4 := sm.trans (min_le_left _ _)
  have sc : 4 * ((m + 1) * A) * s ≤ g := by
    have := sm.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have M0 : 0 < (m + 1) * A * s := by positivity
  rcases all ε hε.le W hW with b | ⟨W', w1, w2, w3, w4, b⟩
  · nlinarith
  · have pc : patternCost A (B * ε) W' ≤ (m + 1) * A * s * (1 + θ) := by
      have t1 : (0:ℝ) < 1 - ϑ := by linarith
      refine le_of_mul_le_mul_left ?_ t1
      have := mul_le_mul_of_nonneg_left share M0.le
      linarith
    have near' := st s ε s0 sp W' w1 w2 pc
    have inj : Function.Injective W := by
      rcases w4 with w4 | ⟨i, hi⟩
      · exact w4
      · exfalso
        have a := (abs_lt.mp (near' i)).2
        rw [hi] at a
        have b1 : min τ 1 * s ≤ 1 * s := mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le
        nlinarith [Real.neg_one_le_cos (i * Real.pi / (m + 1))]
    -- both sequences are increasing with the same values
    have eq := eq_of_sorted (hWm.strictMono_of_injective inj) w1 w3
    rw [eq]
    exact (near' j).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) s0.le)

end RheoOED
