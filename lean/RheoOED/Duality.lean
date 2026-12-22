import RheoOED.UpperTools

/-!
# Best approximation and its certificate

A best uniform approximation of `f` from a finite-dimensional space `S` exists, and its optimality is
certified by weights on at most `dim S + 1` points where the error is maximal.
-/

open Finset
namespace RheoOED

/-- In finite dimension the convex hull of a compact set is compact. -/
theorem compact_hull {N : ℕ} {A : Set (Fin N → ℝ)} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  rcases A.eq_empty_or_nonempty with em | ⟨a₀, ha₀⟩
  · rw [em, convexHull_empty]; exact isCompact_empty
  set Φ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → Fin N → ℝ) → Fin N → ℝ := fun p => ∑ i, p.1 i • p.2 i with hΦ
  have cont : Continuous Φ := continuous_finset_sum _ fun i _ => by fun_prop
  have K : IsCompact ((stdSimplex ℝ (Fin (N + 1))) ×ˢ (Set.univ.pi fun _ : Fin (N + 1) => A)) :=
    (isCompact_stdSimplex (Fin (N + 1))).prod (isCompact_univ_pi fun _ => hA)
  convert K.image cont using 1
  ext x; constructor
  · intro hx
    obtain ⟨ι, _, z, w, h1, h2, h3, h4, h5⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have card : Fintype.card ι ≤ N + 1 := by
      refine h2.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
      exact (Submodule.finrank_le _).trans (by simp)
    obtain ⟨e⟩ : Nonempty (ι ↪ Fin (N + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using card)
    classical
    refine ⟨(Function.extend e w 0, Function.extend e z fun _ => a₀), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
    · show 0 ≤ Function.extend e w 0 i
      by_cases hi : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hi; rw [e.injective.extend_apply]; exact (h3 j).le
      · rw [Function.extend_apply' _ _ _ hi]; rfl
    · rw [← h4]
      show ∑ i, Function.extend e w 0 i = _
      exact (Fintype.sum_of_injective e e.injective _ _ (fun i hi => by rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨j, hj⟩]; rfl)
        fun i => by rw [e.injective.extend_apply]).symm
    · by_cases hi : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hi
        show Function.extend e z (fun _ => a₀) (e j) ∈ A
        rw [e.injective.extend_apply]; exact h1 ⟨j, rfl⟩
      · show Function.extend e z (fun _ => a₀) i ∈ A
        rw [Function.extend_apply' _ _ _ hi]; exact ha₀
    · rw [← h5]
      refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_).symm
      · show Function.extend e w 0 i • Function.extend e z (fun _ => a₀) i = 0
        rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨j, hj⟩]; simp
      · show w i • z i = Function.extend e w 0 (e i) • Function.extend e z (fun _ => a₀) (e i)
        rw [e.injective.extend_apply, e.injective.extend_apply]
  · rintro ⟨⟨w, z⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact (convex_convexHull ℝ A).sum_mem (fun i _ => h1 i) h2 fun i _ => subset_convexHull ℝ A (h3 i trivial)

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

/-- A best approximation exists. -/
theorem exists_best [Nonempty Z] {f : Z → ℝ} (hf : Continuous f) {S : Submodule ℝ (Z → ℝ)} [Module.Finite ℝ S]
    (hS : ∀ g ∈ S, Continuous g) : ∃ p ∈ S, ∃ E, (∀ z, |f z - p z| ≤ E) ∧ (∃ z, |f z - p z| = E) ∧
      ∀ q ∈ S, ∀ E', (∀ z, |f z - q z| ≤ E') → E ≤ E' := by
  -- the space inside `C(Z)`
  let ι : S →ₗ[ℝ] C(Z, ℝ) := { toFun := fun g => ⟨g.1, hS g.1 g.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let R := LinearMap.range ι
  let F : C(Z, ℝ) := ⟨f, hf⟩
  haveI : FiniteDimensional ℝ R := inferInstance
  haveI : ProperSpace R := FiniteDimensional.proper ℝ R
  have lim : Filter.Tendsto (fun s : R => ‖F - s.1‖) (Filter.cocompact R) Filter.atTop := by
    have t := tendsto_norm_cocompact_atTop (E := R)
    refine Filter.tendsto_atTop_mono (fun s => ?_) (Filter.tendsto_atTop_add_const_right _ (-‖F‖) t)
    have := norm_sub_norm_le s.1 F
    rw [norm_sub_rev] at this
    have e : ‖s‖ = ‖s.1‖ := rfl
    rw [e]; linarith
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := Continuous.exists_forall_le (by fun_prop : Continuous fun s : R => ‖F - s.1‖) lim
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Z)) (hf.sub (hS p.1 p.2)).abs.continuousOn
  have mx : ∀ y, |f y - p.1 y| ≤ |f z - p.1 z| := fun y => hz (Set.mem_univ y)
  refine ⟨p.1, p.2, |f z - p.1 z|, mx, ⟨z, rfl⟩, fun q hq E' hE' => ?_⟩
  have a := hp ⟨ι ⟨q, hq⟩, ⟨q, hq⟩, rfl⟩
  have b : ‖F - ι ⟨q, hq⟩‖ ≤ E' :=
    (ContinuousMap.norm_le _ ((abs_nonneg _).trans (hE' z))).mpr fun y => hE' y
  have c : |f z - p.1 z| ≤ ‖F - ι p‖ := (F - ι p).norm_coe_le_norm z
  exact c.trans (a.trans b)

/-- The certificate of optimality. -/
theorem exists_certificate [Nonempty Z] {f : Z → ℝ} (hf : Continuous f) {S : Submodule ℝ (Z → ℝ)} [Module.Finite ℝ S]
    (hS : ∀ g ∈ S, Continuous g) (hfS : f ∉ S) : ∃ p ∈ S, ∃ E > 0, (∀ z, |f z - p z| ≤ E) ∧
      (∀ q ∈ S, ∀ E', (∀ z, |f z - q z| ≤ E') → E ≤ E') ∧
      ∃ (R : Finset Z) (ω : Z → ℝ), R.card ≤ Module.finrank ℝ S + 1 ∧ (∀ z ∈ R, ω z ≠ 0) ∧
        (∀ z ∈ R, f z - p z = ω z / |ω z| * E) ∧ ∑ z ∈ R, |ω z| = 2 ∧ ∀ g ∈ S, ∑ z ∈ R, ω z * g z = 0 := by
  classical
  obtain ⟨p, pS, E, h1, ⟨z₀, hz₀⟩, h3⟩ := exists_best hf hS
  have E0 : 0 < E := by
    have a : 0 ≤ E := (abs_nonneg _).trans (h1 z₀)
    refine a.lt_of_ne fun e => hfS ?_
    have : f = p := by
      ext z; have := h1 z; rw [← e] at this; linarith [abs_nonpos_iff.mp this]
    rw [this]; exact pS
  refine ⟨p, pS, E, E0, h1, h3, ?_⟩
  set e : Z → ℝ := fun z => f z - p z with he
  have ec : Continuous e := hf.sub (hS p pS)
  let b := Module.finBasis ℝ S
  set N := Module.finrank ℝ S
  -- signed evaluations at the extremal points
  set φ : Z → Fin N → ℝ := fun z i => e z * (b i).1 z with hφ
  have φc : Continuous φ := continuous_pi fun i => ec.mul (hS _ (b i).2)
  set X : Set Z := {z | |e z| = E}
  have Xc : IsCompact X := (isClosed_eq ec.abs continuous_const).isCompact
  have zero : (0 : Fin N → ℝ) ∈ convexHull ℝ (φ '' X) := by
    by_contra h0
    obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (φ '' X))
      (compact_hull (Xc.image φc)).isClosed h0
    rw [map_zero] at hu
    -- a direction that improves the approximation
    set v : S := ∑ i, L (Pi.single i 1) • b i with hv
    have ev : ∀ z, v.1 z = ∑ i, L (Pi.single i 1) * (b i).1 z := by
      intro z; simp [hv, Finset.sum_apply]
    have Le : ∀ z, L (φ z) = e z * v.1 z := by
      intro z
      have : φ z = ∑ i, φ z i • (Pi.single i 1 : Fin N → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum, ev, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; simp only [hφ]; ring
    have pos : ∀ z, |e z| = E → u ≤ e z * v.1 z := fun z hz =>
      (Le z) ▸ (hL _ (subset_convexHull ℝ _ ⟨z, hz, rfl⟩)).le
    obtain ⟨V, hV⟩ := isCompact_univ.exists_bound_of_continuousOn (hS _ v.2).continuousOn
    -- compactness argument
    obtain ⟨s, s0, E', hE', hs⟩ : ∃ s > 0, ∃ E' < E, ∀ z, |e z - s * v.1 z| ≤ E' := by
      have vc := hS _ v.2
      obtain ⟨s₀, s0, hs⟩ := perturb_max ec (v := fun z => v.1 z - u / (2 * E ^ 2) * e z) (by fun_prop) E0 (U := 0) le_rfl h1
        (fun z hz => by
          have a := pos z hz
          have b : e z * e z = E ^ 2 := by rw [← abs_mul_abs_self, hz]; ring
          have : e z * (v.1 z - u / (2 * E ^ 2) * e z) = e z * v.1 z - u / 2 := by
            rw [mul_sub]; congr 1
            calc _ = u / (2 * E ^ 2) * (e z * e z) := by ring
              _ = u / 2 := by rw [b]; field_simp; ring
          rw [this, mul_zero]
          have key : ∀ t : ℝ, u ≤ t → -(t - u / 2) ≤ 0 := fun t ht => by linarith
          exact key _ a) (τ := u / (8 * E)) (by positivity)
      -- `e - s v = (1 - s c) e - s (v - c e)`
      set c := u / (2 * E ^ 2) with hc
      have c0 : 0 < c := by positivity
      refine ⟨min s₀ (1 / (2 * c)) / 2, by positivity, E - min s₀ (1 / (2 * c)) / 2 * (u / (8 * E)), by
        have : 0 < min s₀ (1 / (2 * c)) / 2 * (u / (8 * E)) := by positivity
        linarith, fun z => ?_⟩
      set s := min s₀ (1 / (2 * c)) / 2 with hs'
      have sp : 0 < s := by positivity
      have s1 : 2 * s ≤ s₀ := by rw [hs']; linarith [min_le_left s₀ (1 / (2 * c))]
      have s2 : 2 * s ≤ 1 / (2 * c) := by rw [hs']; linarith [min_le_right s₀ (1 / (2 * c))]
      have sc : s * c ≤ 1 / 4 := by rw [le_div_iff₀ (by positivity)] at s2; linarith
      have t1 : 0 < 1 - s * c := by linarith
      -- use step `s/(1 - s c) ≤ 2 s`
      have st : s / (1 - s * c) ≤ s₀ := by
        refine le_trans ?_ s1
        rw [div_le_iff₀ t1]; nlinarith
      have h := hs (s / (1 - s * c)) (by positivity) st z
      have id : e z - s * v.1 z = (1 - s * c) * (e z - s / (1 - s * c) * (v.1 z - c * e z)) := by
        field_simp; ring
      rw [id, abs_mul, abs_of_pos t1]
      refine (mul_le_mul_of_nonneg_left h t1.le).trans ?_
      have : (1 - s * c) * (E + s / (1 - s * c) * (0 + u / (8 * E))) = E - s * (c * E) + s * (u / (8 * E)) := by
        field_simp; ring
      rw [this]
      have cE : c * E = u / (2 * E) := by rw [hc]; field_simp; ring
      rw [cE]
      have : u / (2 * E) = 4 * (u / (8 * E)) := by field_simp; ring
      rw [this]
      have : 0 < s * (u / (8 * E)) := by positivity
      nlinarith
    have := h3 (p + s • v.1) (S.add_mem pS (S.smul_mem _ v.2)) E' fun z => by
      have := hs z
      simp only [he] at this
      convert this using 2; simp; ring
    linarith
  obtain ⟨ι, _, w, t, g1, g2, g3, g4, g5⟩ := eq_pos_convex_span_of_mem_convexHull zero
  choose r hrX hr using fun i => g1 ⟨i, rfl⟩
  have rinj : Function.Injective r := fun i j hij => g2.injective (by rw [← hr i, ← hr j, hij])
  have card : Fintype.card ι ≤ N + 1 := by
    refine g2.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
    exact (Submodule.finrank_le _).trans (by simp)
  set ω : Z → ℝ := fun z => 2 / E * ((Function.extend r t 0 z) * e z) with hω
  have ωr : ∀ i, ω (r i) = 2 / E * (t i * e (r i)) := fun i => by simp only [hω]; rw [rinj.extend_apply]
  have eabs : ∀ i, |e (r i)| = E := hrX
  have ω1 : ∀ i, |ω (r i)| = 2 * t i := by
    intro i
    rw [ωr, abs_mul, abs_mul, eabs, abs_of_pos (g3 i), abs_of_pos (by positivity)]; field_simp; ring
  refine ⟨univ.map ⟨r, rinj⟩, ω, by rw [card_map]; simpa using card, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := mem_map.mp hz
    exact abs_pos.mp (by show 0 < |ω (r i)|; rw [ω1]; linarith [g3 i])
  · intro z hz
    obtain ⟨i, -, rfl⟩ := mem_map.mp hz
    show e (r i) = ω (r i) / |ω (r i)| * E
    have := g3 i
    rw [ω1, ωr]; field_simp; ring
  · rw [sum_map]
    show ∑ i, |ω (r i)| = 2
    simp only [ω1]; rw [← mul_sum, g4, mul_one]
  · intro g hg
    rw [sum_map]
    show ∑ i, ω (r i) * g (r i) = 0
    have bas : ∀ j, ∑ i, t i * (e (r i) * (b j).1 (r i)) = 0 := by
      intro j
      have := congrFun g5 j
      rw [Finset.sum_apply] at this
      rw [Pi.zero_apply] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hr i]
    have gb : ∀ z, g z = ∑ j, (b.repr ⟨g, hg⟩ j) * (b j).1 z := by
      intro z
      have := congrArg (fun s : S => s.1 z) (b.sum_repr ⟨g, hg⟩)
      simp only [] at this
      rw [← this]; simp [Finset.sum_apply]
    simp only [ωr]
    have : ∀ i, 2 / E * (t i * e (r i)) * g (r i) = ∑ j, 2 / E * (b.repr ⟨g, hg⟩ j) * (t i * (e (r i) * (b j).1 (r i))) := by
      intro i; rw [gb, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_sum, bas, mul_zero]

end RheoOED
