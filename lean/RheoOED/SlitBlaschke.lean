import RheoOED.SlitValues
import RheoOED.BlaschkeCompare
/-!
# Blaschke products that are small on a slit

For every `n ≥ 1` there is a Blaschke product with at most `n` zeros, all in `[-c,c]`, that is at most
`C e^{-nV}` on `[-c,c]` and at least `C⁻¹ e^{-(1-γ(v)) nV}` at every `v ∈ (c,1)`.
-/
open Polynomial Finset
namespace RheoOED

variable {c : ℝ}

theorem final_step {V A B C₀ K g q : ℝ} (q0 : 0 < q) (q1 : q ≤ 1) (pos : 0 < B)
    (b2 : Real.exp A / 2 ≤ Real.exp (V + C₀ + 2 * K) * B) (h : -C₀ ≤ A - g * V) :
    Real.exp (g * V - V) ≤ 2 / q * Real.exp (2 * C₀ + 2 * K) * B := by
  have b3 : Real.exp (g * V - V) ≤ 2 * Real.exp (2 * C₀ + 2 * K) * B := by
    have h2 : Real.exp (g * V - V) ≤ Real.exp A * Real.exp (C₀ - V) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp A * Real.exp (C₀ - V) ≤
        (2 * (Real.exp (V + C₀ + 2 * K) * B)) * Real.exp (C₀ - V) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h4 : Real.exp (V + C₀ + 2 * K) * Real.exp (C₀ - V) = Real.exp (2 * C₀ + 2 * K) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ _ := h2.trans h3
      _ = 2 * (Real.exp (V + C₀ + 2 * K) * Real.exp (C₀ - V)) * B := by ring
      _ = _ := by rw [h4]
  refine b3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) pos.le)
  rw [le_div_iff₀ q0]; linarith

/-- **Blaschke products that are small on the slit.** -/
theorem slit_blaschke (h0 : 0 < c) (h1 : c < 1) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (m : ℕ) (r : Fin m → ℝ), m ≤ n ∧ (∀ i, r i ∈ Set.Icc (-c) c) ∧
      (∀ u ∈ Set.Icc (-c) c, |∏ i, (u - r i) / (1 - r i * u)| ≤ C * Real.exp (-(n * slitV c))) ∧
      ∀ v, c < v → v < 1 → Real.exp (slitG c v * (n * slitV c) - n * slitV c) ≤
        C * ∏ i, (v - r i) / (1 - r i * v) := by
  obtain ⟨C₀, C0, S1, S2⟩ := modulus_sum h0 h1
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have c2 : 0 < 1 - c ^ 2 := by nlinarith
  -- the sum of the slits
  set K := c * (1 - c)⁻¹ with hK
  have K0 : 0 ≤ K := mul_nonneg h0.le (inv_nonneg.2 (by linarith))
  have sumK : ∀ s : Finset ℕ, ∑ i ∈ s, slitSeq c i ≤ K := fun s => by
    calc _ ≤ ∑ i ∈ s, c * c ^ i := sum_le_sum fun i _ => by
          have := (slitSeq_mem h0 h1 i).2.2; rwa [pow_succ, mul_comm] at this
      _ ≤ K := by
          rw [← mul_sum, hK, ← tsum_geometric_of_lt_one h0.le h1]
          exact mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one h0.le h1).sum_le_tsum s fun i _ => by positivity) h0.le
  refine ⟨2 / (1 - c ^ 2) * Real.exp (2 * C₀ + 2 * K), by positivity, fun n hn => ?_⟩
  set s := n.bitIndices.toFinset
  have hs : ∑ i ∈ s, 2 ^ i = n := Finset.twoPowSum_toFinset_bitIndices n
  have sne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hs; simp at hs; omega
  obtain ⟨P, D, dP, H⟩ := slit_poly h0 h1 s
  rw [hs] at dP
  have S1' := abs_le.1 (S1 s); rw [hs] at S1'
  set V := (n : ℝ) * slitV c with hV
  have pick := fun u => exists_root (c := c) h0 u
  have hD : ∀ u : ℂ, ‖u‖ ≤ 1 → D.eval u ≠ 0 := fun u hu => by
    obtain ⟨σ, hσ, -, -⟩ := pick u
    exact (H u σ hu hσ).1
  have circ : ∀ u : ℂ, ‖u‖ = 1 → (1 - c ^ 2) / 2 * Real.exp (V - C₀) ≤ ‖P.eval u / D.eval u‖ ∧
      ‖P.eval u / D.eval u‖ ≤ Real.exp (V + C₀ + 2 * K) := fun u hu => by
    obtain ⟨σ, hσ, g, -⟩ := pick u
    obtain ⟨-, X0, e⟩ := H u σ hu.le hσ
    have B := Xseq_circle h0 h1 hu hσ g
    have G := fun i => (Xseq_ge h0 h1 hu.le hσ g i).1
    rw [e]
    set X := ∏ i ∈ s, Xseq c ((u + σ) / c) i
    have R0 : 0 < ‖X‖ := norm_pos_iff.2 X0
    have lR : Real.log ‖X‖ = ∑ i ∈ s, Real.log ‖Xseq c ((u + σ) / c) i‖ := by
      rw [norm_prod, Real.log_prod _ _ fun i _ => (lt_of_lt_of_le one_pos (G i)).ne']
    have l1 : V - C₀ ≤ Real.log ‖X‖ := by
      rw [lR]; have := sum_le_sum fun i (_ : i ∈ s) => (B i).2.1; linarith [S1'.1]
    have l2 : Real.log ‖X‖ ≤ V + C₀ + 2 * K := by
      rw [lR]; have := sum_le_sum fun i (_ : i ∈ s) => (B i).2.2
      rw [sum_add_distrib, ← mul_sum] at this; linarith [S1'.2, sumK s]
    have E1 : Real.exp (V - C₀) ≤ ‖X‖ := by rw [← Real.exp_log R0]; exact Real.exp_le_exp.2 l1
    have E2 : ‖X‖ ≤ Real.exp (V + C₀ + 2 * K) := by
      rw [← Real.exp_log R0]; exact Real.exp_le_exp.2 l2
    have big : 1 / c ≤ ‖X‖ := by
      obtain ⟨j, hj⟩ := sne
      rw [norm_prod, ← mul_prod_erase s _ hj]
      have a1 : 1 / c ≤ ‖Xseq c ((u + σ) / c) j‖ := by
        obtain ⟨a, b, d⟩ := slitSeq_mem h0 h1 j
        exact (one_div_le_one_div_of_le a (d.trans (pow_le_of_le_one h0.le h1.le (by omega)))).trans (B j).1
      have a2 : 1 ≤ ∏ i ∈ s.erase j, ‖Xseq c ((u + σ) / c) i‖ := by
        have := prod_le_prod (s := s.erase j) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun i _ => G i
        simpa using this
      calc 1 / c = 1 / c * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul a1 a2 zero_le_one (norm_nonneg _)
    have inv : ‖X‖⁻¹ ≤ c ^ 2 * ‖X‖ := by
      rw [inv_le_iff_one_le_mul₀ R0]
      rw [div_le_iff₀ h0] at big
      nlinarith
    rw [jk, norm_div]
    have n2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [n2]
    have t1 := norm_add_le X X⁻¹
    have t2 := norm_sub_norm_le X (-X⁻¹)
    rw [norm_neg, sub_neg_eq_add] at t2
    rw [norm_inv] at t1 t2
    have c3 : c ^ 2 * ‖X‖ ≤ ‖X‖ := by nlinarith
    constructor
    · nlinarith
    · linarith
  have P0 : P ≠ 0 := by
    rintro rfl
    have := (circ 1 (by simp)).1
    simp at this
    have := mul_pos (half_pos c2) (Real.exp_pos (V - C₀)); linarith
  set Rt := P.roots.filter fun r => ‖r‖ ≤ 1 with hRt
  have hRtm : ∀ r ∈ Rt, r = (r.re : ℂ) ∧ r.re ∈ Set.Icc (-c) c := fun r hr => by
    obtain ⟨a, b⟩ := Multiset.mem_filter.1 hr
    obtain ⟨σ, hσ, g, alt⟩ := pick r
    rcases alt with alt | ⟨t, ht, rfl⟩
    · exfalso
      obtain ⟨-, X0, e⟩ := H r σ b hσ
      have G := fun i => (Xseq_ge h0 h1 b hσ g i).2 alt
      rw [show P.eval r = 0 from (mem_roots P0).1 a, zero_div, jk] at e
      have big : 1 < ‖∏ i ∈ s, Xseq c ((r + σ) / c) i‖ := by
        rw [norm_prod]
        obtain ⟨j, hj⟩ := sne
        have := prod_lt_prod_of_nonempty (s := s) (f := fun _ => (1 : ℝ)) (fun _ _ => one_pos)
          (fun i _ => G i) ⟨j, hj⟩
        simpa using this
      set X := ∏ i ∈ s, Xseq c ((r + σ) / c) i
      have : X = -X⁻¹ := by linear_combination -2 * e
      have h2 := congrArg norm this
      rw [norm_neg, norm_inv] at h2
      have := inv_lt_one_of_one_lt₀ big
      linarith
    · simpa using ht
  obtain ⟨L, hL⟩ : ∃ L : List ℝ, (L : Multiset ℝ) = Rt.map Complex.re := ⟨_, Multiset.coe_toList _⟩
  have Lm : ∀ x ∈ L, x ∈ Set.Icc (-c) c := fun x hx => by
    have : x ∈ Rt.map Complex.re := by rw [← hL]; exact hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 this
    exact (hRtm r hr).2
  have Bl : ∀ u : ℝ, ‖(Rt.map fun r => ((u : ℂ) - r) / (1 - (starRingEnd ℂ) r * u)).prod‖ =
      |∏ i : Fin L.length, (u - L.get i) / (1 - L.get i * u)| := fun u => by
    have e1 : ∏ i : Fin L.length, (u - L.get i) / (1 - L.get i * u) =
        (Rt.map fun r => (u - r.re) / (1 - r.re * u)).prod := by
      have := Fin.prod_univ_fun_getElem L (fun x => (u - x) / (1 - x * u))
      calc _ = (L.map fun x => (u - x) / (1 - x * u)).prod := this
        _ = ((L : Multiset ℝ).map fun x => (u - x) / (1 - x * u)).prod := by
            rw [Multiset.map_coe, Multiset.prod_coe]
        _ = _ := by rw [hL, Multiset.map_map]; rfl
    have e2 : (Rt.map fun r => ((u : ℂ) - r) / (1 - (starRingEnd ℂ) r * u)).prod =
        (((Rt.map fun r => (u - r.re) / (1 - r.re * u)).prod : ℝ) : ℂ) := by
      have := map_multiset_prod Complex.ofRealHom (Rt.map fun r => (u - r.re) / (1 - r.re * u))
      rw [show (((Rt.map fun r => (u - r.re) / (1 - r.re * u)).prod : ℝ) : ℂ) = _ from this,
        Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r hr => ?_
      have h := (hRtm r hr).1
      conv_lhs => rw [h]
      simp
    rw [e1, e2, Complex.norm_real, Real.norm_eq_abs]
  have m0 : 0 < (1 - c ^ 2) / 2 * Real.exp (V - C₀) := by positivity
  have cmp := blaschke_compare P0 hD m0 circ
  refine ⟨L.length, L.get, ?_, fun i => Lm _ (List.get_mem _ _), fun u hu => ?_, fun v hv hv1 => ?_⟩
  · have : L.length = Multiset.card Rt := by
      rw [← Multiset.coe_card, hL, Multiset.card_map]
    rw [this]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans ((card_roots' P).trans dP)
  · have nu : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2]
    obtain ⟨σ, hσ, b1⟩ := slit_value h0 h1 hu s
    rw [← (H u σ nu hσ).2.2] at b1
    have b2 := (cmp u nu).1.trans b1
    rw [Bl u] at b2
    have b3 : |∏ i : Fin L.length, (u - L.get i) / (1 - L.get i * u)| ≤
        2 / (1 - c ^ 2) * Real.exp (C₀ - V) := by
      have : 2 / (1 - c ^ 2) * Real.exp (C₀ - V) = ((1 - c ^ 2) / 2 * Real.exp (V - C₀))⁻¹ := by
        rw [mul_inv, inv_div, ← Real.exp_neg, neg_sub]
      rw [this, ← one_div, le_div_iff₀ m0, mul_comm]; exact b2
    refine b3.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  · have v0 := h0.trans hv
    have nv : ‖(v : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg v0.le]; exact hv1.le
    obtain ⟨σ, hσ, b1⟩ := point_value h0 h1 hv hv1 s
    rw [← (H v σ nv hσ).2.2] at b1
    have S2' := (abs_le.1 (S2 v hv hv1 s)).1
    rw [hs, ← hV] at S2'
    have b2 := b1.trans (cmp v nv).2
    have pos : 0 < ∏ i : Fin L.length, (v - L.get i) / (1 - L.get i * v) := prod_pos fun i _ => by
      have := Lm _ (List.get_mem L i)
      refine div_pos (by linarith [this.2]) ?_
      nlinarith [this.1, this.2]
    rw [Bl v, abs_of_pos pos] at b2
    exact final_step c2 (by nlinarith) pos b2 S2'
end RheoOED
