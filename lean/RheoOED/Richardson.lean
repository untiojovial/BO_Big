import RheoOED.Law
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal nodes for Richardson extrapolation

Extrapolating to `0` from nodes `1 ≤ x_0 < ... < x_{n-1}` amplifies data errors by
`Λ = Σ_j ∏_{k≠j} |x_k/(x_k - x_j)|` and has a truncation error proportional to `∏ x_j`.
M. Krebsbach, B. Trauzettel and A. Calzona (Phys. Rev. A 106, 062436, 2022) proposed the "tilted Chebyshev
nodes" `x_j = 1 + s (1 - cos(jπ/n))` and showed that they are a critical point, up to an identity that
they checked numerically (`slope_node` in `Law.lean`). Here: they are the unique global minimiser.
The design result itself goes back to Huber (1975) and Huang and Studden (1988).
-/

open Finset
namespace RheoOED

variable {n : ℕ}

/-- Error amplification of the extrapolation to `0`. -/
noncomputable def amplification (x : Fin n → ℝ) : ℝ := ∑ j, ∏ k ∈ univ.erase j, |x k / (x k - x j)|

/-- `p log(p/q) + (1-p) log((1-p)/(1-q)) ≥ 0`, with equality only for `p = q`. -/
theorem kl_nonneg {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 ∧
      (p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) = 0 → p = q) := by
  have h1 : 0 < q / p := div_pos hq hp
  have h2 : 0 < (1 - q) / (1 - p) := div_pos (by linarith) (by linarith)
  have l1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1) hp.le
  have l2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) (by linarith : 0 ≤ 1 - p)
  have e1 : p * (q / p - 1) = q - p := by field_simp
  have e2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    have : 1 - p ≠ 0 := by linarith
    field_simp
  refine ⟨by linarith, fun e => ?_⟩
  by_contra hne
  have : q / p ≠ 1 := fun z => hne ((div_eq_one_iff_eq hp.ne').mp z).symm
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos h1 this) hp
  linarith

/-- Tangent inequality for one factor, in logarithmic coordinates. -/
theorem factor_tangent {u v u' v' : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u') (hv' : 0 < v')
    (hs : (u < v ∧ u' < v') ∨ (v < u ∧ v' < u')) :
    v' / (u' - v') * (Real.log (v / v') - Real.log (u / u')) ≤
        Real.log (|u / (u - v)| / |u' / (u' - v')|) ∧
      (Real.log (|u / (u - v)| / |u' / (u' - v')|) =
        v' / (u' - v') * (Real.log (v / v') - Real.log (u / u')) → v / u = v' / u') := by
  rw [Real.log_div hv.ne' hv'.ne', Real.log_div hu.ne' hu'.ne']
  rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
  · -- `u < v`: use `p = u'/v'`, `q = u/v`
    have d : 0 < v - u := by linarith
    have d' : 0 < v' - u' := by linarith
    obtain ⟨k, ke⟩ := kl_nonneg (p := u' / v') (q := u / v) (by positivity)
      ((div_lt_one hv').mpr h') (by positivity) ((div_lt_one hv).mpr h)
    have r1 : 1 - u / v = (v - u) / v := by field_simp
    have r2 : 1 - u' / v' = (v' - u') / v' := by field_simp
    have a1 : |u / (u - v)| = u / (v - u) := by
      rw [abs_div, abs_of_pos hu, abs_of_neg (by linarith)]; ring
    have a2 : |u' / (u' - v')| = u' / (v' - u') := by
      rw [abs_div, abs_of_pos hu', abs_of_neg (by linarith)]; ring
    have l1 : Real.log (u / v / (u' / v')) = Real.log u - Real.log v - (Real.log u' - Real.log v') := by
      rw [Real.log_div (div_pos hu hv).ne' (div_pos hu' hv').ne', Real.log_div hu.ne' hv.ne',
        Real.log_div hu'.ne' hv'.ne']
    have l2 : Real.log ((v - u) / v / ((v' - u') / v')) =
        Real.log (v - u) - Real.log v - (Real.log (v' - u') - Real.log v') := by
      rw [Real.log_div (div_pos d hv).ne' (div_pos d' hv').ne', Real.log_div d.ne' hv.ne',
        Real.log_div d'.ne' hv'.ne']
    have l3 : Real.log (u / (v - u) / (u' / (v' - u'))) =
        Real.log u - Real.log (v - u) - (Real.log u' - Real.log (v' - u')) := by
      rw [Real.log_div (div_pos hu d).ne' (div_pos hu' d').ne', Real.log_div hu.ne' d.ne',
        Real.log_div hu'.ne' d'.ne']
    rw [r1, r2, l1, l2] at k ke
    rw [a1, a2, l3, show u' - v' = -(v' - u') by ring, div_neg]
    set lu := Real.log u; set lv := Real.log v; set lu' := Real.log u'; set lv' := Real.log v'
    set ld := Real.log (v - u); set ld' := Real.log (v' - u')
    have key : u' / v' * (lu - lv - (lu' - lv')) + (v' - u') / v' * (ld - lv - (ld' - lv')) =
        (v' - u') / v' * (-(v' / (v' - u')) * (lv - lv' - (lu - lu')) - (lu - ld - (lu' - ld'))) := by
      field_simp; ring
    have pos : 0 < (v' - u') / v' := by positivity
    rw [key] at k ke
    constructor
    · by_contra q
      have := mul_pos pos (by linarith : 0 < -(v' / (v' - u')) * (lv - lv' - (lu - lu')) -
        (lu - ld - (lu' - ld')))
      linarith
    · intro e
      have := ke (by rw [e]; ring)
      rw [div_eq_div_iff hv'.ne' hv.ne'] at this
      rw [div_eq_div_iff hu.ne' hu'.ne']; linarith
  · -- `v < u`: use `p = v'/u'`, `q = v/u`
    have d : 0 < u - v := by linarith
    have d' : 0 < u' - v' := by linarith
    obtain ⟨k, ke⟩ := kl_nonneg (p := v' / u') (q := v / u) (by positivity)
      ((div_lt_one hu').mpr h') (by positivity) ((div_lt_one hu).mpr h)
    have r1 : 1 - v / u = (u - v) / u := by field_simp
    have r2 : 1 - v' / u' = (u' - v') / u' := by field_simp
    have a1 : |u / (u - v)| = u / (u - v) := abs_of_pos (by positivity)
    have a2 : |u' / (u' - v')| = u' / (u' - v') := abs_of_pos (by positivity)
    have l1 : Real.log (v / u / (v' / u')) = Real.log v - Real.log u - (Real.log v' - Real.log u') := by
      rw [Real.log_div (div_pos hv hu).ne' (div_pos hv' hu').ne', Real.log_div hv.ne' hu.ne',
        Real.log_div hv'.ne' hu'.ne']
    have l2 : Real.log ((u - v) / u / ((u' - v') / u')) =
        Real.log (u - v) - Real.log u - (Real.log (u' - v') - Real.log u') := by
      rw [Real.log_div (div_pos d hu).ne' (div_pos d' hu').ne', Real.log_div d.ne' hu.ne',
        Real.log_div d'.ne' hu'.ne']
    have l3 : Real.log (u / (u - v) / (u' / (u' - v'))) =
        Real.log u - Real.log (u - v) - (Real.log u' - Real.log (u' - v')) := by
      rw [Real.log_div (div_pos hu d).ne' (div_pos hu' d').ne', Real.log_div hu.ne' d.ne',
        Real.log_div hu'.ne' d'.ne']
    rw [r1, r2, l1, l2] at k ke
    rw [a1, a2, l3]
    set lu := Real.log u; set lv := Real.log v; set lu' := Real.log u'; set lv' := Real.log v'
    set ld := Real.log (u - v); set ld' := Real.log (u' - v')
    have key : v' / u' * (lv - lu - (lv' - lu')) + (u' - v') / u' * (ld - lu - (ld' - lu')) =
        (u' - v') / u' * (v' / (u' - v') * (lv - lv' - (lu - lu')) - (lu - ld - (lu' - ld'))) := by
      field_simp; ring
    have pos : 0 < (u' - v') / u' := by positivity
    rw [key] at k ke
    constructor
    · by_contra q
      have := mul_pos pos (by linarith : 0 < v' / (u' - v') * (lv - lv' - (lu - lu')) -
        (lu - ld - (lu' - ld')))
      linarith
    · intro e
      exact (ke (by rw [e]; ring)).symm

/-- Tangent bound for the amplification. -/
theorem amplification_tangent {x z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (px : ∀ i, 0 < x i) (pz : ∀ i, 0 < z i) :
    amplification z - (∏ i, z i) * ∑ k, Real.log (x k / z k) * slope z k ≤ amplification x ∧
      (amplification x = amplification z - (∏ i, z i) * ∑ k, Real.log (x k / z k) * slope z k →
        ∀ j k, k ≠ j → x j / x k = z j / z k) := by
  set L : Fin n → ℝ := fun k => Real.log (x k / z k) with hL
  set g : Fin n → ℝ := fun j => ∏ k ∈ univ.erase j, |z k / (z k - z j)| with hg
  set w : Fin n → Fin n → ℝ := fun j k => |x k / (x k - x j)| / |z k / (z k - z j)| with hw
  have side : ∀ j, ∀ k ∈ univ.erase j, (x k < x j ∧ z k < z j) ∨ (x j < x k ∧ z j < z k) := by
    intro j k hk
    rcases lt_or_gt_of_ne (ne_of_mem_erase hk) with q | q
    · exact Or.inl ⟨hx q, hz q⟩
    · exact Or.inr ⟨hx q, hz q⟩
  have nz : ∀ (y : Fin n → ℝ), StrictMono y → (∀ i, 0 < y i) → ∀ j, ∀ k ∈ univ.erase j,
      0 < |y k / (y k - y j)| := fun y hy py j k hk => abs_pos.mpr (div_ne_zero (py k).ne'
        (sub_ne_zero.mpr fun e => (ne_of_mem_erase hk) (hy.injective e)))
  have wp : ∀ j, ∀ k ∈ univ.erase j, 0 < w j k := fun j k hk =>
    div_pos (nz x hx px j k hk) (nz z hz pz j k hk)
  have gp : ∀ j, 0 < g j := fun j => prod_pos fun k hk => nz z hz pz j k hk
  have ft := fun j k (hk : k ∈ univ.erase j) =>
    factor_tangent (px k) (px j) (pz k) (pz j) (side j k hk)
  have fac : ∀ j, ∏ k ∈ univ.erase j, |x k / (x k - x j)| = g j * ∏ k ∈ univ.erase j, w j k := by
    intro j
    rw [hg, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    rw [hw, mul_div_cancel₀ _ (nz z hz pz j k hk).ne']
  have ge : ∀ j, 1 + ∑ k ∈ univ.erase j, Real.log (w j k) ≤ ∏ k ∈ univ.erase j, w j k := by
    intro j
    have p0 : 0 < ∏ k ∈ univ.erase j, w j k := prod_pos (wp j)
    have := Real.log_le_sub_one_of_pos p0
    rw [Real.log_prod _ _ fun k hk => (wp j k hk).ne'] at this
    linarith
  have ge2 : ∀ j, ∑ k ∈ univ.erase j, z j / (z k - z j) * (L j - L k) ≤
      ∑ k ∈ univ.erase j, Real.log (w j k) := fun j => sum_le_sum fun k hk => (ft j k hk).1
  have gz : ∀ j, g j * z j = (∏ i, z i) * nodeWeight z j := by
    intro j
    have : g j = (∏ k ∈ univ.erase j, z k) * nodeWeight z j := by
      unfold nodeWeight
      rw [hg, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      rw [abs_div, abs_of_pos (pz k), abs_sub_comm, div_eq_mul_inv]
    rw [this, ← mul_prod_erase univ z (mem_univ j)]; ring
  have key : amplification z - (∏ i, z i) * ∑ k, L k * slope z k =
      ∑ j, g j * (1 + ∑ k ∈ univ.erase j, z j / (z k - z j) * (L j - L k)) := by
    have e1 : ∀ j, ∑ k ∈ univ.erase j, z j / (z k - z j) * (L j - L k) =
        ∑ k, z j / (z k - z j) * (L j - L k) := by
      intro j; rw [← add_sum_erase univ _ (mem_univ j)]; simp
    have e2 : ∑ k, L k * slope z k = -∑ j, ∑ k, nodeWeight z j * (L j - L k) / (z k - z j) := by
      have s1 : ∑ k, L k * slope z k =
          (∑ k, ∑ j, nodeWeight z j * L k / (z k - z j)) +
          ∑ k, ∑ j, nodeWeight z k * L k / (z k - z j) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        unfold slope
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [s1, sum_comm (s := univ) (t := univ) (f := fun k j => nodeWeight z j * L k / (z k - z j)),
        ← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← neg_sub (z k) (z j), div_neg]; ring
    rw [e2]
    unfold amplification
    rw [mul_neg, sub_neg_eq_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [e1, mul_add, mul_one, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have := gz j
    calc (∏ i, z i) * (nodeWeight z j * (L j - L k) / (z k - z j)) =
          ((∏ i, z i) * nodeWeight z j) * ((L j - L k) / (z k - z j)) := by ring
      _ = _ := by rw [← this]; ring
  have term : ∀ j, g j * (1 + ∑ k ∈ univ.erase j, z j / (z k - z j) * (L j - L k)) ≤
      ∏ k ∈ univ.erase j, |x k / (x k - x j)| := fun j => by
    rw [fac j]; exact mul_le_mul_of_nonneg_left (by linarith [ge j, ge2 j]) (gp j).le
  refine ⟨by rw [key]; exact sum_le_sum fun j _ => term j, fun e j k hk => ?_⟩
  rw [key] at e
  have e' := (sum_eq_sum_iff_of_le fun j _ => term j).mp e.symm j (mem_univ _)
  rw [fac j] at e'
  have e'' := mul_left_cancel₀ (gp j).ne' e'
  have eq : ∑ k ∈ univ.erase j, z j / (z k - z j) * (L j - L k) =
      ∑ k ∈ univ.erase j, Real.log (w j k) := le_antisymm (ge2 j) (by linarith [ge j])
  have := (sum_eq_sum_iff_of_le fun k hk => (ft j k hk).1).mp eq k (mem_erase.mpr ⟨hk, mem_univ _⟩)
  exact (ft j k (mem_erase.mpr ⟨hk, mem_univ _⟩)).2 this.symm

/-- **Optimality of the tilted Chebyshev nodes.** Among all nodes `1 ≤ x_0 < ... < x_{n-1}` whose error
amplification is at most that of `z_j = 1 + s (1 - cos(jπ/n))`, the product `∏ x_j` is smallest for
`x = z`, and only there. -/
theorem tilted_chebyshev_optimal (hn : 0 < n) {s : ℝ} (hs : 0 < s) (x : Fin n → ℝ)
    (hx : StrictMono x) (h1 : 1 ≤ x ⟨0, hn⟩)
    (hΛ : amplification x ≤ amplification fun j : Fin n => 1 + s * (1 - Real.cos (j * Real.pi / n))) :
    ∏ j : Fin n, (1 + s * (1 - Real.cos (j * Real.pi / n))) ≤ ∏ j, x j ∧
      (∏ j, x j = ∏ j : Fin n, (1 + s * (1 - Real.cos (j * Real.pi / n))) →
        ∀ j : Fin n, x j = 1 + s * (1 - Real.cos (j * Real.pi / n))) := by
  set z : Fin n → ℝ := fun j => 1 + pattern n s j with hz
  have hz' : (fun j : Fin n => 1 + s * (1 - Real.cos (j * Real.pi / n))) = z := rfl
  have goal' : ∏ j : Fin n, (1 + s * (1 - Real.cos (j * Real.pi / n))) = ∏ j, z j := rfl
  rw [hz'] at hΛ
  rw [goal']
  have mz : StrictMono z := fun i j hij => by
    have := pattern_mono (n := n) hs hij; simp only [hz]; linarith
  have z0 : z ⟨0, hn⟩ = 1 := by simp [hz, pattern]
  have le0 : ∀ (y : Fin n → ℝ), StrictMono y → ∀ i, y ⟨0, hn⟩ ≤ y i := fun y hy i =>
    hy.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have pz : ∀ i, 0 < z i := fun i => by have := le0 z mz i; rw [z0] at this; linarith
  have px : ∀ i, 0 < x i := fun i => by have := le0 x hx i; linarith
  have weq : ∀ j, nodeWeight z j = nodeWeight (pattern n s) j := fun j => by
    unfold nodeWeight; exact prod_congr rfl fun k _ => by simp only [hz]; congr 2; ring
  have seq : ∀ k, slope z k = slope (pattern n s) k := fun k => by
    unfold slope
    exact sum_congr rfl fun j _ => by rw [weq, weq]; congr 1; simp only [hz]; ring
  set κ : ℝ := 2 ^ (n - 1) / s ^ n with hκ
  have κ0 : 0 < κ := by positivity
  have sl : ∀ k : Fin n, k ≠ ⟨0, hn⟩ → slope z k = κ := by
    intro k hk
    rw [seq, pattern_slope hs, slope_node k fun e => hk (Fin.ext e), hκ]; ring
  have sl0 : slope z ⟨0, hn⟩ = -((n : ℝ) - 1) * κ := by
    have e := slope_sum z
    rw [← add_sum_erase univ _ (mem_univ ⟨0, hn⟩), sum_congr rfl fun k hk => sl k (ne_of_mem_erase hk),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.succ_le_of_lt hn)] at e
    push_cast at e; linarith
  set L : Fin n → ℝ := fun k => Real.log (x k / z k) with hL
  have lin : ∑ k, L k * slope z k = κ * ∑ k, L k - n * κ * L ⟨0, hn⟩ := by
    rw [← add_sum_erase univ _ (mem_univ ⟨0, hn⟩), ← add_sum_erase univ L (mem_univ ⟨0, hn⟩), sl0,
      sum_congr rfl fun k hk => by rw [sl k (ne_of_mem_erase hk)], ← sum_mul]
    ring
  have Pz : 0 < ∏ i, z i := prod_pos fun i _ => pz i
  have Px : 0 < ∏ i, x i := prod_pos fun i _ => px i
  have sumL : ∑ k, L k = Real.log (∏ i, x i) - Real.log (∏ i, z i) := by
    rw [Real.log_prod _ _ fun i _ => (px i).ne', Real.log_prod _ _ fun i _ => (pz i).ne',
      ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => Real.log_div (px k).ne' (pz k).ne'
  have L0 : 0 ≤ L ⟨0, hn⟩ := by
    simp only [hL, z0, div_one]; exact Real.log_nonneg h1
  obtain ⟨t, te⟩ := amplification_tangent hx mz px pz
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have t' : 0 ≤ (∏ i, z i) * (κ * ∑ k, L k - n * κ * L ⟨0, hn⟩) := by
    rw [← lin]; linarith
  have t2 : 0 ≤ κ * (∑ k, L k - n * L ⟨0, hn⟩) := by
    have := nonneg_of_mul_nonneg_right t' Pz; linarith
  have t3 := nonneg_of_mul_nonneg_right t2 κ0
  have t4 : 0 ≤ n * L ⟨0, hn⟩ := by positivity
  refine ⟨(Real.log_le_log_iff Pz Px).mp (by linarith), fun e => ?_⟩
  have S0 : ∑ k, L k = 0 := by rw [sumL, e, sub_self]
  have L0' : L ⟨0, hn⟩ = 0 := by
    have : n * L ⟨0, hn⟩ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left nn.ne'
  have lin0 : ∑ k, L k * slope z k = 0 := by rw [lin, S0, L0']; ring
  have x0 : x ⟨0, hn⟩ = 1 := by
    simp only [hL, z0, div_one] at L0'
    rcases Real.log_eq_zero.mp L0' with q | q | q <;> linarith
  have r := te (by
    have : ∑ k, Real.log (x k / z k) * slope z k = 0 := lin0
    rw [this] at t ⊢; linarith)
  intro j
  show x j = z j
  by_cases q : (⟨0, hn⟩ : Fin n) = j
  · rw [← q, x0, z0]
  · have := r j ⟨0, hn⟩ q
    rwa [x0, z0, div_one, div_one] at this

end RheoOED
