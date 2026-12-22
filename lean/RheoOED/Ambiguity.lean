import RheoOED.Material
import RheoOED.Alternation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Exact ambiguity, without noise and with small noise (Theorems 1, 2 and 4 of the paper)

* `exact_ambiguity`: with `H = Σ h(ω_j)` the largest difference of permanent fraction between two
  materials whose readings differ by at most `2ε` is `1/cosh²H + 2ε‖g‖₁`, for all small `ε`, and never
  more than that; `g` are the coefficients of the extremal rule.
* `closed_form`: the case `ε = 0`, i.e. `Δ₀ = sech²H`.
* `affine_rule_optimal`: the affine rule errs by at most `Δ/2`, and no other rule does better.
-/

open MeasureTheory Finset
namespace RheoOED

variable {n : ℕ}

/-- The linear map sending node weights to (mass on even nodes, mass on odd nodes, readings). -/
noncomputable def readout (ω : Fin n → ℝ) (x : ℕ → ℝ) :
    (Fin (2 * n + 2) → ℝ) →ₗ[ℝ] (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) where
  toFun d := (∑ i, if Even i.val then d i else 0, ∑ i, if Even i.val then 0 else d i,
    fun j => ∑ i, d i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2)),
    fun j => ∑ i, d i * (ω j * x i / (x i ^ 2 + ω j ^ 2)))
  map_add' d e := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · simp only [Prod.fst_add, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib, add_mul]
    · simp only [Prod.snd_add, Pi.add_apply, ← sum_add_distrib, add_mul]
  map_smul' t d := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sum,
        RingHom.id_apply]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sum,
        RingHom.id_apply, mul_assoc]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc]

/-- Zero total mass and zero readings force alternating signs. -/
theorem readout_sign (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j) (inj : Function.Injective ω)
    (x : ℕ → ℝ) (hx : ∀ i < 2 * n + 1, x i < x (i + 1)) (d : Fin (2 * n + 2) → ℝ) (m : ℝ)
    (hd : readout ω x d = (m, -m, 0, 0)) :
    ∀ i : Fin (2 * n + 2), ∃ C : ℝ, 0 < C ∧ d i = (-1) ^ i.val * C * d 0 := by
  have e0 : (∑ i : Fin (2 * n + 2), if Even i.val then d i else 0) = m := congrArg Prod.fst hd
  have e1 : (∑ i : Fin (2 * n + 2), if Even i.val then 0 else d i) = -m :=
    congrArg (fun z => z.2.1) hd
  have e2 : ∀ j, ∑ i, d i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2)) = 0 := fun j =>
    congrFun (congrArg (fun z => z.2.2.1) hd) j
  have e3 : ∀ j, ∑ i, d i * (ω j * x i / (x i ^ 2 + ω j ^ 2)) = 0 := fun j =>
    congrFun (congrArg (fun z => z.2.2.2) hd) j
  set d' : ℕ → ℝ := fun i => if hi : i < 2 * n + 2 then d ⟨i, hi⟩ else 0 with hd'
  have dd : ∀ i : Fin (2 * n + 2), d' i = d i := fun i => by simp [hd', i.2]
  have w := weights_sign d' (weights_alternate ω hω inj x hx d' (by
      rw [← Fin.sum_univ_eq_sum_range]
      have : ∑ i : Fin (2 * n + 2), d' i = (∑ i : Fin (2 * n + 2), if Even i.val then d i else 0) +
          ∑ i : Fin (2 * n + 2), if Even i.val then 0 else d i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [dd]; split_ifs <;> simp
      rw [this, e0, e1]; ring)
    (fun j => by
      rw [← Fin.sum_univ_eq_sum_range (fun i => d' i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2)))]
      rw [← e2 j]; exact sum_congr rfl fun i _ => by rw [dd])
    (fun j => by
      rw [← Fin.sum_univ_eq_sum_range (fun i => d' i * (ω j * x i / (x i ^ 2 + ω j ^ 2)))]
      rw [← e3 j]; exact sum_congr rfl fun i _ => by rw [dd]))
  intro i
  obtain ⟨C, hC, e⟩ := w i.val (by omega)
  exact ⟨C, hC, by rw [← dd i, e, ← dd 0]; rfl⟩

theorem readout_surjective (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j) (inj : Function.Injective ω)
    (x : ℕ → ℝ) (hx : ∀ i < 2 * n + 1, x i < x (i + 1)) : Function.Surjective (readout ω x) := by
  have fr : Module.finrank ℝ (Fin (2 * n + 2) → ℝ) =
      Module.finrank ℝ (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) := by
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; ring
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fr).mp ?_
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hs := readout_sign ω hω inj x hx d 0 (by rw [hd]; simp; rfl)
  choose C hC e using hs
  have e0 : (∑ i : Fin (2 * n + 2), if Even i.val then d i else 0) = 0 := congrArg Prod.fst hd
  have f : (∑ i : Fin (2 * n + 2), if Even i.val then C i else 0) * d 0 = 0 := by
    refine Eq.trans ?_ e0
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with q
    · rw [e i, q.neg_one_pow]; ring
    · simp
  have pos : 0 < ∑ i : Fin (2 * n + 2), if Even i.val then C i else 0 := by
    refine sum_pos' (fun i _ => by split_ifs; exacts [(hC i).le, le_rfl]) ⟨0, mem_univ _, ?_⟩
    simpa using hC 0
  have z : d 0 = 0 := (mul_eq_zero.mp f).resolve_left pos.ne'
  funext i
  rw [e i, z]; simp

/-- Core construction. -/
theorem exact_core {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j)
    (inj : Function.Injective ω) : ∃ (c : ℝ) (α β : Fin n → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      comb ω c α β 0 = Real.cosh (∑ j, h a b (ω j)) ^ 2 ∧
      (∀ r, a ≤ r → r ≤ b → 0 ≤ comb ω c α β r ∧ comb ω c α β r ≤ 1) ∧
      ∀ ε, 0 ≤ ε → ε ≤ ε₀ →
        (1 + 2 * ε * ∑ j, (|α j| + |β j|)) / Real.cosh (∑ j, h a b (ω j)) ^ 2 ∈
          ambiguitySet a b ω ε := by
  obtain ⟨p, pd, p1, p0⟩ := exists_extremal ha hab univ ω fun j _ => hω j
  obtain ⟨c, α, β, e⟩ := partial_fractions univ ω (fun j _ => hω j) inj.injOn p pd
  set M := Real.cosh (∑ j, h a b (ω j)) ^ 2 with hM
  have M0 : 0 < M := by have := Real.cosh_pos (∑ j, h a b (ω j)); positivity
  have k0 : comb ω c α β 0 = M := by rw [← p0, e 0]; rfl
  have kr : ∀ r, a ≤ r → r ≤ b → comb ω c α β r = Real.cos (∑ j, ph a b (ω j) r) ^ 2 :=
    fun r h1 h2 => by rw [← p1 r h1 h2, e r]; rfl
  -- nodes
  obtain ⟨y, hy1, hy2⟩ := exists_nodes (c := Real.pi / 2) (by positivity) hab.le
    (fun r => ∑ j, ph a b (ω j) r) (continuous_finset_sum _ fun j _ => ph_cont (hω j)) (2 * n)
    (sum_eq_zero fun j _ => ph_a hab (hω j))
    (by show ∑ j, ph a b (ω j) b = _
        rw [sum_congr rfl fun j _ => ph_b hab (hω j)]; simp; ring)
  set x : ℕ → ℝ := fun i => if i = 0 then 0 else y (i - 1) with hx
  have x0 : x 0 = 0 := by simp [hx]
  have xs : ∀ k, x (k + 1) = y k := fun k => by simp [hx]
  have xm : ∀ i < 2 * n + 1, x i < x (i + 1) := by
    intro i hi
    rcases i with _ | k
    · rw [x0, xs]; exact ha.trans_le (hy1 0 (by omega)).1
    · rw [xs, xs]; exact hy2 k (by omega)
  have xab : ∀ i : Fin (2 * n + 2), i.val ≠ 0 → a ≤ x i ∧ x i ≤ b := by
    intro i hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have := hy1 k (by have := i.2; omega)
    rw [hk, Nat.succ_eq_add_one, xs]; exact ⟨this.1, this.2.1⟩
  have kv : ∀ i : Fin (2 * n + 2), i.val ≠ 0 →
      comb ω c α β (x i) = if Even i.val then 0 else 1 := by
    intro i hi
    rw [kr _ (xab i hi).1 (xab i hi).2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have h3 := (hy1 k (by have := i.2; omega)).2.2
    simp only at h3
    rw [hk, Nat.succ_eq_add_one, xs, h3]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : ¬ Even (k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨t, by omega⟩
      rw [if_neg this, ht, show ((t + t : ℕ) : ℝ) * (Real.pi / 2) = t * Real.pi by push_cast; ring,
        Real.cos_sq']
      simp [Real.sin_nat_mul_pi]
    · have : Even (k + 1) := ⟨t + 1, by omega⟩
      rw [if_pos this, ht, show ((2 * t + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + t * Real.pi by
        push_cast; ring, Real.cos_sq', Real.sin_add]
      have : Real.cos (t * Real.pi) ^ 2 = 1 := by
        rw [Real.cos_sq']; simp [Real.sin_nat_mul_pi]
      simp [this]
  -- noise-free weights and the correction for noise
  have sur := readout_surjective ω hω inj x xm
  obtain ⟨σ, hσ⟩ := sur (1, -1, 0, 0)
  obtain ⟨δ, hδ⟩ := sur (0, 0, fun j => 2 * SignType.sign (α j), fun j => 2 * SignType.sign (β j))
  have hs := readout_sign ω hω inj x xm σ 1 hσ
  choose C hC eC using hs
  have s0 : 0 < σ 0 := by
    have e0 : (∑ i : Fin (2 * n + 2), if Even i.val then σ i else 0) = 1 := congrArg Prod.fst hσ
    by_contra q
    have q' : σ 0 ≤ 0 := not_lt.mp q
    have : (∑ i : Fin (2 * n + 2), if Even i.val then σ i else 0) ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      split_ifs with g
      · rw [eC i, g.neg_one_pow, one_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hC i).le q'
      · exact le_rfl
    linarith
  have ev : ∀ᶠ ε in nhds (0 : ℝ), ∀ i : Fin (2 * n + 2), 0 < (-1) ^ i.val * (σ i + ε * δ i) := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun ε : ℝ => (-1) ^ i.val * (σ i + ε * δ i) := by fun_prop
    refine (hc.tendsto 0).eventually (lt_mem_nhds ?_)
    rw [zero_mul, add_zero, eC i, ← mul_assoc, ← mul_assoc, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
    exact mul_pos (hC i) s0
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨c, α, β, ρ / 2, by positivity, k0, fun r h1 h2 => ?_, fun ε h1 h2 => ?_⟩
  · rw [kr r h1 h2]; exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
  have sg := hρ (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]; linarith)
  set τ : Fin (2 * n + 2) → ℝ := fun i => σ i + ε * δ i with hτ
  have ro : readout ω x τ = (1, -1, fun j => 2 * ε * SignType.sign (α j),
      fun j => 2 * ε * SignType.sign (β j)) := by
    have : τ = σ + ε • δ := by funext i; simp [hτ]
    rw [this, map_add, map_smul, hσ, hδ]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · simp
    · simp
    · simp; ring
    · simp; ring
  have e0 : (∑ i : Fin (2 * n + 2), if Even i.val then τ i else 0) = 1 := congrArg Prod.fst ro
  have e1 : (∑ i : Fin (2 * n + 2), if Even i.val then 0 else τ i) = -1 :=
    congrArg (fun z => z.2.1) ro
  have e2 : ∀ j, ∑ i, τ i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2)) = 2 * ε * SignType.sign (α j) :=
    fun j => congrFun (congrArg (fun z => z.2.2.1) ro) j
  have e3 : ∀ j, ∑ i, τ i * (ω j * x i / (x i ^ 2 + ω j ^ 2)) = 2 * ε * SignType.sign (β j) :=
    fun j => congrFun (congrArg (fun z => z.2.2.2) ro) j
  -- the two materials
  set m₁ : Fin (2 * n + 2) → ℝ := fun i => if Even i.val then τ i else 0 with hm₁
  set m₂ : Fin (2 * n + 2) → ℝ := fun i => if Even i.val then 0 else -τ i with hm₂
  have p₁ : ∀ i, 0 ≤ m₁ i := by
    intro i; simp only [hm₁]; split_ifs with q
    · have := sg i; rw [q.neg_one_pow, one_mul] at this; exact this.le
    · exact le_rfl
  have p₂ : ∀ i, 0 ≤ m₂ i := by
    intro i; simp only [hm₂]; split_ifs with q
    · exact le_rfl
    · have := sg i; rw [(Nat.not_even_iff_odd.mp q).neg_one_pow] at this; simp only [hτ]; linarith
  have t₁ : ∑ i, m₁ i = 1 := e0
  have t₂ : ∑ i, m₂ i = 1 := by
    have : ∑ i, m₂ i = -∑ i : Fin (2 * n + 2), (if Even i.val then 0 else τ i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by simp only [hm₂]; split_ifs <;> simp
    rw [this, e1, neg_neg]
  have xS : ∀ i : Fin (2 * n + 2), x i = 0 ∨ (a ≤ x i ∧ x i ≤ b) := fun i => by
    by_cases q : i.val = 0
    · left; rw [q, x0]
    · exact Or.inr (xab i q)
  have diff : ∀ f : ℝ → ℝ, (∫ r, f r ∂(atoms (fun i : Fin (2 * n + 2) => x i) m₁)) -
      ∫ r, f r ∂(atoms (fun i : Fin (2 * n + 2) => x i) m₂) = ∑ i, τ i * f (x i) := by
    intro f
    rw [atoms_integral _ _ p₁, atoms_integral _ _ p₂, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [hm₁, hm₂]; split_ifs <;> ring
  have sgn_le : ∀ t : ℝ, |2 * ε * (SignType.sign t : ℝ)| ≤ 2 * ε := by
    intro t
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ε)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rcases lt_trichotomy t 0 with q | q | q
    · simp [sign_neg q]
    · simp [q]
    · simp [sign_pos q]
  refine ⟨atoms (fun i : Fin (2 * n + 2) => x i) m₁, atoms (fun i : Fin (2 * n + 2) => x i) m₂,
    atoms_material _ _ p₁ t₁ xS, atoms_material _ _ p₂ t₂ xS, fun j => ⟨?_, ?_⟩, ?_⟩
  · unfold storageModulus; rw [diff, e2]; exact sgn_le _
  · unfold lossModulus; rw [diff, e3]; exact sgn_le _
  have x_ne : ∀ i : Fin (2 * n + 2), i ≠ 0 → x i ≠ 0 := fun i hi => by
    have := (xab i fun q => hi (Fin.ext q)).1; linarith
  have q₁ : permanent (atoms (fun i : Fin (2 * n + 2) => x i) m₁) = τ 0 := by
    rw [atoms_permanent _ _ p₁, sum_eq_single 0 (fun i _ hi => if_neg (x_ne i hi)) (by simp)]
    simp [hm₁, x0]
  have q₂ : permanent (atoms (fun i : Fin (2 * n + 2) => x i) m₂) = 0 := by
    rw [atoms_permanent _ _ p₂, sum_eq_single 0 (fun i _ hi => if_neg (x_ne i hi)) (by simp)]
    simp [hm₂]
  rw [q₁, q₂, sub_zero, div_eq_iff M0.ne']
  -- evaluate `Σ τ_i Ψ(x_i)` in two ways
  have v1 : ∑ i, τ i * comb ω c α β (x i) = 2 * ε * ∑ j, (|α j| + |β j|) := by
    have t0 : ∑ i, τ i = 0 := by
      have : ∑ i, τ i = (∑ i : Fin (2 * n + 2), if Even i.val then τ i else 0) +
          ∑ i : Fin (2 * n + 2), if Even i.val then 0 else τ i := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [this, e0, e1]; ring
    have : ∀ i ∈ (univ : Finset (Fin (2 * n + 2))), τ i * comb ω c α β (x i) = c * τ i +
        ∑ j, (α j * (τ i * (ω j ^ 2 / (x i ^ 2 + ω j ^ 2))) +
          β j * (τ i * (ω j * x i / (x i ^ 2 + ω j ^ 2)))) := by
      intro i _
      unfold comb
      rw [mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, t0, mul_zero, zero_add, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, e2, e3]
    have a1 := self_mul_sign (α j)
    have a2 := self_mul_sign (β j)
    linear_combination 2 * ε * a1 + 2 * ε * a2
  have v2 : ∑ i, τ i * comb ω c α β (x i) = τ 0 * M - 1 := by
    have : ∀ i ∈ (univ : Finset (Fin (2 * n + 2))), τ i * comb ω c α β (x i) =
        (if i = 0 then τ 0 * M else 0) + if Even i.val then 0 else τ i := by
      intro i _
      by_cases q : i = 0
      · subst q; simp [x0, k0]
      · rw [kv i fun z => q (Fin.ext z), if_neg q]; split_ifs <;> simp
    rw [sum_congr rfl this, sum_add_distrib, e1]; simp; ring
  linarith

/-- **Theorems 2 and 4.** `Δ₀ = 1/cosh²(Σ h(ω_j))`. The rule `c + g₁·G' + g₂·G''` stays within `Δ₀/2`
of the indicator of the zero rate, `Δ₀ + 2ε‖g‖₁` bounds the ambiguity for every `ε ≥ 0`, and it is the
exact ambiguity, attained by two materials, for all `ε` up to some `ε₀ > 0`. -/
theorem exact_ambiguity {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j)
    (inj : Function.Injective ω) : ∃ (c : ℝ) (g₁ g₂ : Fin n → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      comb ω c g₁ g₂ 0 = 1 - 1 / Real.cosh (∑ j, h a b (ω j)) ^ 2 / 2 ∧
      (∀ r, a ≤ r → r ≤ b →
        |comb ω c g₁ g₂ r| ≤ 1 / Real.cosh (∑ j, h a b (ω j)) ^ 2 / 2) ∧
      (∀ ε, 0 ≤ ε → 1 / Real.cosh (∑ j, h a b (ω j)) ^ 2 + 2 * ε * ∑ j, (|g₁ j| + |g₂ j|) ∈
        upperBounds (ambiguitySet a b ω ε)) ∧
      ∀ ε, 0 ≤ ε → ε ≤ ε₀ → IsGreatest (ambiguitySet a b ω ε)
        (1 / Real.cosh (∑ j, h a b (ω j)) ^ 2 + 2 * ε * ∑ j, (|g₁ j| + |g₂ j|)) := by
  obtain ⟨c, α, β, ε₀, e0, k0, kr, mem⟩ := exact_core ha hab ω hω inj
  set M := Real.cosh (∑ j, h a b (ω j)) ^ 2 with hM
  have M0 : 0 < M := by have := Real.cosh_pos (∑ j, h a b (ω j)); positivity
  have k : ∀ r, comb ω (1 / M * c - 1 / M / 2) (fun j => 1 / M * α j) (fun j => 1 / M * β j) r =
      1 / M * comb ω c α β r - 1 / M / 2 := by
    intro r
    unfold comb
    rw [mul_add, mul_sum]
    have : ∀ j ∈ (univ : Finset (Fin n)), 1 / M * α j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) +
        1 / M * β j * (ω j * r / (r ^ 2 + ω j ^ 2)) =
        1 / M * (α j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) + β j * (ω j * r / (r ^ 2 + ω j ^ 2))) :=
      fun j _ => by ring
    rw [sum_congr rfl this]; ring
  have nrm : ∀ ε, 1 / M + 2 * ε * ∑ j, (|1 / M * α j| + |1 / M * β j|) =
      (1 + 2 * ε * ∑ j, (|α j| + |β j|)) / M := by
    intro ε
    have : ∀ j ∈ (univ : Finset (Fin n)), |1 / M * α j| + |1 / M * β j| =
        1 / M * (|α j| + |β j|) := fun j _ => by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M)]; ring
    rw [sum_congr rfl this, ← mul_sum]; ring
  have ub : ∀ ε, 0 ≤ ε → 1 / M + 2 * ε * ∑ j, (|1 / M * α j| + |1 / M * β j|) ∈
      upperBounds (ambiguitySet a b ω ε) := by
    intro ε _ d hd
    rw [nrm, le_div_iff₀ M0, mul_comm]
    exact ambiguity_upper ha ω hω c M ε α β k0 kr hd
  refine ⟨1 / M * c - 1 / M / 2, fun j => 1 / M * α j, fun j => 1 / M * β j, ε₀, e0, ?_, ?_, ub, ?_⟩
  · rw [k, k0]; field_simp
  · intro r h1 h2
    obtain ⟨l, u⟩ := kr r h1 h2
    have i0 : 0 < 1 / M := by positivity
    rw [k, abs_le]
    constructor <;> nlinarith
  · intro ε h1 h2
    exact ⟨by rw [nrm]; exact mem ε h1 h2, ub ε h1⟩

/-- **Theorem 2.** The noise-free ambiguity is `sech²(Σ h(ω_j))`, and it is attained. -/
theorem closed_form {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j)
    (inj : Function.Injective ω) :
    IsGreatest (ambiguitySet a b ω 0) (1 / Real.cosh (∑ j, h a b (ω j)) ^ 2) := by
  obtain ⟨c, g₁, g₂, ε₀, e0, -, -, -, H⟩ := exact_ambiguity ha hab ω hω inj
  simpa using H 0 le_rfl e0.le

/-- An affine rule within `E` of the indicator of the zero rate errs by at most `E + ε‖g‖₁`. -/
theorem affine_rule_error {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ω : Fin n → ℝ) (hω : ∀ j, 0 < ω j)
    (c E ε : ℝ) (g₁ g₂ : Fin n → ℝ) (k0 : comb ω c g₁ g₂ 0 = 1 - E)
    (kr : ∀ r, a ≤ r → r ≤ b → |comb ω c g₁ g₂ r| ≤ E) (μ : Measure ℝ) (hμ : IsMaterial a b μ)
    (y₁ y₂ : Fin n → ℝ) (h₁ : ∀ j, |y₁ j - storageModulus μ (ω j)| ≤ ε)
    (h₂ : ∀ j, |y₂ j - lossModulus μ (ω j)| ≤ ε) :
    |c + ∑ j, (g₁ j * y₁ j + g₂ j * y₂ j) - permanent μ| ≤ E + ε * ∑ j, (|g₁ j| + |g₂ j|) := by
  obtain ⟨pμ, sμ⟩ := hμ
  obtain ⟨iμ, eμ⟩ := comb_integral ω hω c g₁ g₂ μ
  obtain ⟨jμ, fμ⟩ := indicator_integral μ 1
  rw [one_mul] at fμ
  have t1 : |(∫ r, comb ω c g₁ g₂ r ∂μ) - permanent μ| ≤ E := by
    rw [← fμ, ← integral_sub iμ jμ, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := E) (sμ.mono fun r hr => ?_)).trans (by simp)
    rcases hr with rfl | ⟨q1, q2⟩
    · have E0 : 0 ≤ E := (abs_nonneg _).trans (kr a le_rfl hab)
      simp [k0, abs_of_nonneg E0]
    · have : r ≠ 0 := by linarith
      simpa [this] using kr r q1 q2
  have t2 : |(∑ j, (g₁ j * y₁ j + g₂ j * y₂ j)) -
      ∑ j, (g₁ j * storageModulus μ (ω j) + g₂ j * lossModulus μ (ω j))| ≤
      ε * ∑ j, (|g₁ j| + |g₂ j|) := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have u1 : |g₁ j * (y₁ j - storageModulus μ (ω j))| ≤ |g₁ j| * ε := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₁ j) (abs_nonneg _)
    have u2 : |g₂ j * (y₂ j - lossModulus μ (ω j))| ≤ |g₂ j| * ε := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₂ j) (abs_nonneg _)
    calc _ = |g₁ j * (y₁ j - storageModulus μ (ω j)) + g₂ j * (y₂ j - lossModulus μ (ω j))| := by
          congr 1; ring
      _ ≤ _ := (abs_add _ _).trans (by linarith)
  rw [eμ] at t1
  calc _ = |((∑ j, (g₁ j * y₁ j + g₂ j * y₂ j)) -
        ∑ j, (g₁ j * storageModulus μ (ω j) + g₂ j * lossModulus μ (ω j))) +
        (c + ∑ j, (g₁ j * storageModulus μ (ω j) + g₂ j * lossModulus μ (ω j)) - permanent μ)| := by
        congr 1; ring
    _ ≤ _ := (abs_add _ _).trans (by linarith)

/-- No rule whatsoever errs by less than half of an attained difference. -/
theorem every_rule_errs {a b ε : ℝ} (ω : Fin n → ℝ) {d : ℝ} (hd : d ∈ ambiguitySet a b ω ε)
    (T : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ∃ (μ : Measure ℝ) (y₁ y₂ : Fin n → ℝ),
      IsMaterial a b μ ∧ (∀ j, |y₁ j - storageModulus μ (ω j)| ≤ ε) ∧
      (∀ j, |y₂ j - lossModulus μ (ω j)| ≤ ε) ∧ d / 2 ≤ |T y₁ y₂ - permanent μ| := by
  obtain ⟨μ, ν, hμ, hν, hr, rfl⟩ := hd
  set y₁ : Fin n → ℝ := fun j => (storageModulus μ (ω j) + storageModulus ν (ω j)) / 2 with hy₁
  set y₂ : Fin n → ℝ := fun j => (lossModulus μ (ω j) + lossModulus ν (ω j)) / 2 with hy₂
  have half : ∀ u v : ℝ, |u - v| ≤ 2 * ε → |(u + v) / 2 - u| ≤ ε ∧ |(u + v) / 2 - v| ≤ ε := by
    intro u v huv
    rw [abs_le] at huv
    constructor <;> rw [abs_le] <;> constructor <;> linarith [huv.1, huv.2]
  by_cases q : (permanent μ - permanent ν) / 2 ≤ |T y₁ y₂ - permanent μ|
  · exact ⟨μ, y₁, y₂, hμ, fun j => (half _ _ (hr j).1).1, fun j => (half _ _ (hr j).2).1, q⟩
  · refine ⟨ν, y₁, y₂, hν, fun j => (half _ _ (hr j).1).2, fun j => (half _ _ (hr j).2).2, ?_⟩
    have q' := abs_lt.mp (not_le.mp q)
    exact le_trans (by linarith [q'.1]) (le_abs_self _)

/-- **Theorem 1 at small noise.** Up to `ε₀`, some affine rule errs by at most
`(Δ₀ + 2ε‖g‖₁)/2` on every material and all admissible data, and every rule errs by at least that much
on some material and some admissible data. -/
theorem affine_rule_optimal {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Fin n → ℝ)
    (hω : ∀ j, 0 < ω j) (inj : Function.Injective ω) :
    ∃ (c : ℝ) (g₁ g₂ : Fin n → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∃ Δ : ℝ,
      Δ = 1 / Real.cosh (∑ j, h a b (ω j)) ^ 2 + 2 * ε * ∑ j, (|g₁ j| + |g₂ j|) ∧
      (∀ (μ : Measure ℝ) (y₁ y₂ : Fin n → ℝ), IsMaterial a b μ →
        (∀ j, |y₁ j - storageModulus μ (ω j)| ≤ ε) → (∀ j, |y₂ j - lossModulus μ (ω j)| ≤ ε) →
        |c + ∑ j, (g₁ j * y₁ j + g₂ j * y₂ j) - permanent μ| ≤ Δ / 2) ∧
      ∀ T : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, ∃ (μ : Measure ℝ) (y₁ y₂ : Fin n → ℝ),
        IsMaterial a b μ ∧ (∀ j, |y₁ j - storageModulus μ (ω j)| ≤ ε) ∧
        (∀ j, |y₂ j - lossModulus μ (ω j)| ≤ ε) ∧ Δ / 2 ≤ |T y₁ y₂ - permanent μ| := by
  obtain ⟨c, g₁, g₂, ε₀, e0, k0, kr, -, H⟩ := exact_ambiguity ha hab ω hω inj
  refine ⟨c, g₁, g₂, ε₀, e0, fun ε h1 h2 => ⟨_, rfl, fun μ y₁ y₂ hμ h₁ h₂ => ?_, fun T =>
    every_rule_errs ω (H ε h1 h2).1 T⟩⟩
  have := affine_rule_error ha hab.le ω hω c _ ε g₁ g₂ k0 kr μ hμ y₁ y₂ h₁ h₂
  linarith

end RheoOED
