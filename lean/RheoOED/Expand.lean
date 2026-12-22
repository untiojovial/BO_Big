import RheoOED.Perturb

/-!
# Expansion of the perturbed coefficients
-/

set_option linter.unusedSectionVars false
open Finset
namespace RheoOED

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {η K : ℝ} {F : ι → ℕ → ℝ → ℝ} {G : ι × Fin (m + 1) → ι → ℕ → ℝ → ℝ}

theorem one_le_fact (l : ℕ) : (1 : ℝ) ≤ l.factorial := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Divided differences of the correcting curves. -/
theorem dd_G (h : Curves m η K F G) {δ : Fin (m + 1) → ℝ} (hδ : StrictMono δ) {ρ : ℝ}
    (hδ1 : ∀ i, δ i ∈ Set.Icc 0 ρ) (ρη : ρ ≤ η) (a : ι) (b : ι × Fin (m + 1)) :
    |dd (fun i => G b a 0 (δ i)) δ - if b = (a, Fin.last m) then 1 else 0| ≤ ρ * K := by
  have fm := one_le_fact m
  obtain ⟨ξ, hξ, e⟩ := dd_mvt ((h.jG b a).mono (by omega : m ≤ m + 1)) hδ fun i => ⟨(hδ1 i).1, (hδ1 i).2.trans ρη⟩
  have hξ' : ξ ∈ Set.Icc 0 ρ := ⟨(hδ1 _).1.trans hξ.1, hξ.2.trans (hδ1 _).2⟩
  have st := jet_step (h.jG b a) le_rfl hξ' ρη fun x hx => h.bG b a (m + 1) le_rfl x ⟨hx.1, hx.2.trans ρη⟩
  rw [h.G0 b a m le_rfl] at st
  have c : (if b = (a, Fin.last m) then (1:ℝ) else 0) = (if b.1 = a ∧ b.2.val = m then (m.factorial : ℝ) else 0) / m.factorial := by
    have : b = (a, Fin.last m) ↔ b.1 = a ∧ b.2.val = m := by
      rw [Prod.ext_iff, Fin.ext_iff]; simp
    by_cases hb : b = (a, Fin.last m)
    · rw [if_pos hb, if_pos (this.mp hb), div_self (by positivity)]
    · rw [if_neg hb, if_neg fun z => hb (this.mpr z), zero_div]
  rw [e, c, ← sub_div, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ m.factorial)]
  exact (div_le_self (abs_nonneg _) fm).trans st

theorem iter_X_pow (m l : ℕ) : (Polynomial.derivative^[l] (Polynomial.X ^ (m + 1) : Polynomial ℝ)) =
    Polynomial.C (((m + 1).descFactorial l : ℕ) : ℝ) * Polynomial.X ^ (m + 1 - l) := by
  rw [Polynomial.iterate_derivative_X_pow_eq_natCast_mul]; simp

/-- Divided differences of the main curve. -/
theorem dd_F {g : ℕ → ℝ → ℝ} (hg : IsJet (m + 1) η g) (g0 : g m 0 = 0) {δ : Fin (m + 1) → ℝ} (hδ : StrictMono δ)
    {ρ B : ℝ} (hδ1 : ∀ i, δ i ∈ Set.Icc 0 ρ) (ρη : ρ ≤ η)
    (hB : ∀ x ∈ Set.Icc 0 ρ, |g (m + 1) x - g (m + 1) 0| ≤ B) :
    |dd (fun i => g 0 (δ i)) δ - g (m + 1) 0 / (m + 1).factorial * ∑ i, δ i| ≤ ρ * B := by
  have fm := one_le_fact m
  have f1 := one_le_fact (m + 1)
  set c := g (m + 1) 0 / (m + 1).factorial with hc
  have j2 : IsJet (m + 1) η fun l x => g l x - c * ((Polynomial.derivative^[l] (Polynomial.X ^ (m + 1) : Polynomial ℝ)).eval x) :=
    ⟨fun l hl => (hg.1 l hl).sub (continuousOn_const.mul (Polynomial.continuous _).continuousOn),
      fun l hl x hx => by
        have := (hg.2 l hl x hx).sub (((Polynomial.derivative^[l] (Polynomial.X ^ (m + 1) : Polynomial ℝ)).hasDerivAt x).const_mul c)
        rwa [← Function.iterate_succ_apply' Polynomial.derivative] at this⟩
  obtain ⟨ξ, hξ, e⟩ := dd_mvt (j2.mono (by omega : m ≤ m + 1)) hδ fun i => ⟨(hδ1 i).1, (hδ1 i).2.trans ρη⟩
  have hξ' : ξ ∈ Set.Icc 0 ρ := ⟨(hδ1 _).1.trans hξ.1, hξ.2.trans (hδ1 _).2⟩
  have st := jet_step j2 le_rfl hξ' ρη (B := B) fun x hx => by
    rw [iter_X_pow]
    simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C]
    rw [hc, div_mul_cancel₀ _ (by linarith)]
    exact hB x hx
  have z0 : g m 0 - c * ((Polynomial.derivative^[m] (Polynomial.X ^ (m + 1) : Polynomial ℝ)).eval 0) = 0 := by
    rw [g0, iter_X_pow]; simp
  rw [z0, sub_zero] at st
  have lhs : dd (fun i => g 0 (δ i)) δ - c * ∑ i, δ i =
      dd (fun i => g 0 (δ i) - c * ((Polynomial.derivative^[0] (Polynomial.X ^ (m + 1) : Polynomial ℝ)).eval (δ i))) δ := by
    rw [← dd_pow (Nat.succ_pos m) hδ.injective, ← dd_smul]
    simp only [dd, ← sum_sub_distrib, ← sub_mul]
    exact sum_congr rfl fun i _ => by simp
  rw [lhs, e, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ m.factorial)]
  exact (div_le_self (abs_nonneg _) fm).trans st

/-- The last coefficient, given a bound `Q` on all of them. -/
theorem pert_last (h : Curves m η K F G) {q : ι × Fin (m + 1) → ℝ} {δ : Fin (m + 1) → ℝ} (hδ : StrictMono δ)
    {ρ B : ℝ} (hδ1 : ∀ i, δ i ∈ Set.Icc 0 ρ) (ρη : ρ ≤ η) (a : ι) (e : Fin (m + 1) → ℝ)
    (hq : ∀ i, pert F G 1 q a 0 (δ i) = e i)
    (hB : ∀ x ∈ Set.Icc 0 ρ, |F a (m + 1) x - F a (m + 1) 0| ≤ B) :
    |q (a, Fin.last m) - (dd e δ - F a (m + 1) 0 / (m + 1).factorial * ∑ i, δ i)| ≤
      ρ * B + (∑ b, |q b|) * (ρ * K) := by
  have e1 : dd e δ = dd (fun i => F a 0 (δ i)) δ + ∑ b, q b * dd (fun i => G b a 0 (δ i)) δ := by
    have : e = fun i => F a 0 (δ i) + ∑ b, q b * G b a 0 (δ i) := by
      ext i; rw [← hq i]; simp [pert]
    rw [this, dd_add, dd_sum]; congr 1; exact sum_congr rfl fun b _ => dd_smul _ _ _
  have e4 : |∑ b, q b * (dd (fun i => G b a 0 (δ i)) δ - if b = (a, Fin.last m) then 1 else 0)| ≤
      (∑ b, |q b|) * (ρ * K) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun b _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (dd_G h hδ hδ1 ρη a b) (abs_nonneg _)
  have e5 : ∑ b, q b * (dd (fun i => G b a 0 (δ i)) δ - if b = (a, Fin.last m) then 1 else 0) =
      ∑ b, q b * dd (fun i => G b a 0 (δ i)) δ - q (a, Fin.last m) := by
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [e5] at e4
  have e6 : q (a, Fin.last m) - (dd e δ - F a (m + 1) 0 / (m + 1).factorial * ∑ i, δ i) =
      -(dd (fun i => F a 0 (δ i)) δ - F a (m + 1) 0 / (m + 1).factorial * ∑ i, δ i) -
        (∑ b, q b * dd (fun i => G b a 0 (δ i)) δ - q (a, Fin.last m)) := by rw [e1]; ring
  rw [e6]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (dd_F (h.jF a) (h.F0 a m le_rfl) hδ hδ1 ρη hB) e4

/-- The other coefficients. -/
theorem pert_other (h : Curves m η K F G) {q : ι × Fin (m + 1) → ℝ} {δ : Fin (m + 1) → ℝ} (hδ : StrictMono δ)
    {ρ t : ℝ} (hδ1 : ∀ i, δ i ∈ Set.Icc 0 ρ) (ρη : ρ ≤ η) (ρ1 : ρ ≤ 1) (a : ι)
    (hq : ∀ i, |pert F G 1 q a 0 (δ i)| ≤ t) {l : Fin (m + 1)} (hl : l ≠ Fin.last m) :
    |q (a, l)| ≤ ρ * (t * ∑ i, nodeWeight δ i) +
      ρ * ((m + 1).factorial * (∑ b, |q b|) + ρ * (K * (1 + ∑ b, |q b|))) := by
  have K0 : 0 ≤ K := zero_le_one.trans h.K1
  have ρ0 : 0 ≤ ρ := (hδ1 0).1.trans (hδ1 0).2
  have t0 : 0 ≤ t := (abs_nonneg _).trans (hq 0)
  set T := t * ∑ i, nodeWeight δ i with hT
  have T0 : 0 ≤ T := mul_nonneg t0 (sum_nonneg fun i _ => nodeWeight_nonneg _ _)
  set Q := ∑ b, |q b| with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun b _ => abs_nonneg _
  have hl' : l.val < m := lt_of_le_of_ne (by omega) fun z => hl (Fin.ext z)
  have fl := one_le_fact l.val
  have jt := pert_jet h 1 q a
  have bd : ∀ x ∈ Set.Icc 0 ρ, |pert F G 1 q a (l.val + 1) x| ≤ (m + 1).factorial * Q + ρ * (K * (1 + Q)) := by
    intro x hx
    have st := jet_step jt (by omega : l.val + 1 ≤ m) hx ρη fun x hx => pert_bound h zero_le_one q a (by omega) ⟨hx.1, hx.2.trans ρη⟩
    rw [pert_zero h 1 q a (by omega : l.val + 1 ≤ m)] at st
    have b1 := single_le_sum (f := fun b => |q b|) (fun b _ => abs_nonneg _) (mem_univ (a, (⟨l.val + 1, by omega⟩ : Fin (m + 1))))
    have f2 : ((l.val + 1).factorial : ℝ) ≤ (m + 1).factorial := by
      have : (l.val + 1).factorial ≤ (m + 1).factorial := Nat.factorial_le (by omega)
      exact_mod_cast this
    have b2 : |q (a, ⟨l.val + 1, by omega⟩) * ((l.val + 1).factorial : ℝ)| ≤ (m + 1).factorial * Q := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((l.val + 1).factorial : ℝ)), mul_comm]
      exact mul_le_mul f2 b1 (abs_nonneg _) (by positivity)
    calc _ = |(pert F G 1 q a (l.val + 1) x - q (a, ⟨l.val + 1, by omega⟩) * ((l.val + 1).factorial : ℝ)) +
            q (a, ⟨l.val + 1, by omega⟩) * ((l.val + 1).factorial : ℝ)| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add _ _).trans (by linarith)
  have cb := coeff_bound jt hδ hδ1 ρη ρ1 hq (by omega : l.val ≤ m) bd
  rw [pert_zero h 1 q a (by omega : l.val ≤ m), abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (l.val.factorial : ℝ)),
    if_neg hl'.ne, ← hT] at cb
  have R0 : 0 ≤ ρ * ((m + 1).factorial * Q + ρ * (K * (1 + Q))) := by positivity
  refine le_of_mul_le_mul_right ?_ (by linarith : (0:ℝ) < l.val.factorial)
  refine cb.trans ?_
  rw [add_mul, mul_comm (l.val.factorial : ℝ)]
  exact add_le_add le_rfl (le_mul_of_one_le_right R0 fl)

/-- Expansion of the solution: only the last coefficient matters, and it is a divided difference. -/
theorem pert_expand (h : Curves m η K F G) (hη : 0 < η) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ₁ > 0, ∀ δ : Fin (m + 1) → ℝ, StrictMono δ → ∀ ρ, (∀ i, δ i ∈ Set.Icc 0 ρ) → ρ ≤ ρ₁ →
      ∀ (t : ℝ) (e : ι → Fin (m + 1) → ℝ), (∀ a i, |e a i| ≤ t) → t * ∑ i, nodeWeight δ i ≤ ρ₁ →
      ∃ q : ι × Fin (m + 1) → ℝ, (∀ a i, pert F G 1 q a 0 (δ i) = e a i) ∧
        (∀ b, |q b| ≤ τ) ∧
        (∀ a, |q (a, Fin.last m) - (dd (e a) δ - F a (m + 1) 0 / (m + 1).factorial * ∑ i, δ i)| ≤
          τ * (ρ + t * ∑ i, nodeWeight δ i)) ∧
        ∀ a l, l ≠ Fin.last m → |q (a, l)| ≤ τ * (ρ + t * ∑ i, nodeWeight δ i) := by
  have K1 := h.K1
  have K0 : 0 < K := by linarith
  set N : ℝ := ((Fintype.card (ι × Fin (m + 1)) : ℕ) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have f0 := one_le_fact (m + 1)
  -- modulus of continuity of the last derivative
  have cont : ∀ a, ∃ r > 0, ∀ x ∈ Set.Icc 0 η, x ≤ r → |F a (m + 1) x - F a (m + 1) 0| ≤ τ / 2 := by
    intro a
    have c := (h.jF a).1 (m + 1) le_rfl 0 ⟨le_rfl, hη.le⟩
    obtain ⟨r, r0, hr⟩ := Metric.continuousWithinAt_iff.mp c (τ / 2) (by positivity)
    refine ⟨r / 2, by positivity, fun x hx hxr => ?_⟩
    have := hr hx (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  choose r r0 hr using cont
  obtain ⟨r1, r1p, hr1⟩ : ∃ r1 > 0, ∀ a, r1 ≤ r a := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · obtain ⟨a, -, ha⟩ := exists_min_image univ r univ_nonempty
      exact ⟨r a, r0 a, fun b => ha b (mem_univ b)⟩
  -- constant in the bound of `Σ |q|`
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * N * K := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m + 1).factorial * C + K * (1 + 2 * C) + C * K := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by
    have : 0 ≤ (m + 1).factorial * C + K * (1 + 2 * C) + C * K := by positivity
    rw [hM]; linarith
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = min (min η 1) (min r1 (min (τ / 2 / M) (min (τ / 2 / (C + 1)) (1 / (2 * (N * K + 1)))))) :=
    ⟨_, rfl⟩
  have ρ₁0 : 0 < ρ₁ := by
    simp only [hρ₁, lt_min_iff]
    exact ⟨⟨hη, one_pos⟩, r1p, by positivity, by positivity, by positivity⟩
  have g1 : ρ₁ ≤ η := hρ₁ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have g2 : ρ₁ ≤ 1 := hρ₁ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have g3 : ρ₁ ≤ r1 := hρ₁ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have g4 : ρ₁ ≤ τ / 2 / M := hρ₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have g5 : ρ₁ ≤ τ / 2 / (C + 1) :=
    hρ₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g6 : ρ₁ ≤ 1 / (2 * (N * K + 1)) :=
    hρ₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear hρ₁
  refine ⟨ρ₁, ρ₁0, fun δ hδ ρ hδ1 hρ t e he htD => ?_⟩
  have ρ0 : 0 ≤ ρ := (hδ1 0).1.trans (hδ1 0).2
  have ρη := hρ.trans g1
  have ρ1 := hρ.trans g2
  have hs : N * (ρ * K) ≤ 1 / 2 := by
    have := hρ.trans g6
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg N0 K0.le]
  obtain ⟨q, hq⟩ := pert_solve h hδ hδ1 ρη ρ1 hs e
  have hq' : ∀ a i, |pert F G 1 q a 0 (δ i)| ≤ t := fun a i => by rw [hq]; exact he a i
  -- everything is trivial without components
  rcases isEmpty_or_nonempty ι with em | ⟨⟨a₀⟩⟩
  · exact ⟨q, fun a => (IsEmpty.false a).elim, fun b => (IsEmpty.false b.1).elim, fun a => (IsEmpty.false a).elim,
      fun a => (IsEmpty.false a).elim⟩
  have T0 : 0 ≤ t * ∑ i, nodeWeight δ i :=
    mul_nonneg ((abs_nonneg _).trans (he a₀ 0)) (sum_nonneg fun i _ => nodeWeight_nonneg _ _)
  have hQ1 := pert_q h zero_le_one q hδ hδ1 ρη ρ1 hq' hs
  have last := fun a => pert_last h hδ hδ1 ρη a (e a) (hq a) (B := τ / 2) fun x hx =>
    hr a x ⟨hx.1, hx.2.trans ρη⟩ (hx.2.trans (hρ.trans (g3.trans (hr1 a))))
  have other := fun a l (hl : l ≠ Fin.last m) => pert_other h hδ hδ1 ρη ρ1 a (hq' a) hl
  have small : ∀ b, |q b| ≤ ∑ b, |q b| := fun b =>
    single_le_sum (f := fun b => |q b|) (fun b _ => abs_nonneg _) (mem_univ b)
  have Q0 : 0 ≤ ∑ b, |q b| := sum_nonneg fun b _ => abs_nonneg _
  generalize (∑ b, |q b|) = Q at *
  generalize t * ∑ i, nodeWeight δ i = T at *
  generalize ((m + 1).factorial : ℝ) = f1 at *
  have S0 : 0 ≤ ρ + T := by positivity
  have hQ : Q ≤ C * (ρ + T) := by
    refine hQ1.trans ?_
    have : T ≤ K * T := le_mul_of_one_le_left T0 K1
    calc 2 * N * (T + ρ * K * 1) ≤ 2 * N * (K * T + ρ * K * 1) := by gcongr
      _ = _ := by rw [hC]; ring
  have hQ2 : Q ≤ 2 * C := by
    refine hQ.trans ?_
    rw [mul_comm 2 C]
    exact mul_le_mul_of_nonneg_left (by linarith [htD.trans g2]) C0
  have ρM : ρ * M ≤ τ / 2 := by
    have := hρ.trans g4
    rwa [le_div_iff₀ (by linarith)] at this
  refine ⟨q, hq, fun b => ?_, fun a => ?_, fun a l hl => ?_⟩
  · refine ((small b).trans hQ).trans ?_
    have h5 := hρ.trans g5
    have h6 := htD.trans g5
    rw [le_div_iff₀ (by positivity)] at h5 h6
    linarith
  · refine (last a).trans ?_
    have k1 : Q * (ρ * K) ≤ C * (ρ + T) * (ρ * K) := mul_le_mul_of_nonneg_right hQ (by positivity)
    have k2 : ρ * (C * K) ≤ τ / 2 := le_trans (mul_le_mul_of_nonneg_left (by
      have : 0 ≤ f1 * C + K * (1 + 2 * C) := by positivity
      rw [hM]; linarith) ρ0) ρM
    have k3 : ρ * (τ / 2) ≤ (ρ + T) * (τ / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k4 := mul_le_mul_of_nonneg_left k2 S0
    calc _ ≤ (ρ + T) * (τ / 2) + C * (ρ + T) * (ρ * K) := add_le_add k3 k1
      _ = (ρ + T) * (τ / 2) + (ρ + T) * (ρ * (C * K)) := by ring
      _ ≤ (ρ + T) * (τ / 2) + (ρ + T) * (τ / 2) := by linarith
      _ = _ := by ring
  · refine (other a l hl).trans ?_
    have c2 : T + (f1 * Q + ρ * (K * (1 + Q))) ≤ (ρ + T) * M := by
      have u1 : f1 * Q ≤ f1 * (C * (ρ + T)) := mul_le_mul_of_nonneg_left hQ (by linarith)
      have u2 : ρ * (K * (1 + Q)) ≤ (ρ + T) * (K * (1 + 2 * C)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) K0.le) (by positivity) S0
      have u3 : 0 ≤ (ρ + T) * (C * K) := by positivity
      have : (ρ + T) * M = (ρ + T) + f1 * (C * (ρ + T)) + (ρ + T) * (K * (1 + 2 * C)) + (ρ + T) * (C * K) := by
        rw [hM]; ring
      rw [this]; linarith
    calc ρ * T + ρ * (f1 * Q + ρ * (K * (1 + Q))) = ρ * (T + (f1 * Q + ρ * (K * (1 + Q)))) := by ring
      _ ≤ ρ * ((ρ + T) * M) := mul_le_mul_of_nonneg_left c2 ρ0
      _ = (ρ + T) * (ρ * M) := by ring
      _ ≤ (ρ + T) * (τ / 2) := mul_le_mul_of_nonneg_left ρM S0
      _ ≤ τ * (ρ + T) := by have : 0 ≤ (ρ + T) * (τ / 2) := by positivity
                            linarith

end RheoOED
