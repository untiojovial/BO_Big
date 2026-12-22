import Mathlib

/-!
# Divided differences

`dd v δ` is the divided difference of the values `v` at the nodes `δ`. We need: its value on
polynomials, on the next power, and the mean value theorem.
-/

open Finset Polynomial
namespace RheoOED

variable {n : ℕ}

/-- Divided difference of the values `v` at the nodes `δ`. -/
noncomputable def dd (v δ : Fin n → ℝ) : ℝ := ∑ i, v i * ∏ l ∈ univ.erase i, (δ i - δ l)⁻¹

theorem dd_add (u v δ : Fin n → ℝ) : dd (fun i => u i + v i) δ = dd u δ + dd v δ := by
  simp [dd, add_mul, sum_add_distrib]

theorem dd_smul (c : ℝ) (v δ : Fin n → ℝ) : dd (fun i => c * v i) δ = c * dd v δ := by
  simp [dd, mul_sum, mul_assoc]

theorem dd_sum {κ : Type*} (s : Finset κ) (v : κ → Fin n → ℝ) (δ : Fin n → ℝ) :
    dd (fun i => ∑ q ∈ s, v q i) δ = ∑ q ∈ s, dd (v q) δ := by
  simp only [dd, sum_mul]; exact sum_comm

theorem basis_eq (δ : Fin n → ℝ) (i : Fin n) :
    Lagrange.basis univ δ i = C (∏ l ∈ univ.erase i, (δ i - δ l)⁻¹) * ∏ l ∈ univ.erase i, (X - C (δ l)) := by
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [prod_mul_distrib, map_prod]

theorem basis_coeff (δ : Fin n → ℝ) (i : Fin n) :
    (Lagrange.basis univ δ i).coeff (n - 1) = ∏ l ∈ univ.erase i, (δ i - δ l)⁻¹ := by
  have h1 : (∏ l ∈ univ.erase i, (X - C (δ l))).natDegree = n - 1 := by
    rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]; simp
  have h2 : (∏ l ∈ univ.erase i, (X - C (δ l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  rw [basis_eq, coeff_C_mul, ← h1, h2.coeff_natDegree, mul_one]

theorem dd_poly (P : ℝ[X]) (hP : P.degree < n) {δ : Fin n → ℝ} (hδ : Function.Injective δ) :
    dd (fun i => P.eval (δ i)) δ = P.coeff (n - 1) := by
  have h := Lagrange.eq_interpolate_of_eval_eq (s := univ) (v := δ) (fun i => P.eval (δ i)) (f := P)
    hδ.injOn (by simpa using hP) fun i _ => rfl
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, finset_sum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, basis_coeff]

theorem nodal_sub_degree (δ : Fin n → ℝ) :
    (X ^ n - ∏ i, (X - C (δ i)) : ℝ[X]).degree < n := by
  have h1 : (∏ i : Fin n, (X - C (δ i))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have h2 : (∏ i : Fin n, (X - C (δ i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]; simp
  have h3 : (∏ i : Fin n, (X - C (δ i)) : ℝ[X]).degree = ((n : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree h1.ne_zero, h2]
  have := degree_sub_lt (p := (X ^ n : ℝ[X])) (q := ∏ i : Fin n, (X - C (δ i))) (by rw [degree_X_pow, h3])
    (pow_ne_zero _ X_ne_zero) (by rw [(monic_X_pow n).leadingCoeff, h1.leadingCoeff])
  rwa [degree_X_pow] at this

/-- The divided difference of the first power that is not annihilated. -/
theorem dd_pow (hn : 0 < n) {δ : Fin n → ℝ} (hδ : Function.Injective δ) :
    dd (fun i => δ i ^ n) δ = ∑ i, δ i := by
  have h := dd_poly (X ^ n - ∏ i, (X - C (δ i))) (nodal_sub_degree δ) hδ
  have h0 : ∀ i, (∏ l, (X - C (δ l))).eval (δ i) = 0 := fun i => by
    rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
  simp only [eval_sub, eval_pow, eval_X, h0, sub_zero] at h
  rw [h, coeff_sub, coeff_X_pow, if_neg (by omega)]
  have := prod_X_sub_C_coeff_card_pred (univ : Finset (Fin n)) δ (by simpa using hn)
  simp only [card_univ, Fintype.card_fin] at this
  rw [this]; ring

/-- `g l` is the `l`-th derivative of `g 0` on `[0, η]`, for `l ≤ n`. -/
def IsJet (n : ℕ) (η : ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  (∀ l ≤ n, ContinuousOn (g l) (Set.Icc 0 η)) ∧ ∀ l < n, ∀ x ∈ Set.Ioo 0 η, HasDerivAt (g l) (g (l + 1) x) x

theorem IsJet.mono {m n : ℕ} {η : ℝ} {g : ℕ → ℝ → ℝ} (h : IsJet n η g) (hm : m ≤ n) : IsJet m η g :=
  ⟨fun l hl => h.1 l (hl.trans hm), fun l hl => h.2 l (hl.trans_le hm)⟩

/-- Repeated Rolle. -/
theorem rolle_iter : ∀ (j : ℕ) (η : ℝ) (h : ℕ → ℝ → ℝ), IsJet j η h → ∀ z : Fin (j + 1) → ℝ, StrictMono z →
    (∀ i, z i ∈ Set.Icc 0 η) → (∀ i, h 0 (z i) = 0) → ∃ ξ ∈ Set.Icc (z 0) (z (Fin.last j)), h j ξ = 0
  | 0, _, h, _, z, _, _, h0 => ⟨z 0, ⟨le_rfl, by simp [Fin.last]⟩, h0 0⟩
  | j + 1, η, h, hj, z, hz, hz1, h0 => by
    have key : ∀ i : Fin (j + 1), ∃ y ∈ Set.Ioo (z i.castSucc) (z i.succ), h 1 y = 0 := fun i => by
      have lt : z i.castSucc < z i.succ := hz (Fin.castSucc_lt_succ i)
      refine exists_hasDerivAt_eq_zero lt ((hj.1 0 (by omega)).mono fun x hx => ?_)
        (by rw [h0, h0]) fun x hx => hj.2 0 (by omega) x ?_
      · exact ⟨(hz1 _).1.trans hx.1, hx.2.trans (hz1 _).2⟩
      · exact ⟨(hz1 _).1.trans_lt hx.1, hx.2.trans_le (hz1 _).2⟩
    choose y hy hy0 using key
    have mono : StrictMono y := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have a := (hy i.castSucc).2
      have b := (hy i.succ).1
      rw [Fin.succ_castSucc] at a
      exact a.trans b
    obtain ⟨ξ, hξ, e⟩ := rolle_iter j η (fun l => h (l + 1))
      ⟨fun l hl => hj.1 (l + 1) (by omega), fun l hl x hx => hj.2 (l + 1) (by omega) x hx⟩ y mono
      (fun i => ⟨((hz1 _).1.trans_lt (hy i).1).le, ((hy i).2.trans_le (hz1 _).2).le⟩) hy0
    refine ⟨ξ, ⟨?_, ?_⟩, e⟩
    · exact ((hy 0).1.le.trans hξ.1)
    · exact hξ.2.trans ((hy (Fin.last j)).2.le.trans_eq (by rw [Fin.succ_last]))

/-- Mean value theorem for divided differences. -/
theorem dd_mvt {j : ℕ} {η : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsJet j η g) {δ : Fin (j + 1) → ℝ} (hδ : StrictMono δ)
    (h1 : ∀ i, δ i ∈ Set.Icc 0 η) :
    ∃ ξ ∈ Set.Icc (δ 0) (δ (Fin.last j)), dd (fun i => g 0 (δ i)) δ = g j ξ / j.factorial := by
  set P := Lagrange.interpolate univ δ fun i => g 0 (δ i) with hP
  have dP : P.degree < ((j + 1 : ℕ) : WithBot ℕ) := by
    have := Lagrange.degree_interpolate_lt (s := univ) (v := δ) (fun i => g 0 (δ i)) hδ.injective.injOn
    simpa using this
  have eP : ∀ i, P.eval (δ i) = g 0 (δ i) := fun i =>
    Lagrange.eval_interpolate_at_node _ hδ.injective.injOn (mem_univ i)
  obtain ⟨ξ, hξ, e⟩ := rolle_iter j η (fun l x => g l x - (derivative^[l] P).eval x)
    ⟨fun l hl => (hg.1 l hl).sub (Polynomial.continuous _).continuousOn, fun l hl x hx => by
      have := (hg.2 l hl x hx).sub ((derivative^[l] P).hasDerivAt x)
      rwa [← Function.iterate_succ_apply' derivative] at this⟩ δ hδ h1 fun i => by simp [eP]
  refine ⟨ξ, hξ, ?_⟩
  have c : dd (fun i => g 0 (δ i)) δ = P.coeff j := by
    have := dd_poly P dP hδ.injective
    simpa [eP] using this
  have k : derivative^[j] P = C (j.factorial * P.coeff j) := by
    ext m
    rw [coeff_iterate_derivative, coeff_C]
    split_ifs with hm
    · subst hm; simp [Nat.descFactorial_self]
    · rw [coeff_eq_zero_of_degree_lt (dP.trans_le (by exact_mod_cast (by omega : j + 1 ≤ m + j)))]; simp
  have e' : g j ξ - (derivative^[j] P).eval ξ = 0 := e
  rw [k, eval_C] at e'
  rw [c, eq_div_iff (by positivity)]; linarith

end RheoOED
