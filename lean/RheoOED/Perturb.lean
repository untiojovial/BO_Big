import RheoOED.Divided
import RheoOED.Law

/-!
# Perturbing a curve so that it takes small prescribed values at nearby nodes

`F a` vanishes to order `n = m+1` at `0`, and `G (b,l) a` behaves like `x^l` if `a = b` and vanishes to
order `n` otherwise. We solve `F a (δ i) + Σ q G a (δ i) = e a i` and expand the solution.
-/

open Finset
namespace RheoOED

variable {m : ℕ}

theorem nodeWeight_abs {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) : |∏ l ∈ univ.erase i, (δ i - δ l)⁻¹| = nodeWeight δ i := by
  rw [abs_prod]; exact prod_congr rfl fun l _ => abs_inv _

theorem abs_dd_le {n : ℕ} (δ v : Fin n → ℝ) {t : ℝ} (hv : ∀ i, |v i| ≤ t) : |dd v δ| ≤ t * ∑ i, nodeWeight δ i := by
  unfold dd
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, nodeWeight_abs]
  exact mul_le_mul_of_nonneg_right (hv i) (prod_nonneg fun _ _ => by positivity)

theorem nodeWeight_nonneg {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) : 0 ≤ nodeWeight δ i :=
  prod_nonneg fun _ _ => by positivity

theorem weight_init {j : ℕ} {δ : Fin (j + 2) → ℝ} (hδ : StrictMono δ) {ρ : ℝ} (h : ∀ i, δ i ∈ Set.Icc 0 ρ) :
    ∑ i, nodeWeight (fun i : Fin (j + 1) => δ i.castSucc) i ≤ ρ * ∑ i, nodeWeight δ i := by
  rw [Fin.sum_univ_castSucc (f := fun i => nodeWeight δ i), mul_add, mul_sum]
  have hρ : 0 ≤ ρ := (h 0).1.trans (h 0).2
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (mul_nonneg hρ (nodeWeight_nonneg _ _))
  have hlt : δ i.castSucc < δ (Fin.last _) := hδ (Fin.castSucc_lt_last i)
  have e : nodeWeight δ i.castSucc = nodeWeight (fun i : Fin (j + 1) => δ i.castSucc) i *
      |δ i.castSucc - δ (Fin.last _)|⁻¹ := by
    have p : ∀ {n : ℕ} (d : Fin n → ℝ) (i : Fin n), nodeWeight d i = ∏ l, if l = i then 1 else |d i - d l|⁻¹ := by
      intro n d i
      unfold nodeWeight
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [if_true, one_mul]
      exact prod_congr rfl fun l hl => by rw [if_neg (ne_of_mem_erase hl)]
    rw [p, p, Fin.prod_univ_castSucc]
    congr 1
    · exact prod_congr rfl fun l _ => by simp only [Fin.castSucc_inj]
    · rw [if_neg (Fin.castSucc_lt_last i).ne']
  have a0 : 0 < |δ i.castSucc - δ (Fin.last _)| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  have a1 : |δ i.castSucc - δ (Fin.last _)| ≤ ρ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]; linarith [(h (Fin.last _)).2, (h i.castSucc).1]
  rw [e]
  have := nodeWeight_nonneg (fun i : Fin (j + 1) => δ i.castSucc) i
  calc nodeWeight (fun i : Fin (j + 1) => δ i.castSucc) i
      = |δ i.castSucc - δ (Fin.last _)| * (nodeWeight (fun i : Fin (j + 1) => δ i.castSucc) i *
        |δ i.castSucc - δ (Fin.last _)|⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by positivity)

theorem weight_cast {j : ℕ} : ∀ {m : ℕ} (hj : j ≤ m) {δ : Fin (m + 1) → ℝ}, StrictMono δ → ∀ {ρ : ℝ}, ρ ≤ 1 →
    (∀ i, δ i ∈ Set.Icc 0 ρ) →
    ∑ i, nodeWeight (fun i : Fin (j + 1) => δ (Fin.castLE (by omega) i)) i ≤
      (if j = m then 1 else ρ) * ∑ i, nodeWeight δ i := by
  intro m hj
  induction m, hj using Nat.le_induction with
  | base => intro δ _ ρ _ _; simp
  | succ m hj ih =>
    intro δ hδ ρ h1 h
    have hρ : 0 ≤ ρ := (h 0).1.trans (h 0).2
    have := ih (δ := fun i => δ i.castSucc) (hδ.comp Fin.strictMono_castSucc) h1 fun i => h _
    rw [if_neg (by omega : ¬ j = m + 1)]
    have w0 : 0 ≤ ∑ i, nodeWeight (fun i : Fin (m + 1) => δ i.castSucc) i := sum_nonneg fun i _ => nodeWeight_nonneg _ _
    refine le_trans ?_ (weight_init hδ h)
    refine this.trans ?_
    split_ifs
    · rw [one_mul]
    · exact mul_le_of_le_one_left w0 h1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value of the `j`-th derivative near `0`. -/
theorem jet_step {η : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsJet (m + 1) η g) {j : ℕ} (hj : j ≤ m) {ξ ρ B : ℝ}
    (hξ : ξ ∈ Set.Icc 0 ρ) (hρ : ρ ≤ η) (hB : ∀ x ∈ Set.Icc 0 ρ, |g (j + 1) x| ≤ B) : |g j ξ - g j 0| ≤ ρ * B := by
  rcases hξ.1.eq_or_lt with h | h
  · subst h
    have := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hξ.2⟩)
    rw [sub_self, abs_zero]; exact mul_nonneg hξ.2 this
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (g j) (g (j + 1)) h
      ((hg.1 j (by omega)).mono fun x hx => ⟨hx.1, hx.2.trans (hξ.2.trans hρ)⟩)
      fun x hx => hg.2 j (by omega) x ⟨hx.1, hx.2.trans_le (hξ.2.trans hρ)⟩
    rw [sub_zero, eq_div_iff h.ne'] at e
    rw [← e, abs_mul, abs_of_pos h, mul_comm]
    have b := hB c ⟨hc.1.le, hc.2.le.trans hξ.2⟩
    exact mul_le_mul hξ.2 b (abs_nonneg _) (h.le.trans hξ.2)

/-- A curve with small values at the nodes: size of its derivatives at `0`. -/
theorem coeff_bound {η ρ t B : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsJet (m + 1) η g) {δ : Fin (m + 1) → ℝ} (hδ : StrictMono δ)
    (h : ∀ i, δ i ∈ Set.Icc 0 ρ) (hρ : ρ ≤ η) (h1 : ρ ≤ 1) (hv : ∀ i, |g 0 (δ i)| ≤ t) {j : ℕ} (hj : j ≤ m)
    (hB : ∀ x ∈ Set.Icc 0 ρ, |g (j + 1) x| ≤ B) :
    |g j 0| ≤ j.factorial * ((if j = m then 1 else ρ) * (t * ∑ i, nodeWeight δ i)) + ρ * B := by
  have t0 : 0 ≤ t := (abs_nonneg _).trans (hv 0)
  set δ' : Fin (j + 1) → ℝ := fun i => δ (Fin.castLE (by omega) i)
  have hδ' : StrictMono δ' := hδ.comp (Fin.strictMono_castLE _)
  obtain ⟨ξ, hξ, e⟩ := dd_mvt (hg.mono (by omega : j ≤ m + 1)) hδ' fun i => ⟨(h _).1, (h _).2.trans hρ⟩
  have hξ' : ξ ∈ Set.Icc 0 ρ := ⟨(h _).1.trans hξ.1, hξ.2.trans (h _).2⟩
  have b1 := abs_dd_le δ' (fun i => g 0 (δ' i)) (t := t) fun i => hv _
  have b2 := mul_le_mul_of_nonneg_left (weight_cast hj hδ h1 h) t0
  have b3 := jet_step hg hj hξ' hρ hB
  have fp : (0 : ℝ) < j.factorial := by positivity
  have e2 : g j ξ = j.factorial * dd (fun i => g 0 (δ' i)) δ' := by rw [e]; field_simp
  have b4 : |g j ξ| ≤ j.factorial * ((if j = m then 1 else ρ) * (t * ∑ i, nodeWeight δ i)) := by
    rw [e2, abs_mul, abs_of_pos fp]
    refine mul_le_mul_of_nonneg_left ((b1.trans b2).trans_eq (by ring)) fp.le
  calc |g j 0| = |g j ξ - (g j ξ - g j 0)| := by rw [sub_sub_cancel]
    _ ≤ |g j ξ| + |g j ξ - g j 0| := abs_sub _ _
    _ ≤ _ := add_le_add b4 b3

/-- `F`, `G` as in the header, with a bound `K` for all derivatives involved. -/
structure Curves (m : ℕ) (η K : ℝ) (F : ι → ℕ → ℝ → ℝ) (G : ι × Fin (m + 1) → ι → ℕ → ℝ → ℝ) : Prop where
  jF : ∀ a, IsJet (m + 1) η (F a)
  jG : ∀ q a, IsJet (m + 1) η (G q a)
  F0 : ∀ a, ∀ l ≤ m, F a l 0 = 0
  G0 : ∀ q a, ∀ l ≤ m, G q a l 0 = if q.1 = a ∧ q.2.val = l then (l.factorial : ℝ) else 0
  K1 : 1 ≤ K
  bF : ∀ a, ∀ l ≤ m + 1, ∀ x ∈ Set.Icc 0 η, |F a l x| ≤ K
  bG : ∀ q a, ∀ l ≤ m + 1, ∀ x ∈ Set.Icc 0 η, |G q a l x| ≤ K

variable {η K : ℝ} {F : ι → ℕ → ℝ → ℝ} {G : ι × Fin (m + 1) → ι → ℕ → ℝ → ℝ}

/-- The perturbed curve. -/
noncomputable def pert (F : ι → ℕ → ℝ → ℝ) (G : ι × Fin (m + 1) → ι → ℕ → ℝ → ℝ) (θ : ℝ) (q : ι × Fin (m + 1) → ℝ)
    (a : ι) (l : ℕ) (x : ℝ) : ℝ := θ * F a l x + ∑ b, q b * G b a l x

theorem pert_jet (h : Curves m η K F G) (θ : ℝ) (q : ι × Fin (m + 1) → ℝ) (a : ι) :
    IsJet (m + 1) η (pert F G θ q a) := by
  constructor
  · intro l hl
    exact (continuousOn_const.mul ((h.jF a).1 l hl)).add
      (continuousOn_finset_sum _ fun b _ => continuousOn_const.mul ((h.jG b a).1 l hl))
  · intro l hl x hx
    have := (((h.jF a).2 l hl x hx).const_mul θ).add
      (HasDerivAt.sum (u := univ) fun b _ => ((h.jG b a).2 l hl x hx).const_mul (q b))
    convert this using 1

theorem pert_zero (h : Curves m η K F G) (θ : ℝ) (q : ι × Fin (m + 1) → ℝ) (a : ι) {l : ℕ} (hl : l ≤ m) :
    pert F G θ q a l 0 = q (a, ⟨l, by omega⟩) * l.factorial := by
  unfold pert
  rw [h.F0 a l hl, mul_zero, zero_add, sum_eq_single (a, ⟨l, by omega⟩)]
  · rw [h.G0 _ _ l hl]; simp
  · intro b _ hb
    rw [h.G0 _ _ l hl, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1 (Fin.ext h2))
  · exact fun z => absurd (mem_univ _) z

theorem pert_bound (h : Curves m η K F G) {θ : ℝ} (hθ : 0 ≤ θ) (q : ι × Fin (m + 1) → ℝ) (a : ι) {l : ℕ} (hl : l ≤ m + 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 η) : |pert F G θ q a l x| ≤ K * (θ + ∑ b, |q b|) := by
  unfold pert
  refine (abs_add _ _).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
  · rw [abs_mul, abs_of_nonneg hθ, mul_comm]; exact mul_le_mul_of_nonneg_right (h.bF a l hl x hx) hθ
  · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h.bG b a l hl x hx) (abs_nonneg _)

/-- First bound on the coefficients. -/
theorem pert_q (h : Curves m η K F G) {θ : ℝ} (hθ : 0 ≤ θ) (q : ι × Fin (m + 1) → ℝ) {δ : Fin (m + 1) → ℝ}
    (hδ : StrictMono δ) {ρ t : ℝ} (hδ1 : ∀ i, δ i ∈ Set.Icc 0 ρ) (hρ : ρ ≤ η) (h1 : ρ ≤ 1)
    (hv : ∀ a i, |pert F G θ q a 0 (δ i)| ≤ t) (hs : Fintype.card (ι × Fin (m + 1)) * (ρ * K) ≤ 1 / 2) :
    ∑ b, |q b| ≤ 2 * Fintype.card (ι × Fin (m + 1)) * (t * ∑ i, nodeWeight δ i + ρ * K * θ) := by
  have ρ0 : 0 ≤ ρ := (hδ1 0).1.trans (hδ1 0).2
  have D0 : 0 ≤ ∑ i, nodeWeight δ i := sum_nonneg fun i _ => nodeWeight_nonneg _ _
  have K0 : 0 ≤ K := zero_le_one.trans h.K1
  have Q0 : 0 ≤ ∑ b, |q b| := sum_nonneg fun b _ => abs_nonneg _
  have key : ∀ b, |q b| ≤ t * ∑ i, nodeWeight δ i + ρ * (K * (θ + ∑ b, |q b|)) := by
    rintro ⟨a, l⟩
    have t0 : 0 ≤ t := (abs_nonneg _).trans (hv a 0)
    have hl : l.val ≤ m := by omega
    have := coeff_bound (pert_jet h θ q a) hδ hδ1 hρ h1 (hv a) hl
      fun x hx => pert_bound h hθ q a (by omega) ⟨hx.1, hx.2.trans hρ⟩
    rw [pert_zero h θ q a hl, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (l.val.factorial : ℝ))] at this
    have f1 : (1:ℝ) ≤ l.val.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have T0 : 0 ≤ t * ∑ i, nodeWeight δ i := mul_nonneg t0 D0
    have R0 : 0 ≤ ρ * (K * (θ + ∑ b, |q b|)) := by positivity
    have w1 : (if l.val = m then 1 else ρ) * (t * ∑ i, nodeWeight δ i) ≤ t * ∑ i, nodeWeight δ i := by
      split_ifs
      · rw [one_mul]
      · exact mul_le_of_le_one_left T0 h1
    have f0 : (0:ℝ) < l.val.factorial := by linarith
    have w2 : |q (a, l)| * l.val.factorial ≤ (t * ∑ i, nodeWeight δ i + ρ * (K * (θ + ∑ b, |q b|))) * l.val.factorial := by
      refine this.trans ?_
      have a1 := mul_le_mul_of_nonneg_left w1 f0.le
      have a2 := le_mul_of_one_le_right R0 f1
      nlinarith
    exact le_of_mul_le_mul_right w2 f0
  have sm := sum_le_sum fun b (_ : b ∈ univ) => key b
  rw [sum_const, card_univ, nsmul_eq_mul] at sm
  set N : ℝ := ((Fintype.card (ι × Fin (m + 1)) : ℕ) : ℝ)
  set Q := ∑ b, |q b|
  have : N * (ρ * K) * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right hs Q0
  nlinarith

/-- Solvability. -/
theorem pert_solve (h : Curves m η K F G) {δ : Fin (m + 1) → ℝ} (hδ : StrictMono δ) {ρ : ℝ}
    (hδ1 : ∀ i, δ i ∈ Set.Icc 0 ρ) (hρ : ρ ≤ η) (h1 : ρ ≤ 1)
    (hs : Fintype.card (ι × Fin (m + 1)) * (ρ * K) ≤ 1 / 2) (e : ι → Fin (m + 1) → ℝ) :
    ∃ q : ι × Fin (m + 1) → ℝ, ∀ a i, pert F G 1 q a 0 (δ i) = e a i := by
  let L : (ι × Fin (m + 1) → ℝ) →ₗ[ℝ] (ι × Fin (m + 1) → ℝ) :=
    { toFun := fun q p => pert F G 0 q p.1 0 (δ p.2)
      map_add' := fun q q' => by ext p; simp [pert, add_mul, sum_add_distrib]
      map_smul' := fun c q => by ext p; simp [pert, mul_sum, mul_assoc] }
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have := pert_q h le_rfl q hδ (t := 0) hδ1 hρ h1 (fun a i => by
      have : L q (a, i) = 0 := by rw [hq]; rfl
      rw [show pert F G 0 q a 0 (δ i) = 0 from this, abs_zero]) hs
    rw [zero_mul, mul_zero, add_zero, mul_zero] at this
    ext b
    have b1 := single_le_sum (f := fun b => |q b|) (fun b _ => abs_nonneg _) (mem_univ b)
    exact abs_nonpos_iff.mp (b1.trans this)
  obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective.mp inj) fun p => e p.1 p.2 - F p.1 0 (δ p.2)
  refine ⟨q, fun a i => ?_⟩
  have : L q (a, i) = e a i - F a 0 (δ i) := by rw [hq]
  have h2 : pert F G 0 q a 0 (δ i) = e a i - F a 0 (δ i) := this
  unfold pert at h2 ⊢
  linarith

end RheoOED
