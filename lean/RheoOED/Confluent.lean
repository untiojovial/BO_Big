import RheoOED.Readings
import RheoOED.Expand

/-!
# The confluent design and the lower bound

The settings are `w₀ + w` with `0 ≤ w ≤ η`; we work with the offset `w`. The reading of a material
concentrated at `x` is the vector `(k a x 0 w)_a`, and `k a x l` is its `l`-th derivative in `w`.
As the `n = m+1` settings merge at `w = 0`, the available rules become `limitRule`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory
namespace RheoOED

variable {X ι P : Type*} [TopologicalSpace X] [Fintype ι] [Fintype P] {m : ℕ}

/-- `c₀ + Σ c a l ∂ˡk_a(x,0)/l!`: a rule using the reading and its first `m` derivatives at the end point. -/
noncomputable def limitRule (c₀ : ℝ) (c : ι → Fin (m + 1) → ℝ) (k : ι → X → ℕ → ℝ → ℝ) (x : X) : ℝ :=
  c₀ + ∑ a, ∑ l : Fin (m + 1), c a l * (k a x l 0 / l.val.factorial)

/-- Hypotheses of the universal law, part (N). The limit problem has a nondegenerate solution: the
rule with coefficients `c₀, c` has error at most `E`, reached only at the points `r i`; they number one
more than the dimension of the space of limit rules, and the weights `σ` certifying optimality are
unique up to scale and none of them vanishes. -/
structure Nondegenerate (η E : ℝ) (f : X → ℝ) (k : ι → X → ℕ → ℝ → ℝ) (c₀ : ℝ) (c : ι → Fin (m + 1) → ℝ)
    (r : P → X) (σ : P → ℝ) : Prop where
  η0 : 0 < η
  hf : Continuous f
  hk : ∀ a, ∀ l ≤ m + 1, ContinuousOn (fun p : X × ℝ => k a p.1 l p.2) (Set.univ ×ˢ Set.Icc 0 η)
  hd : ∀ a x, ∀ l < m + 1, ∀ w ∈ Set.Ioo 0 η, HasDerivAt (k a x l) (k a x (l + 1) w) w
  E0 : 0 < E
  err : ∀ x, |f x - limitRule c₀ c k x| ≤ E
  ext : ∀ x, |f x - limitRule c₀ c k x| = E → ∃ i, r i = x
  card : Fintype.card P = Fintype.card ι * (m + 1) + 2
  nz : ∀ i, σ i ≠ 0
  tv : ∑ i, |σ i| = 2
  mass : ∑ i, σ i = 0
  ann : ∀ a, ∀ l ≤ m, ∑ i, σ i * k a (r i) l 0 = 0
  val : ∑ i, σ i * f (r i) = 2 * E
  uniq : ∀ τ : P → ℝ, ∑ i, τ i = 0 → (∀ a, ∀ l ≤ m, ∑ i, τ i * k a (r i) l 0 = 0) → ∃ t, ∀ i, τ i = t * σ i

/-- `m_a`: the optimal weights applied to the first derivative that they do not annihilate. -/
noncomputable def moment (k : ι → X → ℕ → ℝ → ℝ) (r : P → X) (σ : P → ℝ) (m : ℕ) (a : ι) : ℝ :=
  (∑ i, σ i * k a (r i) (m + 1) 0) / (m + 1).factorial

/-- `A = -Σ κ_a m_a`, the price of separating the settings. -/
noncomputable def slopeA (k : ι → X → ℕ → ℝ → ℝ) (c : ι → Fin (m + 1) → ℝ) (r : P → X) (σ : P → ℝ) : ℝ :=
  -∑ a, c a (Fin.last m) * moment k r σ m a

/-- `B = 2 Σ |κ_a|`, the price of the noise. -/
noncomputable def noiseB (c : ι → Fin (m + 1) → ℝ) : ℝ := 2 * ∑ a, |c a (Fin.last m)|

variable {η E : ℝ} {f : X → ℝ} {k : ι → X → ℕ → ℝ → ℝ} {c₀ : ℝ} {c : ι → Fin (m + 1) → ℝ} {r : P → X} {σ : P → ℝ}

theorem rule_pair (τ : P → ℝ) : ∑ i, τ i * limitRule c₀ c k (r i) =
    c₀ * ∑ i, τ i + ∑ a, ∑ l : Fin (m + 1), c a l * ((∑ i, τ i * k a (r i) l 0) / l.val.factorial) := by
  simp only [limitRule, mul_add, sum_add_distrib, mul_sum, sum_div]
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    ring

variable (σ) in
/-- Sign of a weight. -/
noncomputable def sg (i : P) : ℝ := σ i / |σ i|

namespace Nondegenerate
variable (h : Nondegenerate η E f k c₀ c r σ)
include h

theorem sg_mul (i : P) : sg σ i * σ i = |σ i| := by
  have := abs_pos.mpr (h.nz i)
  unfold sg; rw [div_mul_eq_mul_div, ← abs_mul_abs_self, mul_div_assoc, div_self this.ne', mul_one]

theorem sg_abs (i : P) : |sg σ i| = 1 := by
  have := abs_pos.mpr (h.nz i)
  unfold sg; rw [abs_div, abs_abs, div_self this.ne']

theorem sg_sq (i : P) : sg σ i * sg σ i = 1 := by rw [← abs_mul_abs_self, h.sg_abs, one_mul]

/-- At the points of the certificate the error is `±E`, with the sign of the weight. -/
theorem err_at (i : P) : f (r i) - limitRule c₀ c k (r i) = sg σ i * E := by
  have t : ∑ i, σ i * (f (r i) - limitRule c₀ c k (r i)) = ∑ i, |σ i| * E := by
    simp only [mul_sub, sum_sub_distrib]
    rw [h.val, rule_pair, h.mass, ← sum_mul, h.tv]
    have : ∑ a, ∑ l : Fin (m + 1), c a l * ((∑ i, σ i * k a (r i) l 0) / l.val.factorial) = 0 :=
      sum_eq_zero fun a _ => sum_eq_zero fun l _ => by rw [h.ann a l (by omega)]; simp
    rw [this]; ring
  have le : ∀ i ∈ univ, σ i * (f (r i) - limitRule c₀ c k (r i)) ≤ |σ i| * E := fun i _ => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.err _) (abs_nonneg _)
  have := (sum_eq_sum_iff_of_le le).mp t i (mem_univ i)
  have s2 := h.sg_sq i
  have s1 := h.sg_mul i
  rw [← s1] at this
  refine mul_left_cancel₀ (h.nz i) (this.trans (by ring))

theorem coeff_card [DecidableEq ι] :
    Module.finrank ℝ (P → ℝ) = Module.finrank ℝ ((ℝ × (ι × Fin (m + 1) → ℝ)) × ℝ) := by
  simp [Module.finrank_prod, h.card]; ring

/-- Weights with prescribed total mass, jets and signed mass. -/
theorem dual [DecidableEq ι] : ∃ S : ι × Fin (m + 1) → P → ℝ, (∀ b, ∑ i, S b i = 0) ∧ (∀ b, ∑ i, sg σ i * S b i = 0) ∧
    ∀ b a, ∀ l ≤ m, ∑ i, S b i * k a (r i) l 0 = if b.1 = a ∧ b.2.val = l then (l.factorial : ℝ) else 0 := by
  let L : (P → ℝ) →ₗ[ℝ] (ℝ × (ι × Fin (m + 1) → ℝ)) × ℝ :=
    { toFun := fun τ => ((∑ i, τ i, fun b => ∑ i, τ i * k b.1 (r i) b.2 0), ∑ i, sg σ i * τ i)
      map_add' := fun u v => by
        ext <;> simp [add_mul, mul_add, sum_add_distrib]
      map_smul' := fun t u => by
        ext <;> simp [mul_sum, mul_assoc, mul_left_comm] }
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro τ hτ
    have h1 : ∑ i, τ i = 0 := congrArg (fun z => z.1.1) hτ
    have h2 : ∀ b : ι × Fin (m + 1), ∑ i, τ i * k b.1 (r i) b.2 0 = 0 := fun b => congrFun (congrArg (fun z => z.1.2) hτ) b
    have h3 : ∑ i, sg σ i * τ i = 0 := congrArg (fun z => z.2) hτ
    obtain ⟨t, ht⟩ := h.uniq τ h1 fun a l hl => h2 (a, ⟨l, by omega⟩)
    have : t * 2 = 0 := by
      rw [← h3, ← h.tv, mul_sum]
      exact sum_congr rfl fun i _ => by rw [ht, ← h.sg_mul]; ring
    have t0 : t = 0 := by linarith
    ext i; rw [ht, t0, zero_mul]; rfl
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.coeff_card).mp inj
  choose S hS using fun b : ι × Fin (m + 1) => sur ((0, Pi.single b (b.2.val.factorial : ℝ)), 0)
  refine ⟨S, fun b => congrArg (fun z => z.1.1) (hS b), fun b => congrArg (fun z => z.2) (hS b), fun b a l hl => ?_⟩
  have := congrFun (congrArg (fun z => z.1.2) (hS b)) (a, ⟨l, by omega⟩)
  change ∑ i, S b i * k a (r i) l 0 = (Pi.single b (b.2.val.factorial : ℝ) : ι × Fin (m + 1) → ℝ) (a, ⟨l, by omega⟩) at this
  rw [this, Pi.single_apply]
  by_cases hb : (a, (⟨l, by omega⟩ : Fin (m + 1))) = b
  · subst hb; simp
  · rw [if_neg hb, if_neg]
    rintro ⟨h1, h2⟩; exact hb (Prod.ext h1.symm (Fin.ext h2.symm))

/-- A limit rule with prescribed values at the points, when the certificate allows it. -/
theorem solve_rule [DecidableEq ι] {y : P → ℝ} (hy : ∑ i, σ i * y i = 0) :
    ∃ (b₀ : ℝ) (b : ι → Fin (m + 1) → ℝ), ∀ i, limitRule b₀ b k (r i) = y i := by
  obtain ⟨S, S0, S1, S2⟩ := h.dual
  let L : ((ℝ × (ι × Fin (m + 1) → ℝ)) × ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun z i => limitRule z.1.1 (fun a l => z.1.2 (a, l)) k (r i) + z.2 * sg σ i
      map_add' := fun u v => by
        ext i; simp [limitRule, add_mul, sum_add_distrib]; ring
      map_smul' := fun t u => by
        ext i; simp [limitRule, mul_add, mul_sum, mul_assoc] }
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨b₀, b⟩, t⟩ hz
    have hz' : ∀ i, limitRule b₀ (fun a l => b (a, l)) k (r i) + t * sg σ i = 0 := fun i => congrFun hz i
    have pair : ∀ τ : P → ℝ, b₀ * ∑ i, τ i + ∑ a, ∑ l : Fin (m + 1), b (a, l) * ((∑ i, τ i * k a (r i) l 0) / l.val.factorial)
        + t * ∑ i, sg σ i * τ i = 0 := by
      intro τ
      rw [← rule_pair, mul_sum, ← sum_add_distrib]
      refine sum_eq_zero fun i _ => ?_
      have := hz' i
      calc _ = τ i * (limitRule b₀ (fun a l => b (a, l)) k (r i) + t * sg σ i) := by ring
        _ = 0 := by rw [this, mul_zero]
    have t0 : t = 0 := by
      have := pair σ
      rw [h.mass, mul_zero, zero_add] at this
      have z : ∑ a, ∑ l : Fin (m + 1), b (a, l) * ((∑ i, σ i * k a (r i) l 0) / l.val.factorial) = 0 :=
        sum_eq_zero fun a _ => sum_eq_zero fun l _ => by rw [h.ann a l (by omega)]; simp
      rw [z, zero_add] at this
      have z2 : ∑ i, sg σ i * σ i = 2 := by rw [← h.tv]; exact sum_congr rfl fun i _ => h.sg_mul i
      rw [z2] at this; linarith
    have b1 : ∀ d, b d = 0 := by
      rintro ⟨a, l⟩
      have := pair (S (a, l))
      rw [S0, S1, mul_zero, mul_zero, zero_add, add_zero, sum_eq_single a, sum_eq_single l] at this
      · rw [S2 _ _ _ (by omega : l.val ≤ m)] at this
        simpa [Nat.factorial_ne_zero] using this
      · intro l' _ hl'
        rw [S2 _ _ _ (by omega : l'.val ≤ m), if_neg fun z => hl' (Fin.ext z.2.symm)]; simp
      · simp
      · intro a' _ ha'
        refine sum_eq_zero fun l' _ => ?_
        rw [S2 _ _ _ (by omega : l'.val ≤ m), if_neg fun z => ha' z.1.symm]; simp
      · simp
    have cP : 0 < Fintype.card P := by rw [h.card]; omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp cP
    have := hz' i
    simp only [limitRule, b1, zero_mul, sum_const_zero, t0, add_zero] at this
    ext <;> simp [this, b1, t0]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.coeff_card.symm).mp inj
  obtain ⟨⟨⟨b₀, b⟩, t⟩, hz⟩ := sur y
  have hz' : ∀ i, limitRule b₀ (fun a l => b (a, l)) k (r i) + t * sg σ i = y i := fun i => congrFun hz i
  have t0 : t = 0 := by
    have e1 : ∑ i, σ i * (limitRule b₀ (fun a l => b (a, l)) k (r i) + t * sg σ i) = 0 := by
      rw [← hy]; exact sum_congr rfl fun i _ => by rw [hz' i]
    simp only [mul_add, sum_add_distrib] at e1
    rw [rule_pair, h.mass, mul_zero, zero_add] at e1
    have z : ∑ a, ∑ l : Fin (m + 1), b (a, l) * ((∑ i, σ i * k a (r i) l 0) / l.val.factorial) = 0 :=
      sum_eq_zero fun a _ => sum_eq_zero fun l _ => by rw [h.ann a l (by omega)]; simp
    have z2 : ∑ i, σ i * (t * sg σ i) = t * 2 := by
      rw [← h.tv, mul_sum]; exact sum_congr rfl fun i _ => by rw [← h.sg_mul]; ring
    rw [z, z2] at e1; linarith
  exact ⟨b₀, fun a l => b (a, l), fun i => by have := hz' i; rwa [t0, zero_mul, add_zero] at this⟩

theorem jet (a : ι) (x : X) : IsJet (m + 1) η (k a x) :=
  ⟨fun l hl => (h.hk a l hl).comp (Continuous.prodMk_right x).continuousOn fun _ hw => ⟨trivial, hw⟩,
    fun l hl w hw => h.hd a x l hl w hw⟩

theorem cont_x (a : ι) {l : ℕ} (hl : l ≤ m + 1) {w : ℝ} (hw : w ∈ Set.Icc 0 η) : Continuous fun x => k a x l w := by
  have := (h.hk a l hl).comp (Continuous.prodMk_left w).continuousOn (s := Set.univ) fun x hx => ⟨hx, hw⟩
  exact continuous_iff_continuousOn_univ.mpr this

end Nondegenerate

/-- The curve traced by the readings of signed weights `τ`. -/
noncomputable def curve (k : ι → X → ℕ → ℝ → ℝ) (r : P → X) (τ : P → ℝ) (a : ι) (l : ℕ) (x : ℝ) : ℝ :=
  ∑ i, τ i * k a (r i) l x

theorem curve_jet (h : Nondegenerate η E f k c₀ c r σ) (τ : P → ℝ) (a : ι) : IsJet (m + 1) η (curve k r τ a) := by
  constructor
  · intro l hl
    exact continuousOn_finset_sum _ fun i _ => continuousOn_const.mul ((h.jet a (r i)).1 l hl)
  · intro l hl x hx
    have := HasDerivAt.sum (u := univ) fun i _ => ((h.jet a (r i)).2 l hl x hx).const_mul (τ i)
    convert this using 1

/-- The curves of the certificate and of the dual weights satisfy the hypotheses of `pert_expand`. -/
theorem curves [DecidableEq ι] (h : Nondegenerate η E f k c₀ c r σ) {S : ι × Fin (m + 1) → P → ℝ}
    (hS : ∀ b a, ∀ l ≤ m, ∑ i, S b i * k a (r i) l 0 = if b.1 = a ∧ b.2.val = l then (l.factorial : ℝ) else 0) :
    ∃ K, Curves m η K (curve k r σ) (fun b => curve k r (S b)) := by
  have bd : ∀ (τ : P → ℝ) (a : ι) (l : ℕ), ∃ K, l ≤ m + 1 → ∀ x ∈ Set.Icc 0 η, |curve k r τ a l x| ≤ K := by
    intro τ a l
    by_cases hl : l ≤ m + 1
    · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ((curve_jet h τ a).1 l hl)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun z => absurd z hl⟩
  choose K1 h1 using bd
  set K := 1 + ∑ a, ∑ l ∈ range (m + 2), |K1 σ a l| + ∑ b, ∑ a, ∑ l ∈ range (m + 2), |K1 (S b) a l|
  have p1 : 0 ≤ ∑ a, ∑ l ∈ range (m + 2), |K1 σ a l| := by positivity
  have p2 : 0 ≤ ∑ b, ∑ a, ∑ l ∈ range (m + 2), |K1 (S b) a l| := by positivity
  have q : ∀ τ a l, l ≤ m + 1 → K1 τ a l ≤ ∑ a, ∑ l ∈ range (m + 2), |K1 τ a l| := fun τ a l hl =>
    (le_abs_self _).trans ((single_le_sum (f := fun l => |K1 τ a l|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))).trans
      (single_le_sum (f := fun a => ∑ l ∈ range (m + 2), |K1 τ a l|) (fun _ _ => by positivity) (mem_univ a)))
  refine ⟨K, fun a => curve_jet h σ a, fun b a => curve_jet h (S b) a, fun a l hl => h.ann a l hl, fun b a l hl => hS b a l hl,
    by simp only [K]; linarith, fun a l hl x hx => ?_, fun b a l hl x hx => ?_⟩
  · refine (h1 σ a l hl x hx).trans ((q σ a l hl).trans ?_)
    simp only [K]; linarith
  · refine (h1 (S b) a l hl x hx).trans ((q (S b) a l hl).trans ?_)
    have := single_le_sum (f := fun b => ∑ a, ∑ l ∈ range (m + 2), |K1 (S b) a l|) (fun _ _ => by positivity) (mem_univ b)
    simp only [K]; linarith

end RheoOED
