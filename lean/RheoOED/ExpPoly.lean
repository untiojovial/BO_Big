import Mathlib

/-!
# Exponential polynomials through differential operators

`Op L` is the composition of the operators `h ↦ h' + μ h`, `μ ∈ L`, and `V L` its kernel: the functions
`Σ P_μ(x) e^{-μx}` with `deg P_μ` below the multiplicity of `μ` in `L`. Repeated exponents need no
separate treatment. We prove that `V L` has dimension `|L|`, that a nonzero element has fewer than
`|L|` real zeros, and that interpolation at `|L|` points is always possible.
-/

open Finset
open scoped ContDiff
namespace RheoOED

noncomputable def dop (μ : ℝ) (h : ℝ → ℝ) : ℝ → ℝ := fun x => deriv h x + μ * h x

noncomputable def Op : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], h => h
  | μ :: L, h => Op L (dop μ h)

theorem dop_smooth (μ : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (dop μ h) :=
  (contDiff_infty_iff_deriv.mp hh).2.add (contDiff_const.mul hh)

theorem smooth_diff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : Differentiable ℝ h := (contDiff_infty_iff_deriv.mp hh).1

theorem dop_add (μ : ℝ) {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) :
    dop μ (h + g) = dop μ h + dop μ g := by
  ext x
  have e : deriv (h + g) x = deriv h x + deriv g x := deriv_add (smooth_diff hh x) (smooth_diff hg x)
  simp only [dop, Pi.add_apply, e]; ring

theorem dop_smul (μ c : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : dop μ (c • h) = c • dop μ h := by
  ext x; simp only [dop, Pi.smul_apply, smul_eq_mul]
  rw [show (c • h) = fun y => c * h y from rfl, deriv_const_mul _ (smooth_diff hh x)]; ring

theorem dop_zero (μ : ℝ) : dop μ 0 = 0 := by
  ext x; simp [dop]

theorem dop_comm (μ ν : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : dop μ (dop ν h) = dop ν (dop μ h) := by
  have h1 := (contDiff_infty_iff_deriv.mp hh).2
  have e : ∀ c x, deriv (dop c h) x = deriv (deriv h) x + c * deriv h x := fun c x =>
    ((smooth_diff h1 x).hasDerivAt.add ((smooth_diff hh x).hasDerivAt.const_mul c)).deriv
  ext x
  show deriv (dop ν h) x + μ * (deriv h x + ν * h x) = deriv (dop μ h) x + ν * (deriv h x + μ * h x)
  rw [e, e]; ring

theorem Op_smooth : ∀ (L : List ℝ) {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ (Op L h)
  | [], _, hh => hh
  | μ :: L, _, hh => Op_smooth L (dop_smooth μ hh)

theorem Op_add : ∀ (L : List ℝ) {h g : ℝ → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ g → Op L (h + g) = Op L h + Op L g
  | [], _, _, _, _ => rfl
  | μ :: L, h, g, hh, hg => by
    show Op L (dop μ (h + g)) = _
    rw [dop_add μ hh hg, Op_add L (dop_smooth μ hh) (dop_smooth μ hg)]; rfl

theorem Op_smul : ∀ (L : List ℝ) (c : ℝ) {h : ℝ → ℝ}, ContDiff ℝ ∞ h → Op L (c • h) = c • Op L h
  | [], _, _, _ => rfl
  | μ :: L, c, h, hh => by
    show Op L (dop μ (c • h)) = _
    rw [dop_smul μ c hh, Op_smul L c (dop_smooth μ hh)]; rfl

theorem Op_zero : ∀ L : List ℝ, Op L 0 = 0
  | [] => rfl
  | μ :: L => by show Op L (dop μ 0) = 0; rw [dop_zero, Op_zero L]

theorem Op_dop : ∀ (L : List ℝ) (μ : ℝ) {h : ℝ → ℝ}, ContDiff ℝ ∞ h → Op L (dop μ h) = dop μ (Op L h)
  | [], _, _, _ => rfl
  | ν :: L, μ, h, hh => by
    show Op L (dop ν (dop μ h)) = dop μ (Op L (dop ν h))
    rw [dop_comm ν μ hh, Op_dop L μ (dop_smooth ν hh)]

theorem Op_append : ∀ (L L' : List ℝ) (h : ℝ → ℝ), Op (L ++ L') h = Op L' (Op L h)
  | [], _, _ => rfl
  | μ :: L, L', h => Op_append L L' (dop μ h)

theorem Op_perm {L L' : List ℝ} (p : L.Perm L') : ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → Op L h = Op L' h := by
  induction p with
  | nil => intro h _; rfl
  | cons μ _ ih => intro h hh; exact ih (dop_smooth μ hh)
  | swap μ ν L => intro h hh; show Op L (dop μ (dop ν h)) = Op L (dop ν (dop μ h)); rw [dop_comm μ ν hh]
  | trans _ _ ih1 ih2 => intro h hh; rw [ih1 hh, ih2 hh]

/-- Exponential polynomials with exponents `L`. -/
noncomputable def V (L : List ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ Op L h = 0}
  add_mem' := fun {h g} hh hg => ⟨hh.1.add hg.1, by rw [Op_add L hh.1 hg.1, hh.2, hg.2, add_zero]⟩
  zero_mem' := ⟨contDiff_const, Op_zero L⟩
  smul_mem' := fun c h hh => ⟨contDiff_const.smul hh.1, by rw [Op_smul L c hh.1, hh.2, smul_zero]⟩

theorem mem_V {L : List ℝ} {h : ℝ → ℝ} : h ∈ V L ↔ ContDiff ℝ ∞ h ∧ Op L h = 0 := Iff.rfl

theorem V_perm {L L' : List ℝ} (p : L.Perm L') : V L = V L' := by
  ext h; constructor
  · exact fun hh => ⟨hh.1, by rw [← Op_perm p hh.1]; exact hh.2⟩
  · exact fun hh => ⟨hh.1, by rw [Op_perm p hh.1]; exact hh.2⟩

theorem V_cons_le (μ : ℝ) (L : List ℝ) : V L ≤ V (μ :: L) := fun h hh => ⟨hh.1, by
  show Op L (dop μ h) = 0
  rw [Op_dop L μ hh.1, hh.2, dop_zero]⟩

theorem mem_cons {μ : ℝ} {L : List ℝ} {h : ℝ → ℝ} (hh : h ∈ V (μ :: L)) : dop μ h ∈ V L :=
  ⟨dop_smooth μ hh.1, hh.2⟩

/-! ### Exponentials -/

noncomputable def ex (μ : ℝ) : ℝ → ℝ := fun x => Real.exp (-(μ * x))

theorem ex_smooth (μ : ℝ) : ContDiff ℝ ∞ (ex μ) := by unfold ex; fun_prop

theorem ex_pos (μ x : ℝ) : 0 < ex μ x := Real.exp_pos _

theorem ex_deriv (μ x : ℝ) : HasDerivAt (ex μ) (-μ * ex μ x) x := by
  unfold ex
  have := ((hasDerivAt_id x).const_mul μ).neg.exp
  convert this using 1; simp; ring

theorem dop_ex (μ ν : ℝ) : dop μ (ex ν) = (μ - ν) • ex ν := by
  ext x; simp only [dop, Pi.smul_apply, smul_eq_mul]; rw [(ex_deriv ν x).deriv]; ring

theorem Op_ex : ∀ (L : List ℝ) (ν : ℝ), Op L (ex ν) = (L.map fun μ => μ - ν).prod • ex ν
  | [], ν => by simp [Op]
  | μ :: L, ν => by
    show Op L (dop μ (ex ν)) = _
    rw [dop_ex, Op_smul L _ (ex_smooth ν), Op_ex L ν, List.map_cons, List.prod_cons, smul_smul]

theorem ex_mem {L : List ℝ} {ν : ℝ} (h : ν ∈ L) : ex ν ∈ V L := by
  refine ⟨ex_smooth ν, ?_⟩
  have : (L.map fun μ => μ - ν).prod = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨ν, h, sub_self ν⟩)
  rw [Op_ex, this, zero_smul]

theorem shift_deriv (μ : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (μ * y) * h y) (Real.exp (μ * x) * dop μ h x) x := by
  have a := ((hasDerivAt_id x).const_mul μ).exp.mul (smooth_diff hh x).hasDerivAt
  convert a using 1; simp [dop]; ring

theorem dop_eq_zero {μ : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : dop μ h = 0) : h = h 0 • ex μ := by
  have c := is_const_of_deriv_eq_zero (fun x => (shift_deriv μ hh x).differentiableAt)
    fun x => by rw [(shift_deriv μ hh x).deriv, h0]; simp
  ext x
  have := c x 0
  simp only [mul_zero, Real.exp_zero, one_mul] at this
  simp only [Pi.smul_apply, smul_eq_mul, ex]
  rw [← this, Real.exp_neg]; field_simp

/-! ### Zeros -/

/-- `h` has at least `k` real zeros. -/
def Zer (k : ℕ) (h : ℝ → ℝ) : Prop := ∃ z : Fin k → ℝ, StrictMono z ∧ ∀ i, h (z i) = 0

/-- `h` has at least `k` real zeros, all to the right of a point where it has the sign of `ε`. -/
def Zig (k : ℕ) (ε : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ (x : ℝ) (z : Fin k → ℝ), StrictMono z ∧ (∀ i, x < z i) ∧ (∀ i, h (z i) = 0) ∧ 0 < ε * h x

theorem rolle_dop (μ : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {k : ℕ} {z : Fin (k + 1) → ℝ} (hz : StrictMono z)
    (h0 : ∀ i, h (z i) = 0) : ∃ y : Fin k → ℝ, StrictMono y ∧ (∀ i, z i.castSucc < y i) ∧ ∀ i, dop μ h (y i) = 0 := by
  have key : ∀ i : Fin k, ∃ y ∈ Set.Ioo (z i.castSucc) (z i.succ), dop μ h y = 0 := fun i => by
    obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_zero (hz (Fin.castSucc_lt_succ i))
      (fun x _ => (shift_deriv μ hh x).continuousAt.continuousWithinAt) (by simp only [h0, mul_zero])
      fun x _ => shift_deriv μ hh x
    exact ⟨y, hy, (mul_eq_zero.mp e).resolve_left (Real.exp_pos _).ne'⟩
  choose y hy hy0 using key
  refine ⟨y, fun i j hij => ?_, fun i => (hy i).1, hy0⟩
  have : z i.succ ≤ z j.castSucc := hz.monotone (by rw [Fin.le_def]; simp; exact hij)
  exact (hy i).2.trans (this.trans_lt (hy j).1)

theorem Zer.dop {k : ℕ} {h : ℝ → ℝ} (μ : ℝ) (hh : ContDiff ℝ ∞ h) (H : Zer (k + 1) h) : Zer k (dop μ h) := by
  obtain ⟨z, hz, h0⟩ := H
  obtain ⟨y, hy, -, y0⟩ := rolle_dop μ hh hz h0
  exact ⟨y, hy, y0⟩

theorem Zig.dop {k : ℕ} {ε : ℝ} {h : ℝ → ℝ} (μ : ℝ) (hh : ContDiff ℝ ∞ h) (H : Zig (k + 1) ε h) : Zig k (-ε) (dop μ h) := by
  obtain ⟨x, z, hz, hx, h0, hs⟩ := H
  obtain ⟨y, hy, yz, y0⟩ := rolle_dop μ hh hz h0
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope _ _ (hx 0)
    (fun x _ => (shift_deriv μ hh x).continuousAt.continuousWithinAt) fun x _ => shift_deriv μ hh x
  refine ⟨c, y, hy, fun i => hc.2.trans_le ((hz.monotone (Fin.zero_le _)).trans (yz i).le), y0, ?_⟩
  rw [h0, mul_zero, zero_sub] at e
  have p1 := Real.exp_pos (μ * c)
  have p2 := Real.exp_pos (μ * x)
  have p3 : 0 < z 0 - x := sub_pos.mpr (hx 0)
  have : Real.exp (μ * c) * (-ε * RheoOED.dop μ h c) = Real.exp (μ * x) * (ε * h x) / (z 0 - x) := by
    calc _ = -ε * (Real.exp (μ * c) * RheoOED.dop μ h c) := by ring
      _ = _ := by rw [e]; ring
  exact (pos_iff_pos_of_mul_pos (this ▸ by positivity : 0 < Real.exp (μ * c) * (-ε * RheoOED.dop μ h c))).mp p1

theorem Zer.Op : ∀ (L : List ℝ) {k : ℕ} {h : ℝ → ℝ}, ContDiff ℝ ∞ h → Zer (k + L.length) h → Zer k (Op L h)
  | [], _, _, _, H => H
  | μ :: L, _, _, hh, H => Zer.Op L (dop_smooth μ hh) (Zer.dop μ hh H)

theorem Zig.Op : ∀ (L : List ℝ) {k : ℕ} {ε : ℝ} {h : ℝ → ℝ}, ContDiff ℝ ∞ h → Zig (k + L.length) ε h →
    Zig k ((-1) ^ L.length * ε) (Op L h)
  | [], _, _, _, _, H => by simpa using H
  | μ :: L, _, ε, _, hh, H => by
    have := Zig.Op L (dop_smooth μ hh) (Zig.dop μ hh H)
    rw [List.length_cons, pow_succ, mul_assoc, neg_one_mul]; exact this

/-- A nonzero exponential polynomial has fewer than `|L|` zeros. -/
theorem eq_zero_of_Zer : ∀ (L : List ℝ) {h : ℝ → ℝ}, h ∈ V L → Zer L.length h → h = 0
  | [], _, hh, _ => hh.2
  | μ :: L, h, hh, H => by
    have d := eq_zero_of_Zer L (mem_cons hh) (Zer.dop μ hh.1 H)
    have e := dop_eq_zero hh.1 d
    obtain ⟨z, -, hz⟩ := H
    have := hz ⟨0, Nat.succ_pos _⟩
    rw [e, Pi.smul_apply, smul_eq_mul] at this
    rw [e, (mul_eq_zero.mp this).resolve_right (ex_pos _ _).ne', zero_smul]

theorem Zer_of_finset {h : ℝ → ℝ} {s : Finset ℝ} {k : ℕ} (hk : k ≤ s.card) (hs : ∀ x ∈ s, h x = 0) : Zer k h := by
  refine ⟨fun i => s.orderEmbOfFin rfl (Fin.castLE hk i), fun i j hij => ?_, fun i => hs _ (s.orderEmbOfFin_mem rfl _)⟩
  exact (s.orderEmbOfFin rfl).strictMono (by simpa using hij)

/-! ### Dimension and interpolation -/

theorem solve_dop (μ c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ∃ h, ContDiff ℝ ∞ h ∧ dop μ h = g ∧ h 0 = c := by
  set F : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, Real.exp (μ * s) * g s
  have cont : Continuous fun s => Real.exp (μ * s) * g s := by have := hg.continuous; fun_prop
  have dF : ∀ x, HasDerivAt F (Real.exp (μ * x) * g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  have sF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr ⟨fun x => (dF x).differentiableAt, by
    have : deriv F = fun x => Real.exp (μ * x) * g x := by ext x; exact (dF x).deriv
    rw [this]; exact (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => Real.exp (μ * x)).mul hg⟩
  refine ⟨fun x => ex μ x * (c + F x), (ex_smooth μ).mul (contDiff_const.add sF), ?_, by simp [ex, F]⟩
  ext x
  have := (ex_deriv μ x).mul ((dF x).const_add c)
  have d : deriv (fun x => ex μ x * (c + F x)) x = _ := this.deriv
  show deriv (fun x => ex μ x * (c + F x)) x + μ * (ex μ x * (c + F x)) = g x
  rw [d]
  have e : ex μ x * Real.exp (μ * x) = 1 := by unfold ex; rw [← Real.exp_add]; simp
  linear_combination g x * e

/-- `V (μ :: L)` is `V L` plus one dimension. -/
theorem V_equiv (μ : ℝ) (L : List ℝ) : Nonempty (V (μ :: L) ≃ₗ[ℝ] ℝ × V L) := by
  let T : V (μ :: L) →ₗ[ℝ] ℝ × V L :=
    { toFun := fun h => (h.1 0, ⟨dop μ h.1, mem_cons h.2⟩)
      map_add' := fun h g => by
        refine Prod.ext rfl (Subtype.ext ?_)
        exact dop_add μ h.2.1 g.2.1
      map_smul' := fun c h => by
        refine Prod.ext rfl (Subtype.ext ?_)
        exact dop_smul μ c h.2.1 }
  refine ⟨LinearEquiv.ofBijective T ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro h hT
    have h1 : h.1 0 = 0 := congrArg Prod.fst hT
    have h2 : dop μ h.1 = 0 := congrArg (fun z => (z.2 : ℝ → ℝ)) hT
    ext1; rw [dop_eq_zero h.2.1 h2, h1, zero_smul]; rfl
  · rintro ⟨c, g⟩
    obtain ⟨h, hh, e, h0⟩ := solve_dop μ c g.2.1
    refine ⟨⟨h, hh, by show Op L (dop μ h) = 0; rw [e]; exact g.2.2⟩, Prod.ext h0 (Subtype.ext e)⟩

theorem V_finite : ∀ L : List ℝ, Module.Finite ℝ (V L) ∧ Module.finrank ℝ (V L) = L.length
  | [] => by
    have : V [] = ⊥ := by
      ext h; simp only [mem_V, Submodule.mem_bot]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ contDiff_const, h⟩⟩
    rw [this]; exact ⟨inferInstance, by simp⟩
  | μ :: L => by
    obtain ⟨T⟩ := V_equiv μ L
    obtain ⟨h1, h2⟩ := V_finite L
    haveI := h1
    refine ⟨Module.Finite.equiv T.symm, ?_⟩
    rw [T.finrank_eq, Module.finrank_prod, h2]; simp [add_comm]

instance (L : List ℝ) : Module.Finite ℝ (V L) := (V_finite L).1

/-- Interpolation at `|L|` points. -/
theorem interp (L : List ℝ) {s : Finset ℝ} (hs : s.card = L.length) (y : ℝ → ℝ) : ∃ h ∈ V L, ∀ x ∈ s, h x = y x := by
  let T : V L →ₗ[ℝ] (s → ℝ) := { toFun := fun h x => h.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro h hT
    ext1
    exact eq_zero_of_Zer L h.2 (Zer_of_finset hs.ge fun x hx => congrFun hT ⟨x, hx⟩)
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [(V_finite L).2]; simp [hs])).mp inj
  obtain ⟨h, hh⟩ := this fun x => y x
  exact ⟨h.1, h.2, fun x hx => congrFun hh ⟨x, hx⟩⟩

/-! ### The functions `xˡ e^{-τx}/l!` -/

noncomputable def pe (τ : ℝ) (l : ℕ) : ℝ → ℝ := fun x => x ^ l * Real.exp (-(τ * x)) / l.factorial

theorem pe_zero (τ : ℝ) : pe τ 0 = ex τ := by ext x; simp [pe, ex]

theorem pe_smooth (τ : ℝ) (l : ℕ) : ContDiff ℝ ∞ (pe τ l) := by unfold pe; fun_prop

theorem dop_pe (τ : ℝ) (l : ℕ) : dop τ (pe τ (l + 1)) = pe τ l := by
  ext x
  have h : HasDerivAt (pe τ (l + 1)) (((l + 1 : ℕ) * x ^ l * Real.exp (-(τ * x)) + x ^ (l + 1) * (-τ * Real.exp (-(τ * x)))) /
      (l + 1).factorial) x := by
    have := ((hasDerivAt_pow (l + 1) x).mul (ex_deriv τ x)).div_const ((l + 1).factorial : ℝ)
    simpa using this
  unfold dop
  rw [h.deriv]; unfold pe
  rw [Nat.factorial_succ]; push_cast
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem Op_pe (τ : ℝ) : ∀ (j l : ℕ), Op (List.replicate j τ) (pe τ (j + l)) = pe τ l
  | 0, l => by simp [Op]
  | j + 1, l => by
    show Op (List.replicate j τ) (dop τ (pe τ (j + 1 + l))) = _
    rw [show j + 1 + l = j + l + 1 by ring, dop_pe, Op_pe τ j l]

theorem pe_mem (τ : ℝ) {j l : ℕ} (h : l < j) : pe τ l ∈ V (List.replicate j τ) := by
  refine ⟨pe_smooth τ l, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = l + (i + 1) := ⟨j - l - 1, by omega⟩
  have e : Op (List.replicate l τ) (pe τ l) = pe τ 0 := Op_pe τ l 0
  rw [List.replicate_add, Op_append, e, pe_zero]
  exact (ex_mem (by simp)).2

/-- `V (0 :: τ, …, τ)` consists of the functions `c₀ + Σ_{l<j} c_l xˡ e^{-τx}/l!`. -/
theorem V_conf {τ : ℝ} (hτ : τ ≠ 0) : ∀ (j : ℕ) {h : ℝ → ℝ}, h ∈ V (List.replicate j τ ++ [0]) →
    ∃ (c₀ : ℝ) (c : ℕ → ℝ), ∀ x, h x = c₀ + ∑ l ∈ range j, c l * pe τ l x
  | 0, h, hh => by
    have := dop_eq_zero hh.1 (show dop 0 h = 0 from hh.2)
    exact ⟨h 0, 0, fun x => by conv_lhs => rw [this]
                               simp [ex]⟩
  | j + 1, h, hh => by
    obtain ⟨c₀, c, hc⟩ := V_conf hτ j (h := dop τ h) (mem_cons hh)
    set g : ℝ → ℝ := (c₀ / τ) • ex 0 + ∑ l ∈ range j, c l • pe τ (l + 1) with hg
    have sm : ∀ (a : ℝ) {u : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ (a • u) := fun a u hu => contDiff_const.smul hu
    have ss : ∀ s : Finset ℕ, ContDiff ℝ ∞ (∑ l ∈ s, c l • pe τ (l + 1)) := fun s => by
      have : (∑ l ∈ s, c l • pe τ (l + 1)) = fun x => ∑ l ∈ s, (c l • pe τ (l + 1)) x := by ext x; rw [Finset.sum_apply]
      rw [this]; exact ContDiff.sum fun l _ => sm _ (pe_smooth τ (l + 1))
    have sg := ss (range j)
    have s0 : ContDiff ℝ ∞ ((c₀ / τ) • ex 0) := sm _ (ex_smooth 0)
    have gs : ContDiff ℝ ∞ g := s0.add sg
    have dsum : ∀ s : Finset ℕ, dop τ (∑ l ∈ s, c l • pe τ (l + 1)) = ∑ l ∈ s, c l • pe τ l := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [dop_zero]
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha, dop_add τ (sm _ (pe_smooth τ _)) (ss s), ih, dop_smul τ _ (pe_smooth τ _), dop_pe]
    have dg : dop τ g = dop τ h := by
      rw [hg, dop_add τ s0 sg, dsum, dop_smul τ _ (ex_smooth 0), dop_ex]
      ext x; rw [hc x]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ex]
      simp; field_simp
    have z : dop τ (h + (-1 : ℝ) • g) = 0 := by
      rw [dop_add τ hh.1 (sm _ gs), dop_smul τ _ gs, dg]; ext x; simp
    have e := dop_eq_zero (hh.1.add (sm _ gs)) z
    refine ⟨c₀ / τ, fun l => if l = 0 then (h + (-1 : ℝ) • g) 0 else c (l - 1), fun x => ?_⟩
    have ex' := congrFun e x
    rw [sum_range_succ']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg, Finset.sum_apply] at ex' ⊢
    simp only [pe_zero, Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    have e0 : ex 0 x = 1 := by simp [ex]
    rw [e0, mul_one] at ex'
    linarith

theorem conf_mem (τ : ℝ) (j : ℕ) (c₀ : ℝ) (c : ℕ → ℝ) :
    (fun x => c₀ + ∑ l ∈ range j, c l * pe τ l x) ∈ V (List.replicate j τ ++ [0]) := by
  have e : (fun x => c₀ + ∑ l ∈ range j, c l * pe τ l x) = c₀ • ex 0 + ∑ l ∈ range j, c l • pe τ l := by
    ext x; simp [ex, Finset.sum_apply]
  rw [e]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (ex_mem (by simp))) (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_)
  have p : (List.replicate j τ ++ [0]).Perm (0 :: List.replicate j τ) := List.perm_append_comm
  rw [V_perm p]
  exact V_cons_le _ _ (pe_mem τ (mem_range.mp hl))

end RheoOED
