import RheoOED.Improve
import RheoOED.Universality

/-!
# Relaxation tests satisfy the hypotheses of the universal law

The reading at time `τ - w` of a material with rate `x` is `e^{-(τ-w)x}`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory
open scoped ContDiff
namespace RheoOED

/-- `l`-th derivative in `w` of `e^{-(τ-w)x}`. -/
noncomputable def kr (X : Set ℝ) (τ : ℝ) : Unit → X → ℕ → ℝ → ℝ := fun _ x l w => (x : ℝ) ^ l * Real.exp (-((τ - w) * x))

theorem kr_zero (X : Set ℝ) (τ : ℝ) (u : Unit) (x : X) (w : ℝ) : kr X τ u x 0 w = ex (τ - w) x := by simp [kr, ex]

theorem kr_pe (X : Set ℝ) (τ : ℝ) (u : Unit) (x : X) (l : ℕ) : kr X τ u x l 0 = l.factorial * pe τ l x := by
  unfold kr pe; rw [sub_zero]; field_simp

/-- Exponents of the confluent space: `τ` with multiplicity `m+1`, and `0`. -/
def conf (τ : ℝ) (m : ℕ) : List ℝ := τ :: (List.replicate m τ ++ [0])

theorem conf_length (τ : ℝ) (m : ℕ) : (conf τ m).length = m + 2 := by simp [conf]

theorem conf_le {τ : ℝ} (hτ : 0 < τ) (m : ℕ) : ∀ μ ∈ conf τ m, μ ≤ τ := by
  intro μ hμ
  simp only [conf, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_nil_iff, or_false] at hμ
  rcases hμ with h | h | h
  · exact h.le
  · exact h.2.le
  · rw [h]; exact hτ.le

/-- What we need from a target `f` on a set `X` of rates. -/
structure Target (X : Set ℝ) (f : ℝ → ℝ) (τ : ℝ) : Prop where
  compact : IsCompact X
  nonempty : X.Nonempty
  cont : Continuous fun x : X => f x
  nonmem : ∀ L : List ℝ, (∀ μ ∈ L, μ ≤ τ) → ∀ p ∈ V L, ∃ x ∈ X, f x ≠ p x
  imp : Improves X f τ
  sign : ∀ m p E r σ, Cert X f (conf τ m) p E r σ → 0 < σ 0 ∧
    ∀ κ : ℝ, Op (List.replicate m τ ++ [0]) p = (-(κ * τ)) • ex τ → 0 < (-1) ^ m * κ
  ext : ∀ m p E r σ, Cert X f (conf τ m) p E r σ → ∀ x ∈ X, |f x - p x| = E → ∃ i, r i = x

/-- `f` is approximated on `X` by `V L` with error `e`. -/
def Good (X : Set ℝ) (f : ℝ → ℝ) (L : List ℝ) (e : ℝ) : Prop := ∃ p ∈ V L, ∀ x ∈ X, |f x - p x| ≤ e

theorem Good.perm {X : Set ℝ} {f : ℝ → ℝ} {L L' : List ℝ} {e : ℝ} (h : Good X f L e) (p : L.Perm L') : Good X f L' e := by
  unfold Good; rw [← V_perm p]; exact h

variable {X : Set ℝ} {f : ℝ → ℝ} {τ : ℝ}

theorem Target.cert (T : Target X f τ) {L : List ℝ} (hL : ∀ μ ∈ L, μ ≤ τ) : ∃ p E r σ, Cert X f L p E r σ := by
  haveI := isCompact_iff_compactSpace.mp T.compact
  haveI := T.nonempty.to_subtype
  exact exists_cert T.cont (T.nonmem L hL)

/-- Raising one exponent does not increase the error. -/
theorem Target.step (T : Target X f τ) {L : List ℝ} (hL : ∀ μ ∈ L, μ ≤ τ) {lam lam' e : ℝ} (h1 : lam ≤ lam') (h2 : lam' ≤ τ)
    (h : Good X f (lam :: L) e) : Good X f (lam' :: L) e := by
  rcases h1.eq_or_lt with e1 | lt
  · rw [← e1]; exact h
  · obtain ⟨p, E, r, σ, C⟩ := T.cert (L := lam :: L) fun μ hμ => (List.mem_cons.mp hμ).elim (fun e => e ▸ (lt.le.trans h2)) (hL μ)
    obtain ⟨p', hp', b⟩ := h
    have := C.best p' hp' e b
    obtain ⟨q, qV, E', hE', hq⟩ := T.imp L lam lam' hL lt h2 p E r σ C
    exact ⟨q, qV, fun x hx => (hq x hx).trans (hE'.le.trans this)⟩

theorem Target.chain (T : Target X f τ) {e : ℝ} : ∀ (A P : List ℝ), (∀ μ ∈ A, μ ≤ τ) → (∀ μ ∈ P, μ ≤ τ) →
    Good X f (A ++ P) e → Good X f (List.replicate A.length τ ++ P) e
  | [], _, _, _, h => h
  | μ :: A, P, hA, hP, h => by
    have hA' : ∀ ν ∈ A, ν ≤ τ := fun ν hν => hA ν (List.mem_cons_of_mem _ hν)
    have s := T.step (L := A ++ P) (fun ν hν => (List.mem_append.mp hν).elim (hA' ν) (hP ν)) (hA μ List.mem_cons_self) le_rfl h
    have s' : Good X f (A ++ (τ :: P)) e := s.perm List.perm_middle.symm
    have := T.chain A (τ :: P) hA' (fun ν hν => (List.mem_cons.mp hν).elim (fun e => e.le) (hP ν)) s'
    exact this.perm List.perm_middle

/-- Part (M) of the hypotheses of the universal law. -/
theorem Target.concentrates (T : Target X f τ) (hτ : 0 < τ) {η : ℝ} (hη : η ≤ τ) {m : ℕ} {p : ℝ → ℝ} {E : ℝ}
    {r σ : Fin ((conf τ m).length + 1) → ℝ} (C : Cert X f (conf τ m) p E r σ) :
    Concentrates η E (fun x : X => f x) (kr X τ) m := by
  classical
  haveI := isCompact_iff_compactSpace.mp T.compact
  haveI := T.nonempty.to_subtype
  intro ρ hρ
  have hS : ∀ μ ∈ List.replicate m τ ++ [0], μ ≤ τ := fun μ hμ => conf_le hτ m μ (List.mem_cons_of_mem _ hμ)
  obtain ⟨p₁, E₁, r₁, σ₁, C₁⟩ := T.cert (L := (τ - ρ) :: (List.replicate m τ ++ [0]))
    fun μ hμ => (List.mem_cons.mp hμ).elim (fun e => by rw [e]; linarith) (hS μ)
  obtain ⟨q, qV, E', hE', hq⟩ := T.imp _ (τ - ρ) τ hS (by linarith) le_rfl p₁ E₁ r₁ σ₁ C₁
  have lt : E < E₁ := (C.best q qV E' hq).trans_lt hE'
  refine ⟨2 * (E₁ - E), by linarith, fun W hW ⟨i₀, hi₀⟩ => ?_⟩
  -- rules that use the readings at `W`
  let Lw : List ℝ := List.ofFn (fun i => τ - W i) ++ [0]
  let res : V Lw →ₗ[ℝ] (X → ℝ) := { toFun := fun h x => h.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let G : Set (X → ℝ) := insert (fun _ => 1) (Set.range fun (j : Fin (m + 1)) (x : X) => ex (τ - W j) x)
  haveI fin : FiniteDimensional ℝ (Submodule.span ℝ G) := FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
  have le : Submodule.span ℝ G ≤ LinearMap.range res := by
    refine Submodule.span_le.mpr fun g hg => ?_
    rcases hg with hg | ⟨j, hg⟩
    · exact ⟨⟨ex 0, ex_mem (by simp [Lw])⟩, by rw [hg]; ext x; simp [res, ex]⟩
    · exact ⟨⟨ex (τ - W j), ex_mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩, by rw [← hg]; rfl⟩
  have Lle : ∀ μ ∈ Lw, μ ≤ τ := by
    intro μ hμ
    rcases List.mem_append.mp hμ with h | h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h; linarith [(hW j).1]
    · rw [List.mem_singleton.mp h]; exact hτ.le
  obtain ⟨pw, hpw, Ew, -, b1, -, R, wt, -, -, at', tv, ann⟩ := exists_certificate (Z := X) T.cont
    (S := Submodule.span ℝ G) (fun g hg => by
      obtain ⟨h, rfl⟩ := le hg; exact (h.2.1.continuous).comp continuous_subtype_val)
    (fun hf => by
      obtain ⟨h, e⟩ := le hf
      obtain ⟨x, hx, ne⟩ := T.nonmem Lw Lle h.1 h.2
      exact ne (congrFun e ⟨x, hx⟩).symm)
  have nz : ∀ z ∈ R, wt z * (wt z / |wt z|) = |wt z| := fun z _ => by
    by_cases h : wt z = 0
    · rw [h]; simp
    · rw [← mul_div_assoc, ← abs_mul_abs_self, mul_div_assoc, div_self (abs_ne_zero.mpr h), mul_one]
  have val : ∑ z ∈ R, wt z * f z = 2 * Ew := by
    have e : ∀ z ∈ R, wt z * f z = |wt z| * Ew + wt z * pw z := fun z hz => by
      have := at' z hz
      calc _ = wt z * (f z - pw z) + wt z * pw z := by ring
        _ = (wt z * (wt z / |wt z|)) * Ew + wt z * pw z := by rw [this]; ring
        _ = _ := by rw [nz z hz]
    rw [sum_congr rfl e, sum_add_distrib, ann pw hpw, ← sum_mul, tv, add_zero]
  have amb := le_ambiguity (f := fun x : X => f x) T.cont (k := fun u x => kr X τ u x 0) (W := W) (ε := 0)
    (fun u j => by simp only [kr_zero]; exact (ex_smooth _).continuous.comp continuous_subtype_val)
    (P := R) (fun z => z.1) (fun z => wt z.1)
    (by rw [sum_coe_sort R wt]; simpa using ann _ (Submodule.subset_span (Set.mem_insert _ _)))
    (by rw [sum_coe_sort R fun z => |wt z|]; exact tv)
    (fun u j => by
      simp only [kr_zero]
      rw [sum_coe_sort R fun z => wt z * ex (τ - W j) z, ann _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))]; simp)
  rw [sum_coe_sort R fun z => wt z * f z, val] at amb
  -- compare with the design that keeps one early time and merges the rest
  have good : Good X f Lw Ew := by
    obtain ⟨h, e⟩ := le hpw
    exact ⟨h.1, h.2, fun x hx => by have := b1 ⟨x, hx⟩; rwa [← e] at this⟩
  set l := List.ofFn fun i => τ - W i with hl
  have mem₀ : τ - W i₀ ∈ l := List.mem_ofFn.mpr ⟨i₀, rfl⟩
  have pm : (l ++ [0]).Perm (l.erase (τ - W i₀) ++ ((τ - W i₀) :: [0])) :=
    ((List.perm_cons_erase mem₀).append_right [0]).trans List.perm_middle.symm
  have len : (l.erase (τ - W i₀)).length = m := by rw [List.length_erase_of_mem mem₀, hl, List.length_ofFn]; rfl
  have ch := T.chain _ _ (fun μ hμ => Lle μ (List.mem_append_left _ (List.mem_of_mem_erase hμ)))
    (fun μ hμ => (List.mem_cons.mp hμ).elim (fun e => by rw [e]; linarith [(hW i₀).1]) fun h => by
      rw [List.mem_singleton.mp h]; exact hτ.le) (good.perm pm)
  rw [len] at ch
  have fin' := T.step hS (show τ - W i₀ ≤ τ - ρ by linarith) (by linarith) (ch.perm List.perm_middle)
  obtain ⟨p', hp', b⟩ := fin'
  have := C₁.best p' hp' Ew b
  linarith

/-- Elements of the confluent space are the limit rules. -/
theorem conf_rule (hτ : 0 < τ) {m : ℕ} {p : ℝ → ℝ} (hp : p ∈ V (conf τ m)) : ∃ (c₀ : ℝ) (c : ℕ → ℝ),
    (∀ x : X, limitRule c₀ (fun (_ : Unit) (l : Fin (m + 1)) => c l) (kr X τ) x = p x) ∧
    Op (List.replicate m τ ++ [0]) p = (-(c m * τ)) • ex τ := by
  obtain ⟨c₀, c, h⟩ := V_conf hτ.ne' (m + 1) hp
  refine ⟨c₀, c, fun x => ?_, ?_⟩
  · rw [h, Finset.sum_range]; unfold limitRule
    simp only [univ_unique, sum_singleton, kr_pe]
    congr 1; refine sum_congr rfl fun l _ => ?_
    field_simp
  · set u : ℝ → ℝ := fun x => c₀ + ∑ l ∈ range m, c l * pe τ l x with hu
    have uV : u ∈ V (List.replicate m τ ++ [0]) := conf_mem τ m c₀ c
    have e : p = u + c m • pe τ m := by
      ext x; rw [h, sum_range_succ]; simp only [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have o : Op (List.replicate m τ) (pe τ m) = pe τ 0 := Op_pe τ m 0
    rw [e, Op_add _ uV.1 (smul_smooth _ (pe_smooth _ _)), uV.2, zero_add, Op_smul _ _ (pe_smooth _ _), Op_append, o, pe_zero]
    show c m • dop 0 (ex τ) = _
    rw [dop_ex, smul_smul]; congr 1; ring

theorem pe_mem_conf {m l : ℕ} (h : l ≤ m) : pe τ l ∈ V (conf τ m) := by
  have p : (conf τ m).Perm (0 :: List.replicate (m + 1) τ) := List.perm_append_comm (l₁ := List.replicate (m + 1) τ) (l₂ := [0])
  rw [V_perm p]; exact V_cons_le _ _ (pe_mem τ (by omega))

/-- Part (N) of the hypotheses of the universal law. -/
theorem Target.nondegenerate (T : Target X f τ) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) {m : ℕ} {p : ℝ → ℝ} {E : ℝ}
    {r σ : Fin ((conf τ m).length + 1) → ℝ} (C : Cert X f (conf τ m) p E r σ) {c₀ : ℝ} {c : ℕ → ℝ}
    (hc : ∀ x : X, limitRule c₀ (fun (_ : Unit) (l : Fin (m + 1)) => c l) (kr X τ) x = p x) :
    Nondegenerate (m := m) η E (fun x : X => f x) (kr X τ) c₀ (fun _ l => c l) (fun i => ⟨r i, C.inX i⟩) σ where
  η0 := hη
  hf := T.cont
  hk := fun a l _ => by
    have : Continuous fun p : X × ℝ => (p.1 : ℝ) ^ l * Real.exp (-((τ - p.2) * (p.1 : ℝ))) := by fun_prop
    exact this.continuousOn
  hd := fun a x l _ w _ => by
    have h : HasDerivAt (fun w : ℝ => -((τ - w) * (x : ℝ))) (x : ℝ) w := by
      have := (((hasDerivAt_id w).const_sub τ).mul_const (x : ℝ)).neg
      simpa using this
    have := h.exp.const_mul ((x : ℝ) ^ l)
    show HasDerivAt (fun w => (x : ℝ) ^ l * Real.exp (-((τ - w) * x))) ((x : ℝ) ^ (l + 1) * Real.exp (-((τ - w) * x))) w
    convert this using 1; ring
  E0 := C.pos
  err := fun x => by rw [hc]; exact C.err x x.2
  ext := fun x hx => by
    rw [hc] at hx
    obtain ⟨i, hi⟩ := T.ext m p E r σ C x x.2 hx
    exact ⟨i, Subtype.ext hi⟩
  card := by simp [conf_length]
  nz := C.nz
  tv := C.tv
  mass := by
    have := C.ann _ (ex_mem (L := conf τ m) (ν := 0) (by simp [conf]))
    simpa [ex] using this
  ann := fun a l hl => by
    have := C.ann _ (pe_mem_conf hl)
    simp only [kr_pe]
    rw [← mul_zero (l.factorial : ℝ), ← this, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  val := C.val
  uniq := fun wt h0 h1 => by
    classical
    refine ⟨wt 0 / σ 0, fun i => ?_⟩
    set d : Fin ((conf τ m).length + 1) → ℝ := fun i => wt i - wt 0 / σ 0 * σ i with hd
    have d0 : d 0 = 0 := by simp only [hd]; rw [div_mul_cancel₀ _ (C.nz 0), sub_self]
    have an : ∀ g ∈ V (conf τ m), ∑ i, wt i * g (r i) = 0 := by
      intro g hg
      obtain ⟨g₀, gc, e⟩ := V_conf hτ.ne' (m + 1) hg
      simp only [e, mul_add, sum_add_distrib, mul_sum]
      rw [← sum_mul, h0, zero_mul, zero_add, sum_comm]
      refine sum_eq_zero fun l hl => ?_
      have := h1 () l (by have := mem_range.mp hl; omega)
      simp only [kr_pe] at this
      have k : ∑ i, wt i * pe τ l (r i) = 0 := by
        have f0 : (l.factorial : ℝ) ≠ 0 := by positivity
        refine mul_left_cancel₀ f0 ?_
        rw [mul_zero, ← this, mul_sum]; exact sum_congr rfl fun i _ => by ring
      calc _ = gc l * ∑ i, wt i * pe τ l (r i) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [k, mul_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [div_mul_cancel₀ _ (C.nz 0)]
    · have mz : StrictMono fun i : Fin (conf τ m).length => r i.succ := C.mono.comp (Fin.strictMono_succ)
      obtain ⟨g, gV, hg⟩ := interp_fin (conf τ m) mz (fun y => if y = r j.succ then 1 else 0)
      have s1 := an g gV
      have s2 := C.ann g gV
      have s3 : ∑ i, d i * g (r i) = 0 := by
        have : ∀ i, d i * g (r i) = wt i * g (r i) - wt 0 / σ 0 * (σ i * g (r i)) := fun i => by simp only [hd]; ring
        simp only [this, sum_sub_distrib]; rw [s1, ← mul_sum, s2, mul_zero, sub_zero]
      rw [Fin.sum_univ_succ, d0, zero_mul, zero_add, sum_eq_single j] at s3
      · rw [hg, if_pos rfl, mul_one] at s3
        simp only [hd] at s3; linarith
      · intro i _ hij
        rw [hg, if_neg fun e => hij (Fin.succ_injective _ (C.mono.injective e)), mul_zero]
      · simp

/-- The moment `Σ σ_i r_i^{m+1} e^{-r_i τ}/(m+1)!`. -/
noncomputable def mom (τ : ℝ) (m : ℕ) {k : ℕ} (r σ : Fin k → ℝ) : ℝ := ∑ i, σ i * pe τ (m + 1) (r i)

/-- Sign of the moment. -/
theorem Target.mom_sign (T : Target X f τ) (hτ : 0 < τ) {m : ℕ} {p : ℝ → ℝ} {E : ℝ}
    {r σ : Fin ((conf τ m).length + 1) → ℝ} (C : Cert X f (conf τ m) p E r σ) : (-1) ^ m * mom τ m r σ < 0 := by
  have s0 := (T.sign m p E r σ C).1
  have mz : StrictMono fun i : Fin (conf τ m).length => r i.succ := C.mono.comp (Fin.strictMono_succ)
  obtain ⟨q, qV, hq⟩ := interp_fin (conf τ m) mz (pe τ (m + 1))
  set u : ℝ → ℝ := pe τ (m + 1) + (-1 : ℝ) • q with hu
  have us : ContDiff ℝ ∞ u := sub_smul_smooth _ (pe_smooth _ _) qV.1
  have uz : ∀ i : Fin (conf τ m).length, u (r i.succ) = 0 := fun i => by
    rw [hu, Pi.add_apply, Pi.smul_apply, hq]; simp
  have M : mom τ m r σ = σ 0 * u (r 0) := by
    have a := C.ann q qV
    have : ∑ i, σ i * u (r i) = mom τ m r σ := by
      unfold mom
      have e : ∀ i, σ i * u (r i) = σ i * pe τ (m + 1) (r i) - σ i * q (r i) := fun i => by
        rw [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [e, sum_sub_distrib]; rw [a, sub_zero]
    rw [← this, Fin.sum_univ_succ, sum_eq_zero fun i _ => by rw [uz, mul_zero], add_zero]
  have Ou : Op (conf τ m) u = (-τ) • ex τ := by
    have o : Op (List.replicate (m + 1) τ) (pe τ (m + 1)) = pe τ 0 := Op_pe τ (m + 1) 0
    have e : conf τ m = List.replicate (m + 1) τ ++ [0] := rfl
    rw [hu, Op_add _ (pe_smooth _ _) (smul_smooth _ qV.1), Op_smul _ _ qV.1, qV.2, smul_zero, add_zero, e, Op_append, o, pe_zero]
    show dop 0 (ex τ) = _
    rw [dop_ex, zero_sub]
  have ne : u (r 0) ≠ 0 := by
    intro e
    have Z : Zer (1 + (conf τ m).length) u := by
      rw [add_comm]
      exact Zer_insert mz uz e fun i h => (C.mono (Fin.succ_pos i)).ne' h
    obtain ⟨x, hx⟩ := (Zer.Op _ us Z).one
    rw [Ou, Pi.smul_apply, smul_eq_mul] at hx
    exact mul_ne_zero (neg_ne_zero.mpr hτ.ne') (ex_pos _ _).ne' hx
  have Z : Zig (0 + (conf τ m).length) (u (r 0)) u := by
    rw [zero_add]; exact ⟨r 0, _, mz, fun i => C.mono (Fin.succ_pos i), uz, mul_self_pos.mpr ne⟩
  obtain ⟨x, hx⟩ := (Zig.Op _ us Z).zero
  have pw : ((-1 : ℝ)) ^ (conf τ m).length = (-1) ^ m := by rw [conf_length, pow_add]; norm_num
  rw [Ou, Pi.smul_apply, smul_eq_mul, pw] at hx
  have e := ex_pos τ x
  rw [M]
  have : (-1) ^ m * u (r 0) < 0 := by
    by_contra h
    have h' := mul_nonneg (mul_nonneg (not_lt.mp h) hτ.le) e.le
    nlinarith
  nlinarith

end RheoOED
