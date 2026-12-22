import RheoOED.Target

/-!
# Optimal times of a relaxation test (Theorem 13)

A relaxation test reads `G(t) = ∫ e^{-xt} dμ(x)` at `n` times not later than `τ`. Two targets:
* `prediction`: the value `G(T)` at a later time `T > τ`, for rates in `[a,b]`;
* `permanent_part`: the permanent part `μ({0})`, for rates `0` or in `[a,b]`, `a > 0`.

In both cases the best times accumulate at the latest one as `τ - t_j ≈ 4 (ε/M)^{1/n} sin²(jπ/2n)`.
-/

set_option linter.unusedSectionVars false
open Finset MeasureTheory
open scoped ContDiff
namespace RheoOED

theorem deriv_zero_of_extremal {g : ℝ → ℝ} {a b E x : ℝ} (hg : ∀ y ∈ Set.Icc a b, |g y| ≤ E) (hx : x ∈ Set.Ioo a b)
    (e : |g x| = E) : deriv g x = 0 := by
  have nb : Set.Icc a b ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  rcases abs_choice (g x) with h | h
  · refine IsLocalMax.deriv_eq_zero (Filter.mem_of_superset nb fun y hy => ?_)
    have := (le_abs_self _).trans (hg y hy); show g y ≤ g x; linarith
  · refine IsLocalMin.deriv_eq_zero (Filter.mem_of_superset nb fun y hy => ?_)
    have := (neg_abs_le (g y)); have := hg y hy; show g x ≤ g y; linarith

/-- Too many extremal points force the function to be constant. -/
theorem const_of_extremal {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) {a b E : ℝ} (hg : ∀ y ∈ Set.Icc a b, |g y| ≤ E) {s : Finset ℝ}
    (h1 : ∀ x ∈ s, x ∈ Set.Icc a b ∧ |g x| = E) {L : List ℝ} (hL : dop 0 g ∈ V L) (c : L.length + 2 ≤ s.card) :
    ∀ x y, g x = g y := by
  classical
  have z : dop 0 g = 0 := by
    refine eq_zero_of_Zer L hL (Zer_of_finset (s := (s.erase a).erase b) ?_ fun x hx => ?_)
    · have c1 := pred_card_le_card_erase (s := s) (a := a)
      have c2 := pred_card_le_card_erase (s := s.erase a) (a := b)
      omega
    · have h2 := mem_erase.mp hx
      have h3 := mem_erase.mp h2.2
      have h4 := h1 x h3.2
      have := deriv_zero_of_extremal hg ⟨lt_of_le_of_ne h4.1.1 h3.1.symm, lt_of_le_of_ne h4.1.2 h2.1⟩ h4.2
      simp [dop, this]
  have e := dop_eq_zero hs z
  intro x y; rw [e]; simp [ex]

theorem conf_replicate (τ : ℝ) (m : ℕ) : conf τ m = List.replicate (m + 1) τ ++ [0] := rfl

/-- Prediction at a later time. -/
theorem target_exp {a b T τ : ℝ} (hab : a < b) (hτ : 0 < τ) (hT : τ < T) : Target (Set.Icc a b) (ex T) τ where
  compact := isCompact_Icc
  nonempty := ⟨a, le_rfl, hab.le⟩
  cont := (ex_smooth T).continuous.comp continuous_subtype_val
  nonmem := by
    intro L hL p hp
    by_contra h
    push_neg at h
    obtain ⟨s, hs, sc⟩ := (Set.Icc_infinite hab).exists_subset_card_eq (T :: L).length
    have m : (ex T + (-1 : ℝ) • p) ∈ V (T :: L) :=
      Submodule.add_mem _ (ex_mem List.mem_cons_self) (Submodule.smul_mem _ _ (V_cons_le _ _ hp))
    have z := eq_zero_of_Zer _ m (Zer_of_finset sc.ge fun x hx => by
      rw [Pi.add_apply, Pi.smul_apply, h x (hs hx)]; simp)
    have e : ex T = p := by
      ext x; have := congrFun z x; simp at this; linarith
    have o := hp.2
    rw [← e, Op_ex] at o
    have := congrFun o 0
    rw [Pi.smul_apply, smul_eq_mul] at this
    have P := prod_sign T L fun μ hμ => (hL μ hμ).trans_lt hT
    rw [(mul_eq_zero.mp this).resolve_right (ex_pos _ _).ne', mul_zero] at P
    exact lt_irrefl _ P
  imp := improves_exp isCompact_Icc hT
  sign := by
    intro m p E r σ C
    have le := conf_le hτ m
    constructor
    · -- sign of the first weight
      have mz : StrictMono fun i : Fin (conf τ m).length => r i.succ := C.mono.comp (Fin.strictMono_succ)
      obtain ⟨q, qV, hq⟩ := interp_fin (conf τ m) mz (ex T)
      set u : ℝ → ℝ := ex T + (-1 : ℝ) • q with hu
      have us : ContDiff ℝ ∞ u := sub_smul_smooth _ (ex_smooth _) qV.1
      have uz : ∀ i : Fin (conf τ m).length, u (r i.succ) = 0 := fun i => by
        rw [hu, Pi.add_apply, Pi.smul_apply, hq]; simp
      have M : 2 * E = σ 0 * u (r 0) := by
        have a := C.ann q qV
        have e : ∀ i, σ i * u (r i) = σ i * ex T (r i) - σ i * q (r i) := fun i => by
          rw [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have : ∑ i, σ i * u (r i) = 2 * E := by
          simp only [e, sum_sub_distrib]; rw [a, sub_zero, C.val]
        rw [← this, Fin.sum_univ_succ, sum_eq_zero fun i _ => by rw [uz, mul_zero], add_zero]
      have E0 := C.pos
      have ne : u (r 0) ≠ 0 := fun e => by rw [e, mul_zero] at M; linarith
      have Z : Zig (0 + (conf τ m).length) (u (r 0)) u := by
        rw [zero_add]; exact ⟨r 0, _, mz, fun i => C.mono (Fin.succ_pos i), uz, mul_self_pos.mpr ne⟩
      obtain ⟨x, hx⟩ := (Zig.Op _ us Z).zero
      rw [hu, Op_add _ (ex_smooth _) (smul_smooth _ qV.1), Op_smul _ _ qV.1, qV.2, smul_zero, add_zero, Op_ex, ← hu,
        Pi.smul_apply, smul_eq_mul] at hx
      have P := prod_sign T _ fun μ hμ => (le μ hμ).trans_lt hT
      have e := ex_pos T x
      have up : 0 < u (r 0) := by
        have : (-1) ^ (conf τ m).length * u (r 0) * (((conf τ m).map fun μ => μ - T).prod * ex T x) =
            u (r 0) * (((-1) ^ (conf τ m).length * ((conf τ m).map fun μ => μ - T).prod) * ex T x) := by ring
        rw [this] at hx
        exact (pos_iff_pos_of_mul_pos hx).mpr (mul_pos P e)
      have : 0 < σ 0 * u (r 0) := by rw [← M]; linarith
      exact (pos_iff_pos_of_mul_pos this).mpr up
    · -- sign of the last coefficient
      intro κ hκ
      set S := List.replicate m τ ++ [0] with hS
      have es : ContDiff ℝ ∞ (ex T + (-1 : ℝ) • p) := sub_smul_smooth _ (ex_smooth T) C.mem.1
      have ev : ∀ x, (ex T + (-1 : ℝ) • p) x = ex T x - p x := fun x => by simp; ring
      choose z hz hz0 using fun i => zero_between (C.mono (Fin.castSucc_lt_succ i)) es.continuous.continuousOn
        (by rw [ev, ev]; exact C.err_alt i)
      have zm : StrictMono z := fun i j hij =>
        (hz i).2.trans_le ((C.mono.monotone (by rw [Fin.le_def]; simp; exact hij)).trans (hz j).1.le)
      have Z : Zer (1 + S.length) (ex T + (-1 : ℝ) • p) := by rw [add_comm]; exact ⟨z, zm, hz0⟩
      obtain ⟨x, hx⟩ := (Zer.Op S es Z).one
      rw [Op_add _ (ex_smooth _) (smul_smooth _ C.mem.1), Op_smul _ _ C.mem.1, hκ, Op_ex] at hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
      have P := prod_sign T S fun μ hμ => (le μ (List.mem_cons_of_mem _ hμ)).trans_lt hT
      have sl : S.length = m + 1 := by simp [hS]
      rw [sl, pow_succ] at P
      have e1 := ex_pos T x
      have e2 := ex_pos τ x
      set Q := (S.map fun μ => μ - T).prod
      have e : ((-1) ^ m * κ) * (τ * ex τ x) = ((-1) ^ m * -1 * Q) * ex T x := by linear_combination (-1) ^ m * hx
      have : 0 < ((-1) ^ m * κ) * (τ * ex τ x) := by rw [e]; exact mul_pos P e1
      exact (pos_iff_pos_of_mul_pos this).mpr (mul_pos hτ e2)
  ext := by
    classical
    intro m p E r σ C x hx he
    by_contra hn
    push_neg at hn
    set g : ℝ → ℝ := ex T + (-1 : ℝ) • p with hg
    have ev : ∀ x, g x = ex T x - p x := fun x => by simp [hg]; ring
    have gs : ContDiff ℝ ∞ g := sub_smul_smooth _ (ex_smooth T) C.mem.1
    have gV : g ∈ V (0 :: T :: List.replicate (m + 1) τ) := by
      have p1 : (T :: conf τ m).Perm (0 :: T :: List.replicate (m + 1) τ) :=
        List.perm_append_comm (l₁ := T :: List.replicate (m + 1) τ) (l₂ := [0])
      rw [← V_perm p1]
      exact Submodule.add_mem _ (ex_mem List.mem_cons_self) (Submodule.smul_mem _ _ (V_cons_le _ _ C.mem))
    have nx : x ∉ univ.image r := fun h => by obtain ⟨i, -, e⟩ := mem_image.mp h; exact hn i e
    have k := const_of_extremal gs (a := a) (b := b) (E := E) (fun y hy => by rw [ev]; exact C.err y hy)
      (s := insert x (univ.image r)) (fun y hy => by
        rcases mem_insert.mp hy with e | hy
        · rw [e, ev]; exact ⟨hx, he⟩
        · obtain ⟨i, -, e⟩ := mem_image.mp hy
          rw [← e, ev, C.at', abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr (C.nz i)), one_mul, abs_of_pos C.pos]
          exact ⟨C.inX i, rfl⟩) (mem_cons gV) (by
        rw [card_insert_of_notMem nx, card_image_of_injective _ C.mono.injective]; simp [conf_length])
    have al := C.err_alt ⟨0, by rw [conf_length]; omega⟩
    rw [← ev, ← ev, k _ (r 0), k (r (Fin.succ _)) (r 0)] at al
    linarith [mul_self_nonneg (g (r 0))]

/-- The permanent part. -/
theorem target_ind {a b τ : ℝ} (ha : 0 < a) (hab : a < b) (hτ : 0 < τ) : Target (rates a b) ind τ where
  compact := isCompact_singleton.union isCompact_Icc
  nonempty := ⟨0, Or.inl rfl⟩
  cont := by
    have : (fun x : rates a b => ind x) = fun x : rates a b => max 0 (1 - (x : ℝ) / a) := by
      ext ⟨x, hx⟩
      rcases hx with h | h
      · have : x = 0 := h
        simp [this, ind_zero]
      · have x0 := ha.trans_le h.1
        show ind x = max 0 (1 - x / a)
        rw [ind_ne x0.ne', max_eq_left]
        have : 1 ≤ x / a := by rw [le_div_iff₀ ha]; linarith [h.1]
        linarith
    rw [this]; fun_prop
  nonmem := by
    intro L hL p hp
    by_contra h
    push_neg at h
    obtain ⟨s, hs, sc⟩ := (Set.Icc_infinite hab).exists_subset_card_eq L.length
    have z := eq_zero_of_Zer _ hp (Zer_of_finset sc.ge fun x hx => by
      rw [← h x (Or.inr (hs hx)), ind_ne (ha.trans_le (hs hx).1).ne'])
    have := h 0 (Or.inl rfl)
    rw [z, ind_zero] at this; simp at this
  imp := improves_ind ha
  sign := by
    intro m p E r σ C
    refine ⟨(cert_ind ha C).2.1, fun κ hκ => ?_⟩
    obtain ⟨p0, z, zm, zp, z0⟩ := cert_ind_zeros (lam := τ) (L := List.replicate m τ ++ [0]) ha C
    have Z : Zig (0 + (List.replicate m τ ++ [0]).length) 1 p := by rw [zero_add]; exact ⟨0, z, zm, zp, z0, by simpa using p0⟩
    obtain ⟨x, hx⟩ := (Zig.Op _ C.mem.1 Z).zero
    have sl : (List.replicate m τ ++ [0]).length = m + 1 := by simp
    rw [hκ, sl, Pi.smul_apply, smul_eq_mul, mul_one, pow_succ] at hx
    have e : (-1) ^ m * -1 * (-(κ * τ) * ex τ x) = ((-1) ^ m * κ) * (τ * ex τ x) := by ring
    rw [e] at hx
    exact (pos_iff_pos_of_mul_pos hx).mpr (mul_pos hτ (ex_pos _ _))
  ext := by
    classical
    intro m p E r σ C x hx he
    obtain ⟨r0, s0, pE, rI⟩ := cert_ind ha C
    rcases hx with hx | hx
    · exact ⟨0, r0.trans (Set.mem_singleton_iff.mp hx).symm⟩
    by_contra hn
    push_neg at hn
    have pI : ∀ y ∈ Set.Icc a b, |ind y - p y| = |p y| := fun y hy => by
      rw [ind_ne (ha.trans_le hy.1).ne', zero_sub, abs_neg]
    have pV : p ∈ V (0 :: List.replicate (m + 1) τ) := by
      have p1 : (conf τ m).Perm (0 :: List.replicate (m + 1) τ) :=
        List.perm_append_comm (l₁ := List.replicate (m + 1) τ) (l₂ := [0])
      rw [← V_perm p1]; exact C.mem
    have inj : Function.Injective fun i : Fin (conf τ m).length => r i.succ :=
      fun i j h => Fin.succ_injective _ (C.mono.injective h)
    have nx : x ∉ univ.image fun i : Fin (conf τ m).length => r i.succ := fun h => by
      obtain ⟨i, -, e⟩ := mem_image.mp h; exact hn _ e
    have k := const_of_extremal C.mem.1 (a := a) (b := b) (E := E) (fun y hy => by rw [← pI y hy]; exact C.err y (Or.inr hy))
      (s := insert x (univ.image fun i : Fin (conf τ m).length => r i.succ)) (fun y hy => by
        rcases mem_insert.mp hy with e | hy
        · rw [e, ← pI x hx]; exact ⟨hx, he⟩
        · obtain ⟨i, -, e⟩ := mem_image.mp hy
          rw [← e, ← pI _ (rI i), C.at', abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr (C.nz _)), one_mul, abs_of_pos C.pos]
          exact ⟨rI i, rfl⟩) (mem_cons pV) (by
        rw [card_insert_of_notMem nx, card_image_of_injective _ inj]; simp [conf_length])
    have al := C.err_alt ⟨1, by rw [conf_length]; omega⟩
    have i1 : (⟨1, by rw [conf_length]; omega⟩ : Fin (conf τ m).length).castSucc =
        Fin.succ (⟨0, by rw [conf_length]; omega⟩ : Fin (conf τ m).length) := by ext; simp
    rw [i1, ind_ne (ha.trans_le (rI _).1).ne', ind_ne (ha.trans_le (rI _).1).ne', k _ (r 0), k (r (Fin.succ ⟨1, _⟩)) (r 0)] at al
    nlinarith [mul_self_nonneg (p (r 0))]

end RheoOED
