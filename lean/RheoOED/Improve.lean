import RheoOED.Haar

/-!
# Moving one reading time later always helps

If one exponent of the space is increased, the error of the best approximation strictly decreases.
The proof is pointwise: the new approximation interpolates the zeros of the old error, and the ratio of
the two errors is then strictly between `0` and `1`.
-/

open Finset
open scoped ContDiff
namespace RheoOED

/-- `f` is better approximated, strictly, after raising one exponent up to at most `τ`. -/
def Improves (X : Set ℝ) (f : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ (L : List ℝ) (lam lam' : ℝ), (∀ μ ∈ L, μ ≤ τ) → lam < lam' → lam' ≤ τ → ∀ p E r σ, Cert X f (lam :: L) p E r σ →
    ∃ q ∈ V (lam' :: L), ∃ E' < E, ∀ x ∈ X, |f x - q x| ≤ E'

/-- A pointwise strict improvement is a uniform one. -/
theorem uniform_of_pointwise {X : Set ℝ} (hX : IsCompact X) (hne : X.Nonempty) {u v : ℝ → ℝ} (hu : ContinuousOn u X)
    {E : ℝ} (hE : 0 < E) (hv : ∀ x ∈ X, |v x| ≤ E) (h : ∀ x ∈ X, u x = 0 ∨ |u x| < |v x|) :
    ∃ E' < E, ∀ x ∈ X, |u x| ≤ E' := by
  obtain ⟨x, hx, mx⟩ := hX.exists_isMaxOn hne hu.abs
  refine ⟨|u x|, ?_, fun y hy => mx hy⟩
  rcases h x hx with e | e
  · rw [e, abs_zero]; exact hE
  · exact e.trans_le (hv x hx)

theorem Zer_insert {k : ℕ} {h : ℝ → ℝ} {z : Fin k → ℝ} (hz : StrictMono z) (h0 : ∀ i, h (z i) = 0) {x : ℝ} (hx : h x = 0)
    (hn : ∀ i, z i ≠ x) : Zer (k + 1) h := by
  classical
  refine Zer_of_finset (s := insert x (univ.image z)) ?_ fun y hy => ?_
  · rw [card_insert_of_notMem, card_image_of_injective _ hz.injective]
    · simp
    · intro hx'; obtain ⟨i, -, e⟩ := mem_image.mp hx'; exact hn i e
  · rcases mem_insert.mp hy with e | hy
    · rw [e]; exact hx
    · obtain ⟨i, -, e⟩ := mem_image.mp hy; rw [← e]; exact h0 i

theorem Zer.one {h : ℝ → ℝ} (H : Zer 1 h) : ∃ x, h x = 0 := by obtain ⟨z, -, h0⟩ := H; exact ⟨z 0, h0 0⟩

theorem Zig.zero {ε : ℝ} {h : ℝ → ℝ} (H : Zig 0 ε h) : ∃ x, 0 < ε * h x := by
  obtain ⟨x, _, _, _, _, hs⟩ := H; exact ⟨x, hs⟩

theorem smul_smooth (c : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (c • u) := contDiff_const.smul hu

theorem sub_smul_smooth (c : ℝ) {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (u + c • v) :=
  hu.add (smul_smooth c hv)

theorem add_smooth {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (u + v) := hu.add hv

theorem Zig_of_finset {h : ℝ → ℝ} {s : Finset ℝ} {k : ℕ} (hk : k ≤ s.card) (hs : ∀ x ∈ s, h x = 0) {x₀ ε : ℝ}
    (hx : ∀ x ∈ s, x₀ < x) (h0 : 0 < ε * h x₀) : Zig k ε h :=
  ⟨x₀, fun i => s.orderEmbOfFin rfl (Fin.castLE hk i), fun i j hij => (s.orderEmbOfFin rfl).strictMono (by simpa using hij),
    fun _ => hx _ (s.orderEmbOfFin_mem rfl _), fun _ => hs _ (s.orderEmbOfFin_mem rfl _), h0⟩

/-- Interpolation at an increasing family. -/
theorem interp_fin (L : List ℝ) {z : Fin L.length → ℝ} (hz : StrictMono z) (y : ℝ → ℝ) : ∃ h ∈ V L, ∀ i, h (z i) = y (z i) := by
  classical
  obtain ⟨h, hh, e⟩ := interp L (s := univ.image z) (by rw [card_image_of_injective _ hz.injective]; simp) y
  exact ⟨h, hh, fun i => e _ (mem_image_of_mem z (mem_univ i))⟩

/-- **Prediction at a later time `T`**: `f(x) = e^{-Tx}`. -/
theorem improves_exp {X : Set ℝ} (hX : IsCompact X) {T τ : ℝ} (hT : τ < T) : Improves X (ex T) τ := by
  intro L lam lam' hL hl hl' p E r σ C
  -- zeros of the error
  have es : ContDiff ℝ ∞ (ex T + (-1 : ℝ) • p) := sub_smul_smooth _ (ex_smooth T) C.mem.1
  have ev : ∀ x, (ex T + (-1 : ℝ) • p) x = ex T x - p x := fun x => by simp; ring
  choose z hz hz0 using fun i => zero_between (C.mono (Fin.castSucc_lt_succ i)) es.continuous.continuousOn
    (by rw [ev, ev]; exact C.err_alt i)
  have zm : StrictMono z := fun i j hij =>
    (hz i).2.trans_le ((C.mono.monotone (by rw [Fin.le_def]; simp; exact hij)).trans (hz j).1.le)
  obtain ⟨q, qV, hq⟩ := interp_fin (lam' :: L) zm (ex T)
  obtain ⟨γ, hγ⟩ := Op_rest C.mem
  obtain ⟨β, hβ⟩ := Op_rest qV
  set P := (L.map fun μ => μ - T).prod with hP
  have P0 : P ≠ 0 := by
    have := prod_sign T L fun μ hμ => (hL μ hμ).trans_lt hT
    intro e; rw [← hP, e, mul_zero] at this; exact lt_irrefl _ this
  have qs : ContDiff ℝ ∞ (ex T + (-1 : ℝ) • q) := sub_smul_smooth _ (ex_smooth T) qV.1
  have qv : ∀ x, (ex T + (-1 : ℝ) • q) x = ex T x - q x := fun x => by simp; ring
  have Op_e : ∀ {g : ℝ → ℝ} {c ν : ℝ}, ContDiff ℝ ∞ g → Op L g = c • ex ν →
      Op L (ex T + (-1 : ℝ) • g) = P • ex T + (-c) • ex ν := by
    intro g c ν hg e
    rw [Op_add L (ex_smooth T) (smul_smooth _ hg), Op_smul L _ hg, Op_ex, e, smul_smul, neg_one_mul]
  -- signs of the remaining coefficients
  have sgn : ∀ {g : ℝ → ℝ} {c ν : ℝ}, ContDiff ℝ ∞ g → Op L g = c • ex ν → (∀ i, g (z i) = ex T (z i)) → 0 < P * c := by
    intro g c ν hg e hz'
    have Z : Zer (1 + L.length) (ex T + (-1 : ℝ) • g) := by
      rw [add_comm]; exact ⟨z, zm, fun i => by simp [hz' i]⟩
    obtain ⟨x, hx⟩ := (Zer.Op L (sub_smul_smooth _ (ex_smooth T) hg) Z).one
    rw [Op_e hg e] at hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    have a := ex_pos T x
    have b := ex_pos ν x
    have : (P * c) * ex ν x = P ^ 2 * ex T x := by linear_combination (-P) * hx
    have c1 : 0 < (P * c) * ex ν x := by rw [this]; positivity
    exact (pos_iff_pos_of_mul_pos c1).mpr b
  have Pγ := sgn C.mem.1 hγ fun i => by have := hz0 i; rw [ev] at this; linarith
  have Pβ := sgn qV.1 hβ hq
  -- pointwise comparison
  have key : ∀ x, ex T x - q x = 0 ∨ |ex T x - q x| < |ex T x - p x| := by
    intro x
    by_cases hx : ∃ i, z i = x
    · obtain ⟨i, rfl⟩ := hx; left; rw [hq]; ring
    push_neg at hx
    have pne : ex T x - p x ≠ 0 := by
      intro e
      -- one zero too many
      have m : (ex T + (-1 : ℝ) • p) ∈ V (T :: lam :: L) :=
        Submodule.add_mem _ (ex_mem List.mem_cons_self) (Submodule.smul_mem _ _ (V_cons_le _ _ C.mem))
      have := eq_zero_of_Zer _ m (Zer_insert zm hz0 (by rw [ev]; exact e) hx)
      have a := C.at' 0
      have b := congrFun this (r 0)
      rw [ev, a] at b
      have p1 := abs_pos.mpr (C.nz 0)
      have : σ 0 / |σ 0| * E ≠ 0 := mul_ne_zero (div_ne_zero (C.nz 0) p1.ne') C.pos.ne'
      exact this b
    right
    set c := (ex T x - q x) / (ex T x - p x) with hc
    have ce : ex T x - q x = c * (ex T x - p x) := by rw [hc]; field_simp
    set u : ℝ → ℝ := (ex T + (-1 : ℝ) • q) + (-c) • (ex T + (-1 : ℝ) • p) with hu
    have us : ContDiff ℝ ∞ u := sub_smul_smooth _ qs es
    have Z : Zer (2 + L.length) u := by
      have : Zer ((L.length + 1) + 1) u := Zer_insert zm (fun i => by
        rw [hu, Pi.add_apply, Pi.smul_apply, hz0, qv, hq]; simp) (by
        rw [hu, Pi.add_apply, Pi.smul_apply, ev, qv, ce]; simp) hx
      rw [add_comm]; exact this
    have W := Zer.Op L us Z
    have Wv : Op L u = ((1 - c) * P) • ex T + ((-β) • ex lam' + (c * γ) • ex lam) := by
      rw [hu, Op_add L qs (smul_smooth _ es), Op_smul L _ es, Op_e qV.1 hβ, Op_e C.mem.1 hγ]
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have sW : ContDiff ℝ ∞ (Op L u) := Op_smooth L us
    have dv : ∀ ν y, dop ν (Op L u) y = (1 - c) * P * (ν - T) * ex T y - β * (ν - lam') * ex lam' y + c * γ * (ν - lam) * ex lam y := by
      intro ν y
      rw [Wv, dop_add ν (smul_smooth _ (ex_smooth T)) (add_smooth (smul_smooth _ (ex_smooth _)) (smul_smooth _ (ex_smooth _))),
        dop_add ν (smul_smooth _ (ex_smooth _)) (smul_smooth _ (ex_smooth _)), dop_smul ν _ (ex_smooth _), dop_smul ν _ (ex_smooth _),
        dop_smul ν _ (ex_smooth _), dop_ex, dop_ex, dop_ex]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    obtain ⟨y₁, h1⟩ := (Zer.dop lam sW W).one
    obtain ⟨y₂, h2⟩ := (Zer.dop lam' sW W).one
    rw [dv] at h1 h2
    have P2 : 0 < P ^ 2 := by positivity
    have lT : lam' < T := hl'.trans_lt hT
    have c1 : 0 < 1 - c := by
      have a := ex_pos T y₁
      have b := ex_pos lam' y₁
      have e : (1 - c) * (P ^ 2 * (T - lam) * ex T y₁) = (P * β) * (lam' - lam) * ex lam' y₁ := by linear_combination (-P) * h1
      have p1 : 0 < P ^ 2 * (T - lam) * ex T y₁ := mul_pos (mul_pos P2 (by linarith)) a
      have p2 : 0 < (1 - c) * (P ^ 2 * (T - lam) * ex T y₁) := by
        rw [e]; exact mul_pos (mul_pos Pβ (by linarith)) b
      exact (pos_iff_pos_of_mul_pos p2).mpr p1
    have c0 : 0 < c := by
      have a := ex_pos T y₂
      have b := ex_pos lam y₂
      have e : c * ((P * γ) * (lam' - lam) * ex lam y₂) = (1 - c) * P ^ 2 * (T - lam') * ex T y₂ := by linear_combination P * h2
      have p1 : 0 < (P * γ) * (lam' - lam) * ex lam y₂ := mul_pos (mul_pos Pγ (by linarith)) b
      have p2 : 0 < c * ((P * γ) * (lam' - lam) * ex lam y₂) := by
        rw [e]; exact mul_pos (mul_pos (mul_pos c1 P2) (by linarith)) a
      exact (pos_iff_pos_of_mul_pos p2).mpr p1
    rw [ce, abs_mul, abs_of_pos c0]
    have := abs_pos.mpr pne
    nlinarith
  obtain ⟨E', hE', b⟩ := uniform_of_pointwise hX ⟨r 0, C.inX 0⟩ (u := fun x => ex T x - q x) (v := fun x => ex T x - p x)
    (((ex_smooth T).continuous.sub qV.1.continuous).continuousOn) C.pos C.err fun x _ => key x
  exact ⟨q, qV, E', hE', b⟩

/-- The target `θ = μ({0})`. -/
noncomputable def ind (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem ind_zero : ind 0 = 1 := if_pos rfl
theorem ind_ne {x : ℝ} (h : x ≠ 0) : ind x = 0 := if_neg h

/-- Rates `0` or in `[a,b]`. -/
def rates (a b : ℝ) : Set ℝ := {0} ∪ Set.Icc a b

theorem rates_nonneg {a b x : ℝ} (ha : 0 < a) (h : x ∈ rates a b) : 0 ≤ x := by
  rcases h with h | h
  · exact (Set.mem_singleton_iff.mp h).ge
  · exact ha.le.trans h.1

/-- Structure of a certificate for the target `θ`: the first point is `0`. -/
theorem cert_ind {a b : ℝ} (ha : 0 < a) {L : List ℝ} {p : ℝ → ℝ} {E : ℝ} {r σ : Fin (L.length + 1) → ℝ}
    (C : Cert (rates a b) ind L p E r σ) : r 0 = 0 ∧ 0 < σ 0 ∧ p 0 = 1 - E ∧ ∀ i : Fin L.length, r i.succ ∈ Set.Icc a b := by
  have v := C.val
  have z : r 0 = 0 := by
    by_contra h0
    have pos : ∀ i, r i ≠ 0 := fun i e => by
      have a1 := rates_nonneg ha (C.inX 0)
      have a2 := C.mono.monotone (Fin.zero_le i)
      exact h0 (le_antisymm (e ▸ a2) a1)
    rw [sum_eq_zero fun i _ => by rw [ind_ne (pos i), mul_zero]] at v
    linarith [C.pos]
  have ne : ∀ i : Fin L.length, r i.succ ≠ 0 := fun i e => by
    have := C.mono (Fin.succ_pos i); rw [z, e] at this; exact lt_irrefl _ this
  have s0 : σ 0 = 2 * E := by
    rw [← v, Fin.sum_univ_succ, z, ind_zero, mul_one, sum_eq_zero fun i _ => by rw [ind_ne (ne i), mul_zero], add_zero]
  have sp : 0 < σ 0 := by rw [s0]; linarith [C.pos]
  refine ⟨z, sp, ?_, fun i => (C.inX i.succ).resolve_left (ne i)⟩
  have := C.at' 0
  rw [z, ind_zero, abs_of_pos sp, div_self sp.ne', one_mul] at this; linarith

/-- The best approximation of `θ` is positive at `0`, and has all its zeros in the spectrum. -/
theorem cert_ind_zeros {a b : ℝ} (ha : 0 < a) {lam : ℝ} {L : List ℝ} {p : ℝ → ℝ} {E : ℝ} {r σ : Fin ((lam :: L).length + 1) → ℝ}
    (C : Cert (rates a b) ind (lam :: L) p E r σ) : 0 < p 0 ∧ ∃ z : Fin L.length → ℝ, StrictMono z ∧ (∀ i, 0 < z i) ∧ ∀ i, p (z i) = 0 := by
  obtain ⟨r0, s0, p0, rI⟩ := cert_ind ha C
  have rp : ∀ i, 0 < r (Fin.succ i) := fun i => ha.trans_le (rI i).1
  have val : ∀ i, ind (r (Fin.succ i)) = 0 := fun i => ind_ne (rp i).ne'
  choose z hz hz0 using fun i : Fin L.length => zero_between (C.mono (Fin.castSucc_lt_succ i.succ)) C.mem.1.continuous.continuousOn (by
    have := C.err_alt i.succ
    have e : (i.succ : Fin (lam :: L).length).castSucc = (i.castSucc).succ := by ext; simp
    rw [e] at this ⊢
    rw [val, val] at this; linarith)
  have zm : StrictMono z := fun i j hij =>
    (hz i).2.trans_le ((C.mono.monotone (by rw [Fin.le_def]; simp; exact hij)).trans (hz j).1.le)
  obtain ⟨o, ho⟩ : ∃ o : Fin (lam :: L).length, o.val = 0 := ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
  have zp : ∀ i, r (Fin.succ o) < z i := fun i =>
    (C.mono.monotone (by rw [Fin.le_def]; simp [ho])).trans_lt (hz i).1
  refine ⟨?_, z, zm, fun i => (rp o).trans (zp i), hz0⟩
  -- value at the second point
  have p1 : p (r (Fin.succ o)) = E := by
    have h := C.at' (Fin.succ o)
    have al := C.alt o
    rw [show o.castSucc = 0 from Fin.ext (by simp [ho])] at al
    have neg : σ (Fin.succ o) < 0 := by
      by_contra hn; have := mul_nonneg s0.le (not_lt.mp hn); linarith
    rw [val, abs_of_neg neg, div_neg, div_self neg.ne] at h; linarith
  by_contra h0
  obtain ⟨c, hc, c0⟩ := intermediate_value_Icc (rp o).le C.mem.1.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨not_lt.mp h0, by rw [p1]; exact C.pos.le⟩)
  have := eq_zero_of_Zer _ C.mem (Zer_insert zm hz0 c0 fun i e => by have := zp i; rw [e] at this; linarith [hc.2])
  rw [this] at p1; exact C.pos.ne p1

/-- **Estimating the permanent part.** -/
theorem improves_ind {a b τ : ℝ} (ha : 0 < a) : Improves (rates a b) ind τ := by
  classical
  intro L lam lam' _ hl _ p E r σ C
  obtain ⟨p0, z, zm, zp, z0⟩ := cert_ind_zeros ha C
  obtain ⟨r0, s0, pE, rI⟩ := cert_ind ha C
  have ab : a ≤ b := (rI ⟨0, Nat.succ_pos _⟩).1.trans (rI ⟨0, Nat.succ_pos _⟩).2
  have pI : ∀ x ∈ Set.Icc a b, |p x| ≤ E := fun x hx => by
    have := C.err x (Or.inr hx); rwa [ind_ne (ha.trans_le hx.1).ne', zero_sub, abs_neg] at this
  -- new approximation: same zeros and same value at `0`
  have n0 : (0:ℝ) ∉ univ.image z := fun h => by obtain ⟨i, -, e⟩ := mem_image.mp h; exact (zp i).ne' e
  have ci : (univ.image z).card = L.length := by rw [card_image_of_injective _ zm.injective]; simp
  obtain ⟨q, qV, hq⟩ := interp (lam' :: L) (s := insert 0 (univ.image z)) (by rw [card_insert_of_notMem n0, ci]; rfl) p
  have q0 : q 0 = p 0 := hq 0 (mem_insert_self _ _)
  have qz : ∀ i, q (z i) = 0 := fun i => by rw [hq _ (mem_insert_of_mem (mem_image_of_mem z (mem_univ i))), z0]
  obtain ⟨γ, hγ⟩ := Op_rest C.mem
  obtain ⟨β, hβ⟩ := Op_rest qV
  have Γ : 0 < (-1) ^ L.length * γ := by
    have Z : Zig (0 + L.length) 1 p := by rw [zero_add]; exact ⟨0, z, zm, zp, z0, by simpa using p0⟩
    obtain ⟨x, hx⟩ := (Zig.Op L C.mem.1 Z).zero
    rw [hγ, Pi.smul_apply, smul_eq_mul, mul_one, ← mul_assoc] at hx
    exact (pos_iff_pos_of_mul_pos hx).mpr (ex_pos _ _)
  have key : ∀ x ∈ Set.Icc a b, q x = 0 ∨ |q x| < |p x| := by
    intro x hx
    have x0 : 0 < x := ha.trans_le hx.1
    by_cases hx' : ∃ i, z i = x
    · obtain ⟨i, rfl⟩ := hx'; exact Or.inl (qz i)
    push_neg at hx'
    have pne : p x ≠ 0 := fun e => by
      have := eq_zero_of_Zer _ C.mem (Zer_insert zm z0 e hx')
      rw [this] at p0; exact lt_irrefl _ p0
    right
    set c := q x / p x with hc
    have ce : q x = c * p x := by rw [hc]; field_simp
    set u : ℝ → ℝ := q + (-c) • p with hu
    have us : ContDiff ℝ ∞ u := sub_smul_smooth _ qV.1 C.mem.1
    have uv : ∀ y, u y = q y - c * p y := fun y => by rw [hu]; simp; ring
    have nx : x ∉ univ.image z := fun h => by obtain ⟨i, -, e⟩ := mem_image.mp h; exact hx' i e
    have uz : ∀ y ∈ insert x (univ.image z), u y = 0 := fun y hy => by
      rw [uv]
      rcases mem_insert.mp hy with e | hy
      · rw [e, ce]; ring
      · obtain ⟨i, -, e⟩ := mem_image.mp hy; rw [← e, qz, z0]; ring
    have cx : (insert x (univ.image z)).card = 1 + L.length := by rw [card_insert_of_notMem nx, ci, add_comm]
    have sW : ContDiff ℝ ∞ (Op L u) := Op_smooth L us
    have dv : ∀ y, dop lam' (Op L u) y = -(c * γ) * (lam' - lam) * ex lam y := by
      intro y
      have Wv : Op L u = β • ex lam' + (-(c * γ)) • ex lam := by
        rw [hu, Op_add L qV.1 (smul_smooth _ C.mem.1), Op_smul L _ C.mem.1, hγ, hβ, smul_smul, neg_mul]
      rw [Wv, dop_add _ (smul_smooth _ (ex_smooth _)) (smul_smooth _ (ex_smooth _)), dop_smul _ _ (ex_smooth _),
        dop_smul _ _ (ex_smooth _), dop_ex, dop_ex]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have γ0 : γ ≠ 0 := fun e => by rw [e, mul_zero] at Γ; exact lt_irrefl _ Γ
    have c1 : 1 - c ≠ 0 := by
      intro e
      have n0' : (0:ℝ) ∉ insert x (univ.image z) := fun h => (mem_insert.mp h).elim (fun e => x0.ne e) n0
      have Z : Zer (1 + 1 + L.length) u := Zer_of_finset (s := insert 0 (insert x (univ.image z)))
        (by rw [card_insert_of_notMem n0', cx]; omega) fun y hy => by
          rcases mem_insert.mp hy with e' | hy
          · rw [e', uv, q0]; linear_combination p 0 * e
          · exact uz y hy
      obtain ⟨y, hy⟩ := (Zer.dop lam' sW (Zer.Op L us Z)).one
      rw [dv] at hy
      have c1 : c = 1 := by linarith
      have := ex_pos lam y
      rw [c1, one_mul] at hy
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr γ0) (sub_pos.mpr hl).ne') this.ne' hy
    have Z : Zig (1 + L.length) (1 - c) u := Zig_of_finset cx.ge uz (x₀ := 0) (fun y hy => by
        rcases mem_insert.mp hy with e | hy
        · rw [e]; exact x0
        · obtain ⟨i, -, e⟩ := mem_image.mp hy; rw [← e]; exact zp i) (by
      rw [uv, q0]
      have := mul_self_pos.mpr c1
      nlinarith)
    obtain ⟨y, hy⟩ := (Zig.dop lam' sW (Zig.Op L us Z)).zero
    rw [dv] at hy
    have ey := ex_pos lam y
    have cc : 0 < c * (1 - c) := by
      have e : -((-1) ^ L.length * (1 - c)) * (-(c * γ) * (lam' - lam) * ex lam y) =
          c * (1 - c) * (((-1) ^ L.length * γ) * (lam' - lam) * ex lam y) := by ring
      rw [e] at hy
      exact (pos_iff_pos_of_mul_pos hy).mpr (mul_pos (mul_pos Γ (sub_pos.mpr hl)) ey)
    have c0 : 0 < c := by nlinarith
    have c2 : c < 1 := by nlinarith
    rw [ce, abs_mul, abs_of_pos c0]
    have := abs_pos.mpr pne
    nlinarith
  obtain ⟨E₁, h1, h2⟩ := uniform_of_pointwise isCompact_Icc ⟨a, le_rfl, ab⟩ qV.1.continuous.continuousOn C.pos pI key
  have E10 : 0 ≤ E₁ := (abs_nonneg _).trans (h2 a ⟨le_rfl, ab⟩)
  have E0 := C.pos
  -- a slight rescaling also improves the value at `0`
  set d := min ((E - E₁) / (2 * E)) E with hd
  have d0 : 0 < d := lt_min (div_pos (by linarith) (by linarith)) E0
  have d1 : d * (2 * E) ≤ E - E₁ := by
    have := min_le_left ((E - E₁) / (2 * E)) E; rwa [← hd, le_div_iff₀ (by linarith)] at this
  have d2 : d ≤ E := min_le_right _ _
  have pE' : 0 < 1 - E := pE ▸ p0
  refine ⟨(1 + d) • q, Submodule.smul_mem _ _ qV, max ((1 + d) * E₁) |E - d * (1 - E)|, max_lt ?_ ?_, fun x hx => ?_⟩
  · nlinarith
  · rw [abs_lt]; constructor <;> nlinarith
  · rcases hx with hx | hx
    · rw [Set.mem_singleton_iff.mp hx, ind_zero, Pi.smul_apply, smul_eq_mul, q0, pE]
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      congr 1; ring
    · refine le_trans ?_ (le_max_left _ _)
      rw [ind_ne (ha.trans_le hx.1).ne', zero_sub, abs_neg, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + d)]
      exact mul_le_mul_of_nonneg_left (h2 x hx) (by linarith)

end RheoOED
