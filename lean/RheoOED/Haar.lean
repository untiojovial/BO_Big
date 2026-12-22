import RheoOED.ExpPoly
import RheoOED.Duality

/-!
# Best approximation by exponential polynomials: the error alternates
-/

open Finset
namespace RheoOED

/-- `p` is the best approximation of `f` on `X` from `V L`; the error reaches `±E` with alternating
signs at the points `r`, and the weights `σ` certify optimality. -/
structure Cert (X : Set ℝ) (f : ℝ → ℝ) (L : List ℝ) (p : ℝ → ℝ) (E : ℝ) (r σ : Fin (L.length + 1) → ℝ) : Prop where
  mem : p ∈ V L
  pos : 0 < E
  err : ∀ x ∈ X, |f x - p x| ≤ E
  best : ∀ q ∈ V L, ∀ E', (∀ x ∈ X, |f x - q x| ≤ E') → E ≤ E'
  mono : StrictMono r
  inX : ∀ i, r i ∈ X
  nz : ∀ i, σ i ≠ 0
  tv : ∑ i, |σ i| = 2
  at' : ∀ i, f (r i) - p (r i) = σ i / |σ i| * E
  ann : ∀ g ∈ V L, ∑ i, σ i * g (r i) = 0
  alt : ∀ i : Fin L.length, σ i.castSucc * σ i.succ < 0

/-- Total: the certificate applied to `f` gives `2E`. -/
theorem Cert.val {X : Set ℝ} {f : ℝ → ℝ} {L : List ℝ} {p : ℝ → ℝ} {E : ℝ} {r σ : Fin (L.length + 1) → ℝ}
    (h : Cert X f L p E r σ) : ∑ i, σ i * f (r i) = 2 * E := by
  have e : ∀ i, σ i * f (r i) = |σ i| * E + σ i * p (r i) := fun i => by
    have a := h.at' i
    have p1 := abs_pos.mpr (h.nz i)
    have : σ i * (σ i / |σ i|) = |σ i| := by
      rw [← mul_div_assoc, ← abs_mul_abs_self, mul_div_assoc, div_self p1.ne', mul_one]
    calc _ = σ i * (f (r i) - p (r i)) + σ i * p (r i) := by ring
      _ = σ i * (σ i / |σ i|) * E + σ i * p (r i) := by rw [a]; ring
      _ = _ := by rw [this]
  simp only [e, sum_add_distrib]; rw [h.ann p h.mem, ← sum_mul, h.tv, add_zero]

/-- Weights on at most `|L|` points cannot annihilate `V L`. -/
theorem no_small_annihilator {L : List ℝ} {R : Finset ℝ} {ω : ℝ → ℝ} (hR : R.card ≤ L.length)
    (h : ∀ g ∈ V L, ∑ x ∈ R, ω x * g x = 0) : ∀ x ∈ R, ω x = 0 := by
  intro x hx
  obtain ⟨s, hs, sc⟩ := Infinite.exists_superset_card_eq R L.length hR
  obtain ⟨g, hg, gs⟩ := interp L sc (fun y => if y = x then 1 else 0)
  have := h g hg
  rw [sum_eq_single x] at this
  · rw [gs x (hs hx), if_pos rfl, mul_one] at this; exact this
  · intro y hy hyx; rw [gs y (hs hy), if_neg hyx, mul_zero]
  · exact fun z => absurd hx z

theorem exists_cert {X : Set ℝ} [CompactSpace X] [Nonempty X] {f : ℝ → ℝ} (hf : Continuous fun x : X => f x) {L : List ℝ}
    (hL : ∀ p ∈ V L, ∃ x ∈ X, f x ≠ p x) : ∃ p E r σ, Cert X f L p E r σ := by
  classical
  let T : V L →ₗ[ℝ] (X → ℝ) := { toFun := fun h x => h.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨p, ⟨⟨p, pL⟩, rfl⟩, E, E0, h1, h2, R, ω, cR, nz, at', tv, ann⟩ := exists_certificate (S := LinearMap.range T) hf
    (by rintro _ ⟨g, rfl⟩; exact (g.2.1.continuous).comp continuous_subtype_val)
    (by rintro ⟨⟨p, hp⟩, e⟩
        obtain ⟨x, hx, ne⟩ := hL p hp
        exact ne (congrFun e ⟨x, hx⟩).symm)
  have cR' : R.card ≤ L.length + 1 := cR.trans (Nat.succ_le_succ ((LinearMap.finrank_range_le T).trans (V_finite L).2.le))
  set ω' : ℝ → ℝ := fun x => if h : x ∈ X then ω ⟨x, h⟩ else 0 with hω'
  have ωv : ∀ z : X, ω' z = ω z := fun z => by simp only [hω', dif_pos z.2]
  set R' : Finset ℝ := R.map ⟨Subtype.val, Subtype.val_injective⟩ with hR'
  have sumR : ∀ F : ℝ → ℝ → ℝ, ∑ z ∈ R, F (ω z) z = ∑ x ∈ R', F (ω' x) x := by
    intro F; rw [hR', sum_map]; exact sum_congr rfl fun z _ => by simp only [Function.Embedding.coeFn_mk, ωv]
  have ann' : ∀ g ∈ V L, ∑ x ∈ R', ω' x * g x = 0 := fun g hg => by
    rw [← sumR fun w x => w * g x]; exact ann _ ⟨⟨g, hg⟩, rfl⟩
  have memR : ∀ x ∈ R', ∃ z ∈ R, (z : ℝ) = x := fun x hx => by
    obtain ⟨z, hz, e⟩ := mem_map.mp hx; exact ⟨z, hz, e⟩
  have card : R'.card = L.length + 1 := by
    refine le_antisymm (by rw [hR', card_map]; exact cR') (Nat.succ_le_of_lt (lt_of_not_ge fun hc => ?_))
    have z := no_small_annihilator hc ann'
    have : R = ∅ := by
      refine eq_empty_of_forall_not_mem fun x hx => nz x hx ?_
      rw [← ωv]; exact z x (mem_map.mpr ⟨x, hx, rfl⟩)
    rw [this, sum_empty] at tv; norm_num at tv
  set r := R'.orderEmbOfFin card with hr
  have rm : ∀ i, r i ∈ R' := fun i => R'.orderEmbOfFin_mem card i
  have sumr : ∀ F : ℝ → ℝ, ∑ x ∈ R', F x = ∑ i, F (r i) := by
    intro F
    conv_lhs => rw [← map_orderEmbOfFin_univ R' card]
    rw [sum_map]; rfl
  have annr : ∀ g ∈ V L, ∑ i, ω' (r i) * g (r i) = 0 := fun g hg => by rw [← sumr fun x => ω' x * g x]; exact ann' g hg
  refine ⟨p, E, r, fun i => ω' (r i), ⟨pL, E0, fun x hx => h1 ⟨x, hx⟩,
    fun q hq E' hE' => h2 _ ⟨⟨q, hq⟩, rfl⟩ E' fun z => hE' z z.2, r.strictMono, fun i => ?_, fun i => ?_, ?_, fun i => ?_, annr, fun i => ?_⟩⟩
  · obtain ⟨z, -, e⟩ := memR _ (rm i); rw [← e]; exact z.2
  · obtain ⟨z, hz, e⟩ := memR _ (rm i); simp only [← e, ωv]; exact nz z hz
  · rw [← tv, sumR fun w _ => |w|, sumr fun x => |ω' x|]
  · obtain ⟨z, hz, e⟩ := memR _ (rm i); simp only [← e, ωv]; exact at' z hz
  · -- alternation
    have lt : r i.castSucc < r i.succ := r.strictMono (Fin.castSucc_lt_succ i)
    obtain ⟨g, gL, gs⟩ := interp L (s := R'.erase (r i.succ)) (by rw [card_erase_of_mem (rm _), card]; rfl)
      (fun y => if y = r i.castSucc then 1 else 0)
    have g1 : g (r i.castSucc) = 1 := by rw [gs _ (mem_erase.mpr ⟨lt.ne, rm _⟩), if_pos rfl]
    have g0 : ∀ j, j ≠ i.castSucc → j ≠ i.succ → g (r j) = 0 := fun j h1 h2 => by
      rw [gs _ (mem_erase.mpr ⟨fun e => h2 (r.injective e), rm _⟩), if_neg fun e => h1 (r.injective e)]
    have s := annr g gL
    have ij : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ i).ne
    rw [← add_sum_erase _ _ (mem_univ i.castSucc), ← add_sum_erase _ _ (mem_erase.mpr ⟨ij.symm, mem_univ i.succ⟩),
      sum_eq_zero fun j hj => by
        have a := mem_erase.mp hj
        rw [g0 j (mem_erase.mp a.2).1 a.1, mul_zero], g1] at s
    -- `g` is positive at the next point
    have gp : 0 < g (r i.succ) := by
      by_contra neg
      obtain ⟨c, hc, c0⟩ := intermediate_value_Icc' lt.le gL.1.continuous.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨not_lt.mp neg, by rw [g1]; norm_num⟩)
      have c1 : r i.castSucc < c := lt_of_le_of_ne hc.1 fun e => by rw [← e, g1] at c0; norm_num at c0
      have cn : c ∉ (R'.erase (r i.succ)).erase (r i.castSucc) := by
        intro hc'
        have a := mem_erase.mp hc'
        have b := mem_erase.mp a.2
        obtain ⟨j, hj⟩ : ∃ j, r j = c := by
          have : c ∈ Set.range r := by rw [hr, range_orderEmbOfFin]; exact mem_coe.mpr b.2
          exact this
        have l1 : i.castSucc < j := r.strictMono.lt_iff_lt.mp (hj ▸ c1)
        have l2 : j < i.succ := r.strictMono.lt_iff_lt.mp (hj ▸ lt_of_le_of_ne hc.2 b.1)
        rw [Fin.lt_def] at l1 l2; simp at l1 l2; omega
      have := eq_zero_of_Zer L gL (Zer_of_finset (s := insert c ((R'.erase (r i.succ)).erase (r i.castSucc))) (by
          rw [card_insert_of_notMem cn, card_erase_of_mem (mem_erase.mpr ⟨lt.ne, rm _⟩), card_erase_of_mem (rm _), card]
          have := i.pos; omega) fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact c0
        · have a := mem_erase.mp hx
          rw [gs x a.2, if_neg a.1])
      rw [this] at g1; simp at g1
    have n1 := nz
    have ne : ω' (r i.succ) ≠ 0 := by
      obtain ⟨z, hz, e⟩ := memR _ (rm i.succ); rw [← e, ωv]; exact nz z hz
    have e1 : ω' (r i.castSucc) = -(ω' (r i.succ) * g (r i.succ)) := by linarith
    show ω' (r i.castSucc) * ω' (r i.succ) < 0
    rw [e1]
    have := mul_pos (mul_self_pos.mpr ne) gp
    nlinarith

/-- A continuous function with opposite signs at two points vanishes between them. -/
theorem zero_between {e : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (he : ContinuousOn e (Set.Icc x y)) (h : e x * e y < 0) :
    ∃ z ∈ Set.Ioo x y, e z = 0 := by
  have nx : e x ≠ 0 := fun z => by rw [z, zero_mul] at h; exact lt_irrefl _ h
  have ny : e y ≠ 0 := fun z => by rw [z, mul_zero] at h; exact lt_irrefl _ h
  obtain ⟨z, hz, z0⟩ : ∃ z ∈ Set.Icc x y, e z = 0 := by
    rcases mul_neg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
    · exact intermediate_value_Icc' hxy.le he ⟨b.le, a.le⟩
    · exact intermediate_value_Icc hxy.le he ⟨a.le, b.le⟩
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 fun e' => nx (e' ▸ z0), lt_of_le_of_ne hz.2 fun e' => ny (e' ▸ z0)⟩, z0⟩

/-- Signs of the error at consecutive points of the certificate are opposite. -/
theorem Cert.err_alt {X : Set ℝ} {f : ℝ → ℝ} {L : List ℝ} {p : ℝ → ℝ} {E : ℝ} {r σ : Fin (L.length + 1) → ℝ}
    (h : Cert X f L p E r σ) (i : Fin L.length) :
    (f (r i.castSucc) - p (r i.castSucc)) * (f (r i.succ) - p (r i.succ)) < 0 := by
  rw [h.at', h.at']
  have a := h.alt i
  have p1 := abs_pos.mpr (h.nz i.castSucc)
  have p2 := abs_pos.mpr (h.nz i.succ)
  have p3 := h.pos
  have : σ i.castSucc / |σ i.castSucc| * E * (σ i.succ / |σ i.succ| * E) =
      (σ i.castSucc * σ i.succ) * (E * E / (|σ i.castSucc| * |σ i.succ|)) := by field_simp; ring
  rw [this]; exact mul_neg_of_neg_of_pos a (by positivity)

/-- One operator less than the order leaves a multiple of the remaining exponential. -/
theorem Op_rest {lam : ℝ} {L : List ℝ} {p : ℝ → ℝ} (hp : p ∈ V (lam :: L)) : ∃ γ : ℝ, Op L p = γ • ex lam := by
  have : dop lam (Op L p) = 0 := by rw [← Op_dop L lam hp.1]; exact hp.2
  exact ⟨_, dop_eq_zero (Op_smooth L hp.1) this⟩

theorem prod_sign (T : ℝ) : ∀ L : List ℝ, (∀ μ ∈ L, μ < T) → 0 < (-1) ^ L.length * (L.map fun μ => μ - T).prod
  | [], _ => by simp
  | μ :: L, h => by
    have a := prod_sign T L fun ν hν => h ν (List.mem_cons_of_mem _ hν)
    have b := h μ List.mem_cons_self
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    nlinarith

end RheoOED
