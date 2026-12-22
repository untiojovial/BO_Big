import RheoOED.RandomFreq
import RheoOED.HDeriv
/-!
# Corollary 8 with whole numbers of repetitions

`M` readings are split in whole numbers `N_j ≥ 1`, `Σ N_j = M`. As `M → ∞` the least width and the optimal
designs are those of Corollary 8 with `ε = z ς / √M`, and `N_j / M` tends to the weights of Lemma 5.
-/
open Finset Real
namespace RheoOED

variable {a b wm wM : ℝ}

/-- Whole numbers of repetitions with any prescribed fractions, up to a factor `1 - δ`. -/
theorem exists_counts {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (w0 : ∀ j, 0 < w j) (w1 : ∑ j, w j = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ N : Fin n → ℕ, (∀ j, 0 < N j) ∧ ∑ j, N j = M ∧ ∀ j, (1 - δ) * w j ≤ N j / M := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := exists_min_image univ w univ_nonempty
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (1 / (δ * w i))
  have pi : 0 < δ * w i := mul_pos hδ (w0 i)
  refine ⟨M₀ + 1, Nat.succ_pos _, fun M hM => ?_⟩
  have M1 : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _; linarith
  have key : ∀ j, 1 ≤ M * (δ * w j) := fun j => by
    have h1 : 1 / (δ * w i) ≤ M := by linarith
    rw [div_le_iff₀ pi] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi j (mem_univ j)) hδ.le) M0.le)
  have fl : ∑ j, ⌊M * w j⌋₊ ≤ M := by
    have : ((∑ j, ⌊M * w j⌋₊ : ℕ) : ℝ) ≤ M := by
      push_cast
      refine (sum_le_sum fun j _ => Nat.floor_le (mul_nonneg M0.le (w0 j).le)).trans ?_
      rw [← mul_sum, w1, mul_one]
    exact_mod_cast this
  have low : ∀ j, (1 - δ) * w j * M ≤ (⌊M * w j⌋₊ : ℝ) := fun j => by
    have := Nat.lt_floor_add_one (M * w j); have := key j; linarith
  let N : Fin n → ℕ := fun j => ⌊M * w j⌋₊ + if j = i then M - ∑ l, ⌊M * w l⌋₊ else 0
  have ge : ∀ j, (⌊M * w j⌋₊ : ℝ) ≤ N j := fun j => by exact_mod_cast Nat.le_add_right _ _
  refine ⟨N, fun j => ?_, ?_, fun j => ?_⟩
  · have : 0 < (1 - δ) * w j * M := mul_pos (mul_pos (by linarith) (w0 j)) M0
    exact_mod_cast this.trans_le ((low j).trans (ge j))
  · simp only [N, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; omega
  · rw [le_div_iff₀ M0]; exact (low j).trans (ge j)

/-- Even without errors, twice the bias of a rule is at least `d_n`. -/
theorem bias_ge (ha : 0 < a) (hab : a < b) (hw : 0 < wm) {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ j, wm ≤ ω j) {c e : ℝ} {α β : Fin n → ℝ}
    (hr : IsFreqRule a b ω c α β e) : 1 / cosh (n * h a b wm) ^ 2 ≤ 2 * e := by
  classical
  haveI := isCompact_iff_compactSpace.mp (target_ind ha hab one_pos).compact
  haveI : Nonempty (rates a b) := ⟨⟨0, Or.inl rfl⟩⟩
  have p : ∀ j, 0 < ω j := fun j => hw.trans_le (hω j)
  have up : Delta a b (Set.range ω) 0 ≤ 2 * e := by
    have kc : ∀ (s : Bool) (j : Fin n), Continuous fun x : rates a b => kg a b wm s x 0 (ω j - wm) := fun s j => by
      have h0 := sub_nonneg.2 (hω j)
      generalize ω j - wm = z at h0
      exact (kg_cont (a := a) (b := b) hw (η := z) s 0).comp_continuous (f := fun x : rates a b => (x, z)) (by fun_prop)
        fun _ => ⟨trivial, h0, le_rfl⟩
    have hr' := (freqRule_iff (a := a) (b := b) (c := c) (e := e) hw hω (fun s => if s then β else α)).2 (by simpa using hr)
    have := ambiguity_le (target_ind ha hab one_pos).cont (k := fun s x => kg a b wm s x 0) kc le_rfl hr'
    rw [ambiguity_eq hw fun j => sub_nonneg.2 (hω j)] at this
    simpa only [add_sub_cancel, mul_zero, zero_mul, add_zero] using this
  refine le_trans ?_ up
  have e : Set.range ω = ((univ.image ω : Finset ℝ) : Set ℝ) := by simp
  rw [e, Delta_finset ha hab _ (by simpa using p)]
  have n0 : ∀ x ∈ univ.image ω, 0 ≤ h a b x := fun x hx => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx; exact (h_pos ha hab (p j)).le
  have s1 : ∑ x ∈ univ.image ω, h a b x ≤ ∑ j, h a b (ω j) := sum_image_le_of_nonneg fun x hx => n0 x hx
  have s2 : ∑ j, h a b (ω j) ≤ n * h a b wm :=
    (sum_le_card_nsmul _ _ (h a b wm) fun j _ => h_anti ha hab hw (hω j)).trans (by simp)
  have s0 := sum_nonneg n0
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (cosh_pos _).le ?_ 2)
  rw [cosh_le_cosh, abs_of_nonneg s0, abs_of_nonneg (s0.trans (s1.trans s2))]; exact s1.trans s2

/-- The noise level of `M` readings is eventually small. -/
theorem level_small {x ε₀ : ℝ} (hx : 0 < x) (h0 : 0 < ε₀) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → 0 < x / √M ∧ x / √M ≤ ε₀ := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge ((x / ε₀) ^ 2)
  refine ⟨M₀ + 1, Nat.succ_pos _, fun M hM => ?_⟩
  have M1 : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (sqrt_pos.2 M0), mul_comm, ← div_le_iff₀ h0]
  exact le_sqrt_of_sq_le (by linarith)

theorem randomExcess_pos (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    0 < n * freqA a b wm n ^ (1 - 1 / (n : ℝ)) * (2 ^ (n - 1) * freqC a b wm n * ε) ^ (1 / (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have A0 := freqA_pos ha hab hw hn
  have C0 : 0 < freqC a b wm m.succ := (random_law ha hab hw hM m).1
  positivity

/-- **Corollary 8, value, whole numbers.** For every `tol > 0` and all large `M`: with `ε = z ς / √M`, no frequencies in the
band, numbers of readings `N_j` with sum `M` and rule have twice the width below `randomValue … (-tol)`, and the
frequencies `randomFreq` with suitable `N_j` have a rule below `randomValue … tol`. -/
theorem random_counts_value (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n)
    {z ς : ℝ} (hz : 0 < z) (hς : 0 < ς) {tol : ℝ} (ht : 0 < tol) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (∀ (ω : Fin n → ℝ) (N : Fin n → ℕ), (∀ j, ω j ∈ Set.Icc wm wM) → (∀ j, 0 < N j) → ∑ j, N j = M → ∀ c α β e,
        IsFreqRule a b ω c α β e →
          randomValue a b wm n (z * ς / √M) (-tol) ≤ 2 * randomWidth α β (fun j => (N j : ℝ) / M) e (z * ς / √M)) ∧
      (∀ j, randomFreq a b wm n (z * ς / √M) j ∈ Set.Icc wm wM) ∧
      ∃ N : Fin n → ℕ, (∀ j, 0 < N j) ∧ ∑ j, N j = M ∧ ∃ c α β e, IsFreqRule a b (randomFreq a b wm n (z * ς / √M)) c α β e ∧
        2 * randomWidth α β (fun j => (N j : ℝ) / M) e (z * ς / √M) ≤ randomValue a b wm n (z * ς / √M) tol := by
  obtain ⟨ε₁, e1, V1⟩ := random_errors_value ha hab hw hM hn ht
  obtain ⟨ε₂, e2, V2⟩ := random_errors_value ha hab hw hM hn (half_pos ht)
  obtain ⟨M₁, m1, L⟩ := level_small (mul_pos hz hς) (lt_min e1 e2)
  obtain ⟨t, ht'⟩ : ∃ t, t = tol / (2 + tol) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht']; positivity
  have tt : t * (2 + tol) = tol := by rw [ht']; field_simp
  obtain ⟨M₂, m2, C⟩ := exists_counts hn (optWeight_pos hn) (optWeight_sum hn) (δ := t / (1 + t)) (by positivity)
    ((div_lt_one (by linarith)).2 (by linarith))
  refine ⟨max M₁ M₂, lt_max_of_lt_left m1, fun M hMM => ?_⟩
  obtain ⟨l0, l1⟩ := L M ((le_max_left _ _).trans hMM)
  have M0 : (0 : ℝ) < M := by exact_mod_cast m1.trans_le ((le_max_left _ _).trans hMM)
  obtain ⟨N, N0, NM, Nw⟩ := C M ((le_max_right _ _).trans hMM)
  generalize z * ς / √M = ε at *
  obtain ⟨low, -, -⟩ := V1 ε l0 (l1.trans (min_le_left _ _))
  obtain ⟨-, band, c, α, β, e, hr, hc⟩ := V2 ε l0 (l1.trans (min_le_right _ _))
  refine ⟨fun ω N hω hN hs => low ω _ hω (fun j => div_pos (by exact_mod_cast hN j) M0) ?_, band, N, N0, NM, c, α, β, e, hr, ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq M0.ne', ← hs]; push_cast; rfl
  · have be := bias_ge ha hab hw (fun j => (band j).1) hr
    have X0 := randomExcess_pos ha hab hw hM hn l0
    have sq : √(∑ j, (α j ^ 2 + β j ^ 2) / ((N j : ℝ) / M)) ≤ (1 + t) * √(∑ j, (α j ^ 2 + β j ^ 2) / optWeight n j) := by
      rw [← sqrt_sq (by linarith : 0 ≤ 1 + t), ← sqrt_mul (sq_nonneg _), mul_sum]
      refine sqrt_le_sqrt (sum_le_sum fun j _ => ?_)
      have w0 := optWeight_pos hn j
      have s0 : 0 ≤ α j ^ 2 + β j ^ 2 := by positivity
      have q0 : 0 < (N j : ℝ) / M := div_pos (by exact_mod_cast N0 j) M0
      have h1 := Nw j
      have h2 : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp
      rw [h2, one_div_mul_eq_div, div_le_iff₀ (by linarith)] at h1
      rw [mul_div_assoc', div_le_div_iff₀ q0 w0]
      have h3 : optWeight n j ≤ (1 + t) ^ 2 * ((N j : ℝ) / M) := by nlinarith [mul_pos q0 t0]
      nlinarith [mul_le_mul_of_nonneg_left h3 s0]
    unfold randomWidth at hc ⊢
    unfold randomValue at hc ⊢
    generalize √(∑ j, (α j ^ 2 + β j ^ 2) / optWeight n j) = R at *
    generalize √(∑ j, (α j ^ 2 + β j ^ 2) / ((N j : ℝ) / M)) = R' at *
    generalize n * freqA a b wm n ^ (1 - 1 / (n : ℝ)) * (2 ^ (n - 1) * freqC a b wm n * ε) ^ (1 / (n : ℝ)) = Q at *
    generalize 1 / cosh (n * h a b wm) ^ 2 = d at *
    have k1 := mul_le_mul_of_nonneg_left sq l0.le
    have k2 : 2 * (ε * R) ≤ Q * (1 + tol / 2) := by linarith
    have k3 := mul_le_mul_of_nonneg_left k2 t0.le
    have k4 : t * (Q * (1 + tol / 2)) = Q * (tol / 2) := by linear_combination Q / 2 * tt
    linarith

/-- **Corollary 8, designs, whole numbers.** For every `tol > 0` and all large `M`, every optimal choice of frequencies (in
increasing order), whole numbers of readings with sum `M` and rule has frequencies within `tol ε^{1/n}`, `ε = z ς / √M`, of
the pattern, and `N_j / M` within `tol` of the weights of Lemma 5. -/
theorem random_counts_design (ha : 0 < a) (hab : a < b) (hw : 0 < wm) (hM : wm < wM) {n : ℕ} (hn : 0 < n)
    {z ς : ℝ} (hz : 0 < z) (hς : 0 < ς) {tol : ℝ} (ht : 0 < tol) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ (ω : Fin n → ℝ) (N : Fin n → ℕ), Monotone ω → (∀ j, ω j ∈ Set.Icc wm wM) →
      (∀ j, 0 < N j) → ∑ j, N j = M → ∀ c α β e, IsFreqRule a b ω c α β e →
      (∀ (ω' : Fin n → ℝ) (N' : Fin n → ℕ), (∀ j, ω' j ∈ Set.Icc wm wM) → (∀ j, 0 < N' j) → ∑ j, N' j = M → ∀ c' α' β' e',
        IsFreqRule a b ω' c' α' β' e' → randomWidth α β (fun j => (N j : ℝ) / M) e (z * ς / √M) ≤
          randomWidth α' β' (fun j => (N' j : ℝ) / M) e' (z * ς / √M)) →
      ∀ j, |ω j - randomFreq a b wm n (z * ς / √M) j| < tol * (z * ς / √M) ^ (1 / (n : ℝ)) ∧ |(N j : ℝ) / M - optWeight n j| < tol := by
  obtain ⟨θ, θ0, ε₀, e0, D⟩ := random_errors_design ha hab hw hM hn ht
  obtain ⟨M₁, m1, V⟩ := random_counts_value ha hab hw hM hn hz hς θ0
  obtain ⟨M₂, m2, L⟩ := level_small (mul_pos hz hς) e0
  refine ⟨max M₁ M₂, lt_max_of_lt_left m1, fun M hMM ω N hm hω hN hs c α β e hr opt => ?_⟩
  obtain ⟨-, v2, N', n0, ns, c', α', β', e', v3, v4⟩ := V M ((le_max_left _ _).trans hMM)
  obtain ⟨l0, l1⟩ := L M ((le_max_right _ _).trans hMM)
  have M0 : (0 : ℝ) < M := by exact_mod_cast m1.trans_le ((le_max_left _ _).trans hMM)
  refine D _ l0 l1 ω _ hm hω (fun j => div_pos (by exact_mod_cast hN j) M0) ?_ c α β e hr (Or.inr ?_)
  · rw [← sum_div, div_eq_one_iff_eq M0.ne', ← hs]; push_cast; rfl
  · exact (mul_le_mul_of_nonneg_left (opt _ N' v2 n0 ns c' α' β' e' v3) zero_le_two).trans v4
end RheoOED
