import RheoOED.Phase
/-!
# The extremal function when all frequencies merge

With `L = lin a b w`, the function `T_n(2L²/(x²+w²) - 1)` is `cos (2n ph)` on `[a,b]` and `cosh (2n h)` at `0`.
-/
open Polynomial Real
namespace RheoOED

variable {a b w : ℝ}

/-- The homogeneous Chebyshev polynomials. -/
theorem hom_cheb (U V : ℝ[X]) (dU : U.natDegree ≤ 2) (dV : V.natDegree ≤ 2) (n : ℕ) : ∃ H : ℝ[X], H.natDegree ≤ 2 * (n + 1) ∧
    (∀ x t : ℝ, V.eval x ≠ 0 → U.eval x / V.eval x = t →
      H.eval x / V.eval x ^ (n + 1) = (Chebyshev.T ℝ (n + 1 : ℕ)).eval t) ∧
    ∀ z : ℂ, (V.map Complex.ofRealHom).eval z = 0 →
      (H.map Complex.ofRealHom).eval z = 2 ^ n * (U.map Complex.ofRealHom).eval z ^ (n + 1) := by
  have key : ∀ n : ℕ, ∃ H H' : ℝ[X], H.natDegree ≤ 2 * (n + 1) ∧ H'.natDegree ≤ 2 * n ∧
    (∀ x t : ℝ, V.eval x ≠ 0 → U.eval x / V.eval x = t →
      H.eval x / V.eval x ^ (n + 1) = (Chebyshev.T ℝ (n + 1 : ℕ)).eval t ∧
      H'.eval x / V.eval x ^ n = (Chebyshev.T ℝ n).eval t) ∧
    ∀ z : ℂ, (V.map Complex.ofRealHom).eval z = 0 →
      (H.map Complex.ofRealHom).eval z = 2 ^ n * (U.map Complex.ofRealHom).eval z ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨U, 1, by omega, by simp, fun x t hv ht => ⟨by simpa using ht, by simp⟩, fun z _ => by simp⟩
    | succ n ih =>
      obtain ⟨H, H', d, d', e, z0⟩ := ih
      refine ⟨2 * U * H - V ^ 2 * H', H, ?_, d, fun x t hv ht => ⟨?_, (e x t hv ht).1⟩, fun z hz => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · have : (2 * U * H : ℝ[X]) = C 2 * (U * H) := by rw [mul_assoc]; rfl
          rw [this]
          exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
        · refine natDegree_mul_le.trans ?_
          have := natDegree_pow_le (p := V) (n := 2)
          omega
      · obtain ⟨e1, e2⟩ := e x t hv ht
        have r : Chebyshev.T ℝ ((n + 1 + 1 : ℕ) : ℤ) = 2 * X * Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (n : ℤ) := by
          have := Chebyshev.T_add_two ℝ (n : ℤ)
          push_cast at this ⊢; rw [← this]; congr 1
        rw [r]
        simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
        rw [← e1, ← e2, ← ht]; field_simp; ring
      · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, eval_sub, eval_mul, eval_pow, hz, z0 z hz,
          Polynomial.map_ofNat, eval_ofNat]
        ring
  obtain ⟨H, H', d, -, e, z⟩ := key n
  exact ⟨H, d, fun x t hv ht => (e x t hv ht).1, z⟩

/-- The square of the linear form at `-iw`. -/
noncomputable def quadConst (a b w : ℝ) : ℂ :=
  4 * ((√(a ^ 2 + w ^ 2) * √(b ^ 2 + w ^ 2) + a * b + w ^ 2 : ℝ) : ℂ) * (a + Complex.I * w) * (b + Complex.I * w) / (b - a) ^ 2

theorem merged_poly (ha : 0 < a) (hab : a < b) (hw : 0 < w) (n : ℕ) : ∃ q : ℝ[X], q.natDegree ≤ 2 * (n + 1) ∧
    (∀ x, a ≤ x → x ≤ b → q.eval x / (x ^ 2 + w ^ 2) ^ (n + 1) = cos ((n + 1) * (2 * ph a b w x))) ∧
    q.eval 0 / ((0 : ℝ) ^ 2 + w ^ 2) ^ (n + 1) = cosh ((n + 1) * (2 * h a b w)) ∧
    (q.map Complex.ofRealHom).eval (-(Complex.I * w)) = 2 ^ n * quadConst a b w ^ (n + 1) := by
  have hb := ha.trans hab
  have ba : b - a ≠ 0 := by linarith
  obtain ⟨X₁, hX⟩ : ∃ t, t = √(a ^ 2 + w ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y₁, hY⟩ : ∃ t, t = √(b ^ 2 + w ^ 2) := ⟨_, rfl⟩
  have X2 : X₁ ^ 2 = a ^ 2 + w ^ 2 := by rw [hX]; exact sq_sqrt (by positivity)
  have Y2 : Y₁ ^ 2 = b ^ 2 + w ^ 2 := by rw [hY]; exact sq_sqrt (by positivity)
  let L : ℝ[X] := C ((X₁ * b + Y₁ * a) / (b - a)) - C ((X₁ + Y₁) / (b - a)) * X
  have Le : ∀ r, L.eval r = lin a b w r := fun r => by simp [L, lin, hX, hY]; ring
  have dL : L.natDegree ≤ 1 := by simp only [L]; compute_degree
  have ve : ∀ x : ℝ, (X ^ 2 + C (w ^ 2) : ℝ[X]).eval x = x ^ 2 + w ^ 2 := fun x => by simp
  have vp : ∀ x : ℝ, 0 < x ^ 2 + w ^ 2 := fun x => by positivity
  have dV : (X ^ 2 + C (w ^ 2) : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have dU : (C 2 * L ^ 2 - (X ^ 2 + C (w ^ 2)) : ℝ[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) dV)
  obtain ⟨H, d, e, z⟩ := hom_cheb _ _ dU dV n
  have ue : ∀ x, (C 2 * L ^ 2 - (X ^ 2 + C (w ^ 2)) : ℝ[X]).eval x = 2 * lin a b w x ^ 2 - (x ^ 2 + w ^ 2) := fun x => by
    rw [eval_sub, ve, eval_mul, eval_C, eval_pow, Le]
  refine ⟨H, d, fun x h1 h2 => ?_, ?_, ?_⟩
  · have := e x (cos (2 * ph a b w x)) (by rw [ve]; exact (vp x).ne') (by
      rw [ve, ue, cos_two_mul, ← (ph_cos ha hab hw h1 h2).1, mul_pow, sq_sqrt (vp x).le]
      have := (vp x).ne'; field_simp; ring)
    rw [ve, Chebyshev.T_real_cos] at this
    rw [this]; push_cast; ring_nf
  · have := e 0 (cosh (2 * h a b w)) (by rw [ve]; exact (vp 0).ne') (by
      rw [ve, ue, cosh_two_mul, lin_zero ha hab hw, sinh_sq]; field_simp; ring)
    rw [ve, Chebyshev.T_real_cosh] at this
    rw [this]; push_cast; ring_nf
  · have zz : (-(Complex.I * w)) ^ 2 + (w : ℂ) ^ 2 = 0 := by linear_combination ((w : ℂ) ^ 2) * Complex.I_sq
    have := z (-(Complex.I * w)) (by simpa using zz)
    rw [this]; congr 2
    have X2C : (X₁ : ℂ) ^ 2 = a ^ 2 + w ^ 2 := by exact_mod_cast X2
    have Y2C : (Y₁ : ℂ) ^ 2 = b ^ 2 + w ^ 2 := by exact_mod_cast Y2
    have baC : (b : ℂ) - a ≠ 0 := by exact_mod_cast ba
    simp only [L, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Complex.ofRealHom_eq_coe, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    rw [quadConst, ← hX, ← hY]
    push_cast
    rw [zz, sub_zero, eq_div_iff (pow_ne_zero 2 baC)]
    have key : ((X₁ : ℂ) * (b + Complex.I * w) + Y₁ * (a + Complex.I * w)) ^ 2 =
        2 * (X₁ * Y₁ + a * b + w ^ 2) * (a + Complex.I * w) * (b + Complex.I * w) := by
      linear_combination (b + Complex.I * w) ^ 2 * X2C + (a + Complex.I * w) ^ 2 * Y2C +
        (w : ℂ) ^ 2 * (b - a) ^ 2 * Complex.I_sq
    field_simp
    linear_combination 2 * key

/-- The phase is injective on the band. -/
theorem ph_injOn (ha : 0 < a) (hab : a < b) (hw : 0 < w) : Set.InjOn (ph a b w) (Set.Icc a b) := by
  have key : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x < y → ph a b w x ≠ ph a b w y := by
    intro x hx y hy hxy e
    have c1 := (ph_cos ha hab hw hx.1 hx.2).1
    have c2 := (ph_cos ha hab hw hy.1 hy.2).1
    rw [e] at c1
    have x0 := ha.trans_le hx.1
    have ba : 0 < b - a := by linarith
    have p2 := sq_sqrt (show 0 ≤ x ^ 2 + w ^ 2 by positivity)
    have q2 := sq_sqrt (show 0 ≤ y ^ 2 + w ^ 2 by positivity)
    have p0 : 0 < √(x ^ 2 + w ^ 2) := by positivity
    have pq : √(x ^ 2 + w ^ 2) < √(y ^ 2 + w ^ 2) := sqrt_lt_sqrt (by positivity) (by nlinarith)
    have X0 : 0 < √(a ^ 2 + w ^ 2) := by positivity
    have Y0 : 0 < √(b ^ 2 + w ^ 2) := by positivity
    have cr : lin a b w x * √(y ^ 2 + w ^ 2) = lin a b w y * √(x ^ 2 + w ^ 2) := by rw [← c1, ← c2]; ring
    generalize √(x ^ 2 + w ^ 2) = p at *
    generalize √(y ^ 2 + w ^ 2) = q at *
    unfold lin at cr
    generalize √(a ^ 2 + w ^ 2) = X₁ at *
    generalize √(b ^ 2 + w ^ 2) = Y₁ at *
    field_simp at cr
    have s : x * q < y * p := by
      refine (sq_lt_sq₀ (by have := p0.trans pq; positivity) (by have := x0.trans hxy; positivity)).1 ?_
      rw [mul_pow, mul_pow, p2, q2]
      have : 0 < w ^ 2 * (y ^ 2 - x ^ 2) := mul_pos (by positivity) (by nlinarith)
      nlinarith
    have f1 : 0 < (X₁ * b + Y₁ * a) * (q - p) := mul_pos (by have := ha.trans hab; positivity) (by linarith)
    have f2 : 0 < (X₁ + Y₁) * (y * p - x * q) := mul_pos (by positivity) (by linarith)
    nlinarith
  intro x hx y hy e
  rcases lt_trichotomy x y with l | l | l
  · exact absurd e (key x hx y hy l)
  · exact l
  · exact absurd e.symm (key y hy x hx l)
end RheoOED
