import RheoOED.LowerPair
import RheoOED.GammaMono
import RheoOED.Count
/-!
# Theorem 14 (i), lower half
-/
open Real Finset
namespace RheoOED

theorem pick {A B V γ : ℝ} (A0 : 0 < A) (B0 : 0 < B) (V0 : 0 < V) (g0 : 0 < γ) (g1 : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∃ n : ℕ, B * exp (-(n * V)) ≤ 2 * ε ∧
      c * ε ^ γ ≤ A * exp (-(γ * (n * V))) - B * exp (-(n * V)) := by
  have g2 : 0 < 1 - γ := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = |log (A / (2 * B))| / (1 - γ) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = |log (2 / B)| := ⟨_, rfl⟩
  have k1 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have k2 : 0 ≤ K₂ := by rw [hK₂]; positivity
  refine ⟨A / 2 * exp (-(γ * (K₁ + K₂ + V))), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / ε) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have eε : exp (-L) = ε := by rw [hL, one_div, log_inv, neg_neg, exp_log hε]
  have eγ : ε ^ γ = exp (-(γ * L)) := by
    rw [rpow_def_of_pos hε, hL, one_div, log_inv]; congr 1; ring
  refine ⟨⌈(L + (K₁ + K₂)) / V⌉₊, ?_⟩
  have n1 := Nat.le_ceil ((L + (K₁ + K₂)) / V)
  have n2 := (Nat.ceil_lt_add_one (show 0 ≤ (L + (K₁ + K₂)) / V by positivity)).le
  generalize (⌈(L + (K₁ + K₂)) / V⌉₊ : ℝ) = n at *
  rw [div_le_iff₀ V0] at n1
  have n3 : n * V ≤ L + (K₁ + K₂) + V := by
    calc n * V ≤ ((L + (K₁ + K₂)) / V + 1) * V := mul_le_mul_of_nonneg_right n2 V0.le
      _ = _ := by field_simp
  have b1 : B * exp (-(n * V)) ≤ 2 * ε := by
    have : exp (-K₂) ≤ 2 / B := by
      rw [← exp_log (show 0 < 2 / B by positivity)]
      exact exp_le_exp.2 (by rw [hK₂]; exact neg_abs_le _)
    calc B * exp (-(n * V)) ≤ B * (ε * exp (-K₂)) := by
          rw [← eε, ← exp_add]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) B0.le
      _ ≤ B * (ε * (2 / B)) := by gcongr
      _ = 2 * ε := by field_simp; ring
  refine ⟨b1, ?_⟩
  have b2 : B * exp (-(n * V)) ≤ A / 2 * exp (-(γ * (n * V))) := by
    have : exp (-((1 - γ) * (n * V))) ≤ A / (2 * B) := by
      rw [← exp_log (show 0 < A / (2 * B) by positivity)]
      refine exp_le_exp.2 ?_
      have e : (1 - γ) * K₁ = |log (A / (2 * B))| := by rw [hK₁]; field_simp
      have := mul_le_mul_of_nonneg_left (show K₁ ≤ n * V by linarith) g2.le
      linarith [neg_abs_le (log (A / (2 * B)))]
    have e : exp (-(n * V)) = exp (-((1 - γ) * (n * V))) * exp (-(γ * (n * V))) := by
      rw [← exp_add]; congr 1; ring
    calc _ = B * exp (-((1 - γ) * (n * V))) * exp (-(γ * (n * V))) := by rw [e]; ring
      _ ≤ B * (A / (2 * B)) * exp (-(γ * (n * V))) := by gcongr
      _ = _ := by field_simp; ring
  have b3 : exp (-(γ * (K₁ + K₂ + V))) * ε ^ γ ≤ exp (-(γ * (n * V))) := by
    rw [eγ, ← exp_add]; refine exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left n3 g0.le]
  have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ A / 2 by positivity)
  linarith

theorem Delta_lower {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ε ≤ 1 → c * ε ^ limGamma a b w ≤ Delta a b (Set.Ici w) ε := by
  obtain ⟨g0, g1⟩ := limGamma_lt ha hab hw
  obtain ⟨c, h, c0, ch, h1, pa, pb, eg, -⟩ := band_slit ha hab hw
  have c1 := ch.trans h1
  obtain ⟨c₂, C₃, p2, p3, P⟩ := lower_pair ha hab hw c0 ch h1 pa pb
  obtain ⟨C, C0, S1, S2⟩ := modulus_sum c0 c1
  have V0 := slitV_pos c0 c1
  rw [eg] at g0 g1 ⊢
  obtain ⟨k, k0, H⟩ := pick (A := c₂ * exp (-C)) (B := C₃ * exp C) (by positivity) (by positivity) V0 g0 g1
  refine ⟨k, k0, fun ε hε hε1 => ?_⟩
  obtain ⟨n, n1, n2⟩ := H ε hε hε1
  have hs : ∑ i ∈ n.bitIndices.toFinset, 2 ^ i = n := Finset.twoPowSum_toFinset_bitIndices n
  have T1 := S1 n.bitIndices.toFinset
  have T2 := S2 h ch h1 n.bitIndices.toFinset
  obtain ⟨μ, ν, mμ, mν, d1, d2⟩ := P n.bitIndices.toFinset
  rw [hs] at T1 T2
  generalize ∑ i ∈ n.bitIndices.toFinset, slitA (slitSeq c i) 1 = X at *
  generalize ∑ i ∈ n.bitIndices.toFinset, slitA (slitSeq c i) (posSeq c h i) = Y at *
  have x1 : C₃ * exp (-X) ≤ C₃ * exp C * exp (-(n * slitV c)) := by
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 T1).1])) p3.le
  have x2 : c₂ * exp (-C) * exp (-(slitG c h * (n * slitV c))) ≤ c₂ * exp (-Y) := by
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 T2).2])) p2.le
  refine le_trans ?_ (le_Delta (d := permanent μ - permanent ν)
    ⟨μ, ν, mμ, mν, fun x hx => ⟨((d2 x hx).1.trans x1).trans n1, ((d2 x hx).2.trans x1).trans n1⟩, rfl⟩)
  linarith
end RheoOED
