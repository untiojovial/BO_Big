import RheoOED.PullBack
import RheoOED.SlitBlaschke
/-!
# Theorem 13 (ii): the optimal design
-/
open Real Finset
namespace RheoOED

theorem limGamma_mem {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    0 < limGamma a b w ∧ limGamma a b w ≤ 1 ∧ 0 < limM a b w := by
  obtain ⟨c, h, c0, ch, h1, -, -, eg, eM⟩ := band_slit ha hab hw
  have := slitG_mem c0 (ch.trans h1) ch h1
  have V := slitV_pos c0 (ch.trans h1)
  exact ⟨eg ▸ this.1, eg ▸ this.2, by rw [eM]; positivity⟩

/-- **Theorem 13 (ii).** `⌈M log (1/ε)⌉` frequencies above `w` reach `C ε^γ`, without any further
factor. -/
theorem design_limit {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      ∃ ω : Fin ⌈limM a b w * log (1 / ε)⌉₊ → ℝ, (∀ j, w ≤ ω j) ∧
        ∀ d ∈ ambiguitySet a b ω ε, d ≤ C * ε ^ limGamma a b w := by
  obtain ⟨γ0, γ1, M0⟩ := limGamma_mem ha hab hw
  obtain ⟨c, h, c0, ch, h1, pa, pb, eg, eM⟩ := band_slit ha hab hw
  have c1 := ch.trans h1
  have h0 := c0.trans ch
  obtain ⟨k0, k1, -, -⟩ := stp_spec c0 c1
  obtain ⟨kv, v1⟩ := mob_step_mem c0 c1 ch h1
  have gs := slitG_step c0 ch h1
  have Vs := slitV_step c0 c1
  have V0 := slitV_pos k0 k1
  rw [← gs] at eg
  rw [← Vs] at eM
  obtain ⟨C, C0, H⟩ := slit_blaschke k0 k1
  set k := stp c
  set v := mob k (h ^ 2)
  set V := slitV k
  rw [eg] at γ0 γ1 ⊢
  rw [eM]
  set g := slitG k v
  refine ⟨exp V * (C * (2 * C + 4)), by positivity, fun ε hε hε2 => ?_⟩
  set L := log (1 / ε) with hL
  have L0 : 0 < L := log_pos (by rw [lt_div_iff₀ hε]; linarith)
  set n := ⌈1 / V * L⌉₊ with hn
  have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have nl : L ≤ n * V := by
    have := Nat.le_ceil (1 / V * L)
    rw [← hn, div_mul_eq_mul_div, one_mul, div_le_iff₀ V0] at this; exact this
  have nu : n * V ≤ L + V := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 1 / V * L by positivity)).le
    rw [← hn] at this
    calc (n : ℝ) * V ≤ (1 / V * L + 1) * V := mul_le_mul_of_nonneg_right this V0.le
      _ = L + V := by field_simp
  obtain ⟨m, ρ, mn, hρ, S1, S2⟩ := H n n1
  obtain ⟨p, hp, ep⟩ := pulled c0 ch h1 ρ hρ
  have E0 : 0 < C * exp (-(n * V)) := by positivity
  obtain ⟨ω, h1', h2'⟩ := design_bound hp (b := b) ha hw E0 (m := m) (n := n)
    (by simp [mul_comm]) mn (fun r r1 r2 => by
      have q := halfTan_spec hw (ha.trans_le r1)
      have t1 := halfTan_mono hw ha r1
      have t2 := halfTan_mono hw (ha.trans_le r1) r2
      rw [pa] at t1; rw [pb] at t2
      obtain ⟨t, tc, te⟩ := band_point c0 ch h1 t1 t2 q.2.1
      rw [← te, ep t (tc.trans_lt c1)]
      exact S1 _ (mob_slit_mem c0 c1 tc))
  refine ⟨ω, h1', fun d hd => ?_⟩
  have key := h2' ε hε.le d hd
  have eB : ∏ i, p i = ∏ i, (v - ρ i) / (1 - ρ i * v) := by
    have := ep h (by rwa [abs_of_pos h0])
    rw [sub_self, zero_div] at this
    rw [← this]; simp [blR]
  have S2' := S2 v kv v1
  rw [← eB] at S2'
  have Bp : 0 < ∏ i, p i := prod_pos fun i _ => (hp i).1
  set B := ∏ i, p i
  have εp : 0 < ε ^ g := rpow_pos_of_pos hε g
  rcases le_or_lt d 0 with d0 | d0
  · exact d0.trans (by positivity)
  have eε : exp (-L) = ε := by rw [hL, one_div, log_inv, neg_neg, exp_log hε]
  have x1 : exp (-(n * V)) ≤ ε := by rw [← eε]; exact exp_le_exp.2 (by linarith)
  have x2 : exp (g * (n * V) - n * V) * d ≤ C * (2 * C + 4) * ε := by
    calc _ ≤ C * B * d := mul_le_mul_of_nonneg_right S2' d0.le
      _ = C * (B * d) := by ring
      _ ≤ C * (2 * (C * exp (-(n * V))) + 4 * ε) := mul_le_mul_of_nonneg_left key C0.le
      _ ≤ C * (2 * (C * ε) + 4 * ε) := by gcongr
      _ = _ := by ring
  have x3 : exp (n * V - g * (n * V)) * ε ≤ exp V * ε ^ g := by
    have : ε ^ g = exp (-(g * L)) := by
      rw [rpow_def_of_pos hε]; congr 1; rw [hL, one_div, log_inv]; ring
    rw [this, ← exp_add]
    conv_lhs => rw [← eε, ← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left nu (show 0 ≤ 1 - g by linarith)]
  calc d = exp (n * V - g * (n * V)) * (exp (g * (n * V) - n * V) * d) := by
        rw [← mul_assoc, ← exp_add, show n * V - g * (n * V) + (g * (n * V) - n * V) = 0 by ring,
          exp_zero, one_mul]
    _ ≤ exp (n * V - g * (n * V)) * (C * (2 * C + 4) * ε) := mul_le_mul_of_nonneg_left x2 (exp_pos _).le
    _ = C * (2 * C + 4) * (exp (n * V - g * (n * V)) * ε) := by ring
    _ ≤ C * (2 * C + 4) * (exp V * ε ^ g) := mul_le_mul_of_nonneg_left x3 (by positivity)
    _ = _ := by ring
end RheoOED
