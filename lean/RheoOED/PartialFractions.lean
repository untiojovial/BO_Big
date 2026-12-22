import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
open Polynomial Finset
namespace RheoOED

theorem dvd_prod_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ℝ[X]) (c : ι → ℝ) :
    g ∣ ∏ j ∈ s, (g + C (c j)) - C (∏ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    obtain ⟨q, hq⟩ := ih
    refine ⟨∏ j ∈ s, (g + C (c j)) + C (c i) * q, ?_⟩
    rw [C_mul]
    linear_combination C (c i) * hq

/-- Real partial fractions with the poles `± i ω_j`. -/
theorem partial_fractions {ι : Type*} [DecidableEq ι] (s : Finset ι) (ω : ι → ℝ)
    (hω : ∀ j ∈ s, 0 < ω j) (inj : Set.InjOn ω s) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * s.card) :
    ∃ (c : ℝ) (α β : ι → ℝ), ∀ r : ℝ, p.eval r / ∏ j ∈ s, (r ^ 2 + ω j ^ 2) =
      c + ∑ j ∈ s, (α j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) + β j * (ω j * r / (r ^ 2 + ω j ^ 2))) := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨p.coeff 0, 0, 0, fun r => ?_⟩
    have : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero (by simpa using hp)
    rw [this]; simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 < ω j := fun j hj => hω j (mem_insert_of_mem hj)
    have hiω : 0 < ω i := hω i (mem_insert_self _ _)
    have injs : Set.InjOn ω s := inj.mono (by simp)
    set g : ℝ[X] := X ^ 2 + C (ω i ^ 2) with hg
    set Q : ℝ[X] := ∏ j ∈ s, (X ^ 2 + C (ω j ^ 2)) with hQ
    set K : ℝ := ∏ j ∈ s, (ω j ^ 2 - ω i ^ 2) with hK
    have gd : g.natDegree = 2 := by rw [hg]; compute_degree!
    have gm : g.Monic := by rw [hg]; monicity!
    have Qd : Q.natDegree ≤ 2 * s.card := by
      rw [hQ]
      refine (natDegree_prod_le _ _).trans ?_
      calc _ ≤ ∑ _j ∈ s, 2 := sum_le_sum fun j _ => by compute_degree!
        _ = _ := by simp [mul_comm]
    have K0 : K ≠ 0 := by
      rw [hK, prod_ne_zero_iff]
      intro j hj h
      have h1 : ω j = ω i :=
        (pow_left_inj₀ (hs j hj).le hiω.le two_ne_zero).mp (by linarith)
      exact hi (inj (by simp [hj]) (by simp) h1 ▸ hj)
    have QK : g ∣ Q - C K := by
      have := dvd_prod_sub s g (fun j => ω j ^ 2 - ω i ^ 2)
      convert this using 2
      refine prod_congr rfl fun j _ => ?_
      rw [hg, C_sub]; ring
    set l : ℝ[X] := C K⁻¹ * (p %ₘ g) with hl
    have ld : l.natDegree ≤ 1 := by
      have h1 : (p %ₘ g).natDegree < g.natDegree :=
        natDegree_modByMonic_lt p gm (fun h => by rw [h] at gd; simp at gd)
      calc l.natDegree ≤ (p %ₘ g).natDegree := natDegree_C_mul_le _ _
        _ ≤ 1 := by omega
    have dv : g ∣ p - l * Q := by
      obtain ⟨q, hq⟩ := QK
      refine ⟨p /ₘ g - l * q, ?_⟩
      have e := modByMonic_add_div p gm
      have e2 : l * C K = p %ₘ g := by
        rw [hl, mul_right_comm, ← C_mul, inv_mul_cancel₀ K0, C_1, one_mul]
      linear_combination -e - l * hq - e2
    obtain ⟨p', hp'⟩ := dv
    have p'd : p'.natDegree ≤ 2 * s.card := by
      by_cases z : p' = 0
      · simp [z]
      have h1 : (g * p').natDegree = 2 + p'.natDegree := by
        rw [natDegree_mul gm.ne_zero z, gd]
      have h2 : (p - l * Q).natDegree ≤ 2 * s.card + 2 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [card_insert_of_notMem hi] at hp; omega
        · exact natDegree_mul_le.trans (by omega)
      rw [hp', h1] at h2; omega
    obtain ⟨c, α, β, h⟩ := ih hs injs p' p'd
    refine ⟨c, Function.update α i (l.coeff 0 / ω i ^ 2), Function.update β i (l.coeff 1 / ω i),
      fun r => ?_⟩
    rw [prod_insert hi, sum_insert hi]
    have e1 : ∑ j ∈ s, (Function.update α i (l.coeff 0 / ω i ^ 2) j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) +
        Function.update β i (l.coeff 1 / ω i) j * (ω j * r / (r ^ 2 + ω j ^ 2))) =
        ∑ j ∈ s, (α j * (ω j ^ 2 / (r ^ 2 + ω j ^ 2)) + β j * (ω j * r / (r ^ 2 + ω j ^ 2))) := by
      refine sum_congr rfl fun j hj => ?_
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update_of_ne this]
    rw [e1, Function.update_self, Function.update_self]
    have Qr : Q.eval r = ∏ j ∈ s, (r ^ 2 + ω j ^ 2) := by simp [hQ, eval_prod]
    have Q0 : 0 < ∏ j ∈ s, (r ^ 2 + ω j ^ 2) :=
      prod_pos fun j hj => by have := hs j hj; positivity
    have g0 : 0 < r ^ 2 + ω i ^ 2 := by positivity
    have lr : l.eval r = l.coeff 0 + l.coeff 1 * r := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one ld]
      simp; ring
    have pr : p.eval r = (r ^ 2 + ω i ^ 2) * p'.eval r + l.eval r * ∏ j ∈ s, (r ^ 2 + ω j ^ 2) := by
      have := congrArg (eval r) hp'
      simp only [eval_sub, eval_mul, Qr] at this
      rw [show g.eval r = r ^ 2 + ω i ^ 2 by simp [hg]] at this
      linarith
    have := h r
    rw [pr, lr]
    have e3 : ((r ^ 2 + ω i ^ 2) * p'.eval r + (l.coeff 0 + l.coeff 1 * r) * ∏ j ∈ s, (r ^ 2 + ω j ^ 2)) /
        ((r ^ 2 + ω i ^ 2) * ∏ j ∈ s, (r ^ 2 + ω j ^ 2)) =
        p'.eval r / ∏ j ∈ s, (r ^ 2 + ω j ^ 2) + (l.coeff 0 + l.coeff 1 * r) / (r ^ 2 + ω i ^ 2) := by
      field_simp
      ring
    rw [e3, this]
    field_simp
    ring
end RheoOED
