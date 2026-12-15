module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_coeff_unique
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A polynomial of degree `< M` vanishing at every real point of `(0, R)` has zero
coefficients. -/
theorem S_p1p1_cech_H0_coeff_unique_v1.poly1 (M : ℕ) (c : ℕ → ℂ) (R : ℝ) (hR : 0 < R)
    (h : ∀ t : ℝ, 0 < t → t < R → ∑ m ∈ Finset.range M, c m * (t : ℂ) ^ m = 0) :
    ∀ m < M, c m = 0 := by
  let P : Polynomial ℂ := ∑ m ∈ Finset.range M, Polynomial.C (c m) * Polynomial.X ^ m
  have hev : ∀ x : ℂ, P.eval x = ∑ m ∈ Finset.range M, c m * x ^ m := by
    intro x
    simp [P, Polynomial.eval_finsetSum]
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : (Complex.ofReal '' Set.Ioo 0 R).Infinite :=
      Set.Infinite.image Complex.ofReal_injective.injOn (Set.Ioo_infinite hR)
    refine hinf.mono ?_
    rintro x ⟨t, ⟨ht0, htR⟩, rfl⟩
    show P.IsRoot (t : ℂ)
    rw [Polynomial.IsRoot.def, hev]
    exact h t ht0 htR
  intro m hm
  have hc : P.coeff m = c m := by
    simp [P, Polynomial.finsetSum_coeff, hm]
  rw [← hc, hP, Polynomial.coeff_zero]

theorem S_p1p1_cech_H0_coeff_unique_v1 : T_p1p1_cech_H0_coeff_unique := by
  unfold T_p1p1_cech_H0_coeff_unique
  intro a b R C hR h m n hm hn
  have hnorm : ∀ t : ℝ, 0 < t → t < R → ‖(t : ℂ)‖ < R := by
    intro t ht0 htR
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htR
  -- for a fixed real `y`, the polynomial in `x`
  have hx : ∀ y : ℝ, 0 < y → y < R → ∀ m' < (a + 1).toNat,
      ∑ n' ∈ Finset.range (b + 1).toNat, C m' n' * (y : ℂ) ^ n' = 0 := by
    intro y hy0 hyR
    refine S_p1p1_cech_H0_coeff_unique_v1.poly1 (a + 1).toNat
      (fun m' => ∑ n' ∈ Finset.range (b + 1).toNat, C m' n' * (y : ℂ) ^ n') R hR ?_
    intro x hx0 hxR
    have hmem : ((x : ℂ), (y : ℂ)) ∈ p1p1ChartDomain R := by
      show (‖(x : ℂ)‖ < R ∧ (False → R⁻¹ < ‖(x : ℂ)‖)) ∧
        (‖(y : ℂ)‖ < R ∧ (False → R⁻¹ < ‖(y : ℂ)‖))
      exact ⟨⟨hnorm x hx0 hxR, fun hf => hf.elim⟩, ⟨hnorm y hy0 hyR, fun hf => hf.elim⟩⟩
    have h0 := h _ hmem
    have h0' : (∑ m' ∈ Finset.range (a + 1).toNat, ∑ n' ∈ Finset.range (b + 1).toNat,
        C m' n' * (x : ℂ) ^ m' * (y : ℂ) ^ n') = 0 := h0
    refine Eq.trans ?_ h0'
    refine Finset.sum_congr rfl (fun m' _ => ?_)
    show (∑ n' ∈ Finset.range (b + 1).toNat, C m' n' * (y : ℂ) ^ n') * (x : ℂ) ^ m' = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n' _ => ?_)
    ring
  exact S_p1p1_cech_H0_coeff_unique_v1.poly1 (b + 1).toNat (fun n' => C m n') R hR
    (fun y hy0 hyR => hx y hy0 hyR m hm) n hn

end ProjectiveTwistorEinsteinGerms.Cards
