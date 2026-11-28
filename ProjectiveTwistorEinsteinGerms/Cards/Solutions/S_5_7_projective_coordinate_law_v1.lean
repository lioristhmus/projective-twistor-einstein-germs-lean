module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_projective_coordinate_law
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_7_projective_coordinate_law_v1 : T_5_7_projective_coordinate_law := by
  intro R _ T c hc
  have hunit : IsUnit T.det := hc ▸ c.isUnit
  have huc : hunit.unit = c := Units.ext (hunit.unit_spec.trans hc)
  have hrow (x y : R) : Matrix.vecMul ![x, y] T⁻¹ =
      ![(↑c⁻¹ : R) * (T 1 1 * x - T 1 0 * y), (↑c⁻¹ : R) * (T 0 0 * y - T 0 1 * x)] := by
    rw [T.nonsing_inv_apply hunit, huc, Matrix.adjugate_fin_two]
    funext k
    fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have hrep (x y t : R) : p57SameRay ![x, y] ![1, t] ↔ IsUnit x ∧ y = x * t := by
    constructor
    · rintro ⟨u, hu⟩
      have h0 : x = (u : R) := by simpa using congrFun hu 0
      have h1 : y = (u : R) * t := by simpa using congrFun hu 1
      exact ⟨h0 ▸ u.isUnit, h1.trans (congrArg (· * t) h0.symm)⟩
    · rintro ⟨⟨u, hu⟩, hy⟩
      refine ⟨u, ?_⟩
      funext k
      fin_cases k <;> simp [hu, hy]
  have hinfr (x y : R) : p57SameRay ![x, y] ![0, 1] ↔ x = 0 ∧ IsUnit y := by
    constructor
    · rintro ⟨u, hu⟩
      have h0 : x = 0 := by simpa using congrFun hu 0
      have h1 : y = (u : R) := by simpa using congrFun hu 1
      exact ⟨h0, h1 ▸ u.isUnit⟩
    · rintro ⟨hx, ⟨u, hu⟩⟩
      refine ⟨u, ?_⟩
      funext k
      fin_cases k <;> simp [hu, hx]
  have hpoint (t s : R) (d : Rˣ) (hd : (d : R) = T 1 1 - T 1 0 * t) :
      p57ProjectiveChart T t s ↔ s = (↑d⁻¹ : R) * (T 0 0 * t - T 0 1) := by
    rw [p57ProjectiveChart, hrow, hrep]
    simp only [mul_one, ← hd]
    constructor
    · rintro ⟨_, hy⟩
      have hm : T 0 0 * t - T 0 1 = (d : R) * s :=
        (c⁻¹).isUnit.mul_left_cancel (hy.trans (mul_assoc _ _ _))
      rw [hm, d.inv_mul_cancel_left]
    · intro he
      refine ⟨(c⁻¹).isUnit.mul d.isUnit, ?_⟩
      rw [mul_assoc, he, d.mul_inv_cancel_left]
  have hdiag (hz : T 1 0 = 0) : T 0 0 * T 1 1 = (c : R) := by
    simpa only [Matrix.det_fin_two, hz, mul_zero, sub_zero] using hc
  have hinf : p57PreservesInfinity T ↔ T 1 0 = 0 := by
    rw [p57PreservesInfinity, hrow, hinfr]
    simp only [mul_zero, mul_one, zero_sub, sub_zero]
    constructor
    · rintro ⟨hz, _⟩
      have hneg : -(T 1 0) = 0 := (c⁻¹).isUnit.mul_left_cancel (by simpa only [mul_zero] using hz)
      exact neg_eq_zero.mp hneg
    · intro hz
      have hd : IsUnit (T 0 0 * T 1 1) := hdiag hz ▸ c.isUnit
      exact ⟨by simp [hz], (c⁻¹).isUnit.mul (isUnit_of_mul_isUnit_left hd)⟩
  have hslope (hfix : p57PreservesInfinity T) (t s : R) : p57ProjectiveChart T t s ↔
      s = (T 0 0 ^ 2 * (↑c⁻¹ : R)) * t - T 0 0 * T 0 1 * (↑c⁻¹ : R) := by
    have hz := hinf.mp hfix
    have had := hdiag hz
    have hd : IsUnit (T 0 0 * T 1 1) := had ▸ c.isUnit
    obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right hd
    have hui : (↑u⁻¹ : R) = T 0 0 * (↑c⁻¹ : R) := by
      apply u.isUnit.mul_left_cancel
      rw [u.mul_inv, ← mul_assoc, mul_comm (u : R), hu, had, c.mul_inv]
    have heq : (T 0 0 * (↑c⁻¹ : R)) * (T 0 0 * t - T 0 1) =
        (T 0 0 ^ 2 * (↑c⁻¹ : R)) * t - T 0 0 * T 0 1 * (↑c⁻¹ : R) := by ring
    rw [hpoint t s u (by simpa [hz] using hu), hui, heq]
  refine ⟨hrow, hpoint, hinf, hslope, ?_⟩
  rintro hfix ⟨a, ha⟩
  have h0 := (hslope hfix 0 _).mp (ha 0)
  have h1 := (hslope hfix 1 _).mp (ha 1)
  have hlin : (↑c⁻¹ : R) = T 0 0 ^ 2 * (↑c⁻¹ : R) := by linear_combination h1 - h0
  exact (c⁻¹).isUnit.mul_right_cancel (by simpa only [one_mul] using hlin.symm)

end ProjectiveTwistorEinsteinGerms.Cards
