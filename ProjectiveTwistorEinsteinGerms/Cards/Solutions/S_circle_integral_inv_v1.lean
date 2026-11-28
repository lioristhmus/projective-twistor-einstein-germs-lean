module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_inv
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The zpow identity behind the inversion. -/
theorem S_circle_integral_inv_v1.pow (u : ℂ) (hu : u ≠ 0) (e : ℤ) :
    u⁻¹ * u⁻¹ ^ (-e - 2) = u * u ^ e := by
  have h1 : u * u ^ e = u ^ (1 + e) := by rw [zpow_add₀ hu, zpow_one]
  rw [h1, inv_zpow', ← zpow_neg_one, ← zpow_add₀ hu]
  congr 1
  ring

theorem S_circle_integral_inv_v1 : T_circle_integral_inv := by
  unfold T_circle_integral_inv
  intro g e
  let ψ : ℝ → ℂ := fun θ =>
    circleMap 0 1 θ * Complex.I * (circleMap 0 1 θ ^ (-e - 2) * g (circleMap 0 1 θ))
  have hper : Function.Periodic ψ (2 * Real.pi) := fun θ => by
    simp only [ψ, periodic_circleMap 0 1 θ]
  have hinv : ∀ θ : ℝ, (circleMap 0 1 θ)⁻¹ = circleMap 0 1 (-θ) := by
    intro θ
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg]
  have pt : ∀ θ : ℝ, circleMap 0 1 θ * Complex.I * (circleMap 0 1 θ ^ e * g (circleMap 0 1 θ)⁻¹)
      = ψ (-θ) := by
    intro θ
    have hu : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    have hp := S_circle_integral_inv_v1.pow (circleMap 0 1 θ) hu e
    simp only [ψ, ← hinv]
    calc circleMap 0 1 θ * Complex.I * (circleMap 0 1 θ ^ e * g (circleMap 0 1 θ)⁻¹)
        = (circleMap 0 1 θ * circleMap 0 1 θ ^ e) * Complex.I * g (circleMap 0 1 θ)⁻¹ := by ring
      _ = ((circleMap 0 1 θ)⁻¹ * (circleMap 0 1 θ)⁻¹ ^ (-e - 2)) * Complex.I *
            g (circleMap 0 1 θ)⁻¹ := by rw [← hp]
      _ = _ := by ring
  have lhs : circleIntegral (fun z => z ^ e * g z⁻¹) 0 1 =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ψ (-θ) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
    exact intervalIntegral.integral_congr (fun θ _ => pt θ)
  have rhs : circleIntegral (fun ξ => ξ ^ (-e - 2) * g ξ) 0 1 =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ψ θ := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, ψ]
  have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_add_cancel, zero_add] at hshift
  rw [lhs, rhs, intervalIntegral.integral_comp_neg ψ, neg_zero, hshift]

end ProjectiveTwistorEinsteinGerms.Cards
