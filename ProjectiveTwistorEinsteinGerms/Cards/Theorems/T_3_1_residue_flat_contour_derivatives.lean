module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Derivatives of flat contour fields under the integral: if `F` is holomorphic on the overlap
of the standard neighborhood `(δ, ρ)`, then on the ball `‖x‖ < δ/2`, for every order `r` and
directions `d`, the `r`-th derivative of `C⁺[F]_A` is
`(2πi)⁻¹ ∮ D^{r+4}_w F(xπ, ζ)(d₁π, …, d_rπ, e_{A₀}, …, e_{A₃}) dζ` and the `r`-th derivative of
`C⁻[F]_B` is `(2πi)⁻¹ ∮ π_{B₀} ⋯ π_{B₃} D^r_w F(xπ, ζ)(d₁π, …, d_rπ) dζ`, where `dπ` is the
incidence `d^{A0'} + d^{A1'} ζ` (the derivative of `x ↦ xπ` in the direction `d`). -/
def T_3_1_residue_flat_contour_derivatives : Prop :=
  ∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
    (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ (A : Fin 4 → Fin 2) (r : ℕ)
      (d : Fin r → ResidueFlatPoint),
      iteratedFDeriv ℂ r (fun y => residueFlatContourPlus F y A) x d =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (fun z : ℂ =>
          iteratedFDeriv ℂ (r + 4) (fun w : CechFiber => F (w, z)) (residueFlatIncidence x z)
            (Fin.append (fun k => residueFlatIncidence (d k) z)
              (fun i => Pi.single (A i) (1 : ℂ)))) 0 1) ∧
    (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ (B : Fin 4 → Fin 2) (r : ℕ)
      (d : Fin r → ResidueFlatPoint),
      iteratedFDeriv ℂ r (fun y => residueFlatContourMinus F y B) x d =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (fun z : ℂ =>
          (∏ i : Fin 4, residueNorthSpinor z (B i)) *
            iteratedFDeriv ℂ r (fun w : CechFiber => F (w, z)) (residueFlatIncidence x z)
              (fun k => residueFlatIncidence (d k) z)) 0 1)

end ProjectiveTwistorEinsteinGerms.Cards
