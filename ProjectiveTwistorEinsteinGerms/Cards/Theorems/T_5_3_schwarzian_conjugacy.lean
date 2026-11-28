module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A symmetric regular graph and a local invertible solution of the normalization
ODE give the Schwarzian as the transpose of the conjugated Jacobi curvature.
The ODE is imposed on a neighborhood so it can be differentiated. -/
def T_5_3_schwarzian_conjugacy : Prop :=
  ∀ (S Y : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ),
    AnalyticAt ℂ S u → AnalyticAt ℂ Y u → (Matrix.of (Y u)).det ≠ 0 →
    (∀ᶠ t in 𝓝 u, (Matrix.of (S t)).transpose = Matrix.of (S t) ∧
      (matDeriv 1 S t).det ≠ 0 ∧
      matDeriv 1 Y t = (-(1/2) : ℂ) •
         ((Matrix.of (Y t) * matDeriv 2 S t) * (matDeriv 1 S t)⁻¹)) →
    let U := Matrix.of (Y u)
    let R := -(matDeriv 2 Y u) * U⁻¹
    matrixSchwarzian S u = (U⁻¹ * R * U).transpose ∧
    opticalPotential S u = (1/2 : ℂ) * R.trace

end ProjectiveTwistorEinsteinGerms.Cards
