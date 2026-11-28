module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On an invertible Jacobi chart, the graph of the symplectically normalized
solution matrices is symmetric and regular. Its actual D.2 matrix Schwarzian
is the transposed conjugate of the screen ODE coefficient and its optical
potential is half the trace of that coefficient. -/
def T_5_3_jacobi_graph_curvature : Prop :=
  ∀ (Y Z : ℂ → Fin 2 → Fin 2 → ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ),
    AnalyticAt ℂ Y u → AnalyticAt ℂ Z u → (Matrix.of (Y u)).det ≠ 0 →
    (∀ᶠ t in 𝓝 u,
      let U := Matrix.of (Y t)
      let V := matDeriv 1 Y t
      let J := Matrix.of (Z t)
      let K := matDeriv 1 Z t
      U.transpose * K - V.transpose * J = 1 ∧
      U.transpose * V = V.transpose * U ∧ J.transpose * K = K.transpose * J) →
    matDeriv 2 Y u + R * Matrix.of (Y u) = 0 →
    let U := Matrix.of (Y u)
    let S : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Matrix.of (Y t))⁻¹ * Matrix.of (Z t)
    (Matrix.of (S u)).transpose = Matrix.of (S u) ∧
    (matDeriv 1 S u).det ≠ 0 ∧
    matrixSchwarzian S u = (U⁻¹ * R * U).transpose ∧
    opticalPotential S u = (1/2 : ℂ) * R.trace

end ProjectiveTwistorEinsteinGerms.Cards
