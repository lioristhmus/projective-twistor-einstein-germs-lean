module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A graph of a normalized pair of screen matrices satisfies the first
derivative identity, without imposing a normalization ODE on the graph. -/
def T_5_3_jacobi_graph_derivative : Prop :=
  ∀ (Y Z S : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ),
    AnalyticAt ℂ Y u → AnalyticAt ℂ Z u → AnalyticAt ℂ S u →
    (∀ᶠ t in 𝓝 u, Matrix.of (Y t) * Matrix.of (S t) = Matrix.of (Z t)) →
    let U := Matrix.of (Y u)
    let V := matDeriv 1 Y u
    U.transpose * V = V.transpose * U →
    U.transpose * matDeriv 1 Z u - V.transpose * Matrix.of (Z u) = 1 →
    (U.transpose * U) * matDeriv 1 S u = 1

end ProjectiveTwistorEinsteinGerms.Cards
