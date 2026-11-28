module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On a regular holomorphic ray graph expressed in coordinate v, pulling the graph
back along v = f(u) gives the projective transformation law in Appendix D.2.
The second equality concerns the half trace in screen dimension two. -/
def T_5_3_projective_covariance : Prop :=
  ∀ (S : ℂ → Fin 2 → Fin 2 → ℂ) (f : ℂ → ℂ) (u : ℂ),
    AnalyticAt ℂ S (f u) → AnalyticAt ℂ f u → deriv f u ≠ 0 →
    (matDeriv 1 S (f u)).det ≠ 0 →
    let p := deriv f u
    let sf := iteratedDeriv 3 f u / p - (3 / 2 : ℂ) * (iteratedDeriv 2 f u / p)^2
    matrixSchwarzian S (f u) = (p ^ 2)⁻¹ •
      (matrixSchwarzian (S ∘ f) u - ((1 / 2 : ℂ) * sf) • 1) ∧
    opticalPotential S (f u) = (p ^ 2)⁻¹ *
      (opticalPotential (S ∘ f) u - (1 / 2 : ℂ) * sf)

end ProjectiveTwistorEinsteinGerms.Cards
