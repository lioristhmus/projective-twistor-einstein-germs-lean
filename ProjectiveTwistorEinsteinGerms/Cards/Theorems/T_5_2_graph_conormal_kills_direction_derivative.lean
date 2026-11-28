module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_angular_graph_jet
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (§5.2). Differentiating the annihilation of the scalar graph covector
along the old angle eliminates the mixed term, since the entire
angular one-jet already kills the same launch direction. -/
def T_5_2_graph_conormal_kills_direction_derivative : Prop :=
  ∀ (f : MPt × K5Dir → ℂ) (k : K5Dir → MPt),
    (AnalyticAt ℂ f (0,0)) →
    (DifferentiableAt ℂ k 0) →
    (∀ᶠ q : K5Dir in 𝓝 0,
      DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0 ∧
        fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 (k q) = 0) →
    (∀ v : K5Dir, fderiv ℂ (fun x => f (x,0)) 0 (fderiv ℂ k 0 v) = 0)

end ProjectiveTwistorEinsteinGerms.Cards
