module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- K3 with a moving angle: `α(D[x ↦ j¹fₓ(ψ x)] v) = ∂ₓ f(x₀, ψ x₀) v`. -/
def T_6_3_to5_k5_alpha_fderiv_jet1_comp : Prop :=
  ∀ {f : MPt × K5Dir → ℂ}, ∀ {x₀ : MPt}, ∀ {ψ : MPt → K5Dir}, (AnalyticAt ℂ f (x₀, ψ x₀)) → (DifferentiableAt ℂ ψ x₀) → ∀ (v : MPt), k5AlphaCLM (k5Jet1 (fun q' => f (x₀, q')) (ψ x₀))
        (fderiv ℂ (fun x => k5Jet1 (fun q' => f (x, q')) (ψ x)) x₀ v) =
      fderiv ℂ (fun x => f (x, ψ x₀)) x₀ v

end ProjectiveTwistorEinsteinGerms.Cards
