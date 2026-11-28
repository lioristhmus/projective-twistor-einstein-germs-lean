module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Local ray-operator comparison in two frames of the chosen density root:
w is the coefficient change, h the constant contact-frame change, f′ = h w²,
and the same section has coefficients yv ∘ f = w yu. -/
def T_5_3_half_density_change : Prop :=
  ∀ (S : ℂ → Fin 2 → Fin 2 → ℂ) (f w yu yv : ℂ → ℂ) (u h : ℂ),
    AnalyticAt ℂ S (f u) → AnalyticAt ℂ f u → AnalyticAt ℂ w u →
    AnalyticAt ℂ yu u → AnalyticAt ℂ yv (f u) → deriv f u ≠ 0 →
    (matDeriv 1 S (f u)).det ≠ 0 → h ≠ 0 →
    (∀ᶠ t in 𝓝 u, deriv f t = h * (w t)^2 ∧ yv (f t) = w t * yu t) →
    iteratedDeriv 2 yv (f u) + opticalPotential S (f u) * yv (f u) =
      (w u / (deriv f u)^2) * (iteratedDeriv 2 yu u + opticalPotential (S ∘ f) u * yu u)

end ProjectiveTwistorEinsteinGerms.Cards
