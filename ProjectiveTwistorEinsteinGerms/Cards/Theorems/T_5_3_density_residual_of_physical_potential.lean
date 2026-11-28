module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§5.3). The selected density has the exact auxiliary optical residual read
from the same physical graph. Keeping the residual supports finite
metric representatives whose physical potential vanishes to jet order. -/
def T_5_3_density_residual_of_physical_potential : Prop :=
  ∀ (S M : ℂ → Fin 2 → Fin 2 → ℂ) (f σ : ℂ → ℂ) (u c : ℂ),
    (AnalyticAt ℂ σ u) →
    (σ u ≠ 0) →
    (c ≠ 0) →
    (AnalyticAt ℂ f u) →
    (deriv f =ᶠ[𝓝 u] fun t => c * (σ t)⁻¹ ^ 2) →
    (AnalyticAt ℂ M (f u)) →
    ((matDeriv 1 M (f u)).det ≠ 0) →
    (opticalPotential S u = opticalPotential (M ∘ f) u) →
    (iteratedDeriv 2 σ u + opticalPotential S u * σ u =
    (c ^ 2 * (σ u)⁻¹ ^ 3) * opticalPotential M (f u))

end ProjectiveTwistorEinsteinGerms.Cards
