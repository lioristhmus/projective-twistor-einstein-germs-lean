module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§5.3). The inverse physical clock has an arbitrary nonzero constant
calibration. Its Schwarzian reads exactly the second derivative of the
same density. This extends the unit-calibration calculation in the
checked TrialConformalResidual.clock_schwarzian. -/
def T_5_3_density_clock_schwarzian : Prop :=
  ∀ (f σ : ℂ → ℂ) (u c : ℂ),
    (AnalyticAt ℂ σ u) →
    (σ u ≠ 0) →
    (c ≠ 0) →
    (deriv f =ᶠ[𝓝 u] fun t => c * (σ t)⁻¹ ^ 2) →
    ((1 / 2 : ℂ) * (iteratedDeriv 3 f u / deriv f u -
    (3 / 2 : ℂ) * (iteratedDeriv 2 f u / deriv f u) ^ 2) =
    -iteratedDeriv 2 σ u / σ u)

end ProjectiveTwistorEinsteinGerms.Cards
