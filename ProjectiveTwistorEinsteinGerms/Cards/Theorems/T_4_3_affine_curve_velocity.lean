module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- The derivative of any complex curve locally contained in a fixed affine line belongs to its translation line. No differentiable scalar parametrization is supplied. -/
def T_4_3_affine_curve_velocity : Prop :=
  ∀ (F : ℂ → Fin 6 → ℂ) (Y T V : Fin 6 → ℂ) (s : ℂ),
    T ≠ 0 → (∀ᶠ r in 𝓝 s, ∃ u : ℂ, F r = Y + u • T) →
    HasDerivAt F V s → ∃ u : ℂ, V = u • T

end ProjectiveTwistorEinsteinGerms.Cards
