module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- U-04c at the coefficient level: the derived dual array sends normal arrays of weight `-6`
(supported, exponentially bounded) to normal arrays of weight `2`, the inverse array goes back,
the inverse undoes the derived dual array on every array, and the derived dual array undoes the
inverse on every array supported in weight `2`. -/
def T_5_derived_dual_bijective : Prop :=
  (∀ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray (-6) c → CechNormalArray 2 (derivedDualArray c)) ∧
  (∀ d : ℕ → ℕ → ℕ → ℂ, CechNormalArray 2 d → CechNormalArray (-6) (derivedDualInverseArray d)) ∧
  (∀ c : ℕ → ℕ → ℕ → ℂ, derivedDualInverseArray (derivedDualArray c) = c) ∧
  (∀ d : ℕ → ℕ → ℕ → ℂ, CechSupported 2 d → derivedDualArray (derivedDualInverseArray d) = d)

end ProjectiveTwistorEinsteinGerms.Cards
