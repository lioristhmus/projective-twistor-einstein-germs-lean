module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Support transfer (used for U-04c): the derived dual array of an array supported on the
surviving indices of weight `-6` is supported on the surviving indices of weight `2`, and the
inverse array of an array supported in weight `2` is supported in weight `-6`. -/
def T_5_derived_dual_support : Prop :=
  (∀ c : ℕ → ℕ → ℕ → ℂ, CechSupported (-6) c → CechSupported 2 (derivedDualArray c)) ∧
  (∀ d : ℕ → ℕ → ℕ → ℂ, CechSupported 2 d → CechSupported (-6) (derivedDualInverseArray d))

end ProjectiveTwistorEinsteinGerms.Cards
