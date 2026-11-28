module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- U-04e (manuscript 690–691): on the surviving indices `a ≤ r`, `j ≤ r + 4` the inverse
coefficient multiplier is at most `(r+1)(r+2)(r+3)(r+4) 2^r`. -/
def T_5_derived_dual_inverse_bound : Prop :=
  ∀ (d : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
    ‖derivedDualInverseArray d r a j‖ ≤
      ((r + 1) * (r + 2) * (r + 3) * (r + 4) * 2 ^ r : ℝ) * ‖d (r + 4) j a‖

end ProjectiveTwistorEinsteinGerms.Cards
