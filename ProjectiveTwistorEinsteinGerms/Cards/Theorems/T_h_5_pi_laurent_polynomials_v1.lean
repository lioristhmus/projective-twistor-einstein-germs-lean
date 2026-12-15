module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_covariant_right_symbols_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators

/-- Normal-ordered homogeneous Laurent monomials, with a holomorphic
function of the base on the left and centered angular factors on the right. -/
def T_h_5_pi_laurent_polynomials_v1 : Prop :=
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
  ∀ (b : F1Coord → ℂ), AnalyticOnNhd ℂ (fun q : F1PhasePt => b q.1) U →
  ∀ (e : ℤ) (ι : Type) (s : Finset ι) (J : ι → Fin 3) (c : ι → ℂ),
    h5PiCovariantRight U e (f1DropQ0 fun q =>
      b q.1 * (q.2 0 ^ e * ∏ a ∈ s, (q.2 (J a) / q.2 0 - c a)))

end ProjectiveTwistorEinsteinGerms.Cards
end
