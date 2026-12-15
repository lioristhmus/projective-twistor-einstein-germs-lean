module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The first-unit representative of a holomorphic affine translation is
analytic on the same open conic domain. Its first logarithm reads the
inverse-homogeneous translation, with the exact cone scale. -/
def T_9_7_affine_first_unit_analytic_v1 : Prop :=
  ∀ (U : Set F1PhasePt) (b : P9Pt → ℂ),
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    (∀ q ∈ U, AnalyticAt ℂ b (f1PhaseToContact q)) →
    let G := f1UnitOfNeg1 (f1InvHomLift b)
    f1ZIsAnalytic 0 U G ∧ f1FirstUnitClass U G ∧
    EqOn (f1UnitLog G) (f1InvHomLift b) U

end ProjectiveTwistorEinsteinGerms.Cards

end
