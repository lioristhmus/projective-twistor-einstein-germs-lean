module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

/-- Two normalized unitary finite units with the same adjoint action
on the three base coordinate operators are equal on their overlap. -/
def T_9_7_normalized_finite_unit_coordinate_uniqueness_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N),
    IsOpen U → f1IsConic U →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n P)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n Q)) →
    f1JetIsNormalizedUnit N U P → f1JetIsNormalizedUnit N U Q →
    f1JetIsUnitary N 0 U P → f1JetIsUnitary N 0 U Q →
    (∀ s : Fin 3,
      let Y := f1JetOfCoeffs N fun n => if n = 0 then f1ZCoordY s else f1ZZero
      f1JetEqOn N U (f1JetAd N 0 0 P (f1JetAdjoint N 0 P) Y)
        (f1JetAd N 0 0 Q (f1JetAdjoint N 0 Q) Y)) →
    f1JetEqOn N U P Q

end ProjectiveTwistorEinsteinGerms.Cards

end
