module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (§5.3). The three differentiated equations of the constant graph change give
conjugate Schwarzians. The determinants refer to the two actual graph
velocities and the projection between their graph bases. -/
def T_5_3_schwarzian_constant_frame_conjugacy : Prop :=
  ∀ (X Y Z P Q R M L B : OpticalFrameMatrix),
    (IsUnit X.det) →
    (IsUnit P.det) →
    (IsUnit M.det) →
    (P*M = L*X) →
    (Q*M + ((P*(B*X))+(P*(B*X))) = L*Y) →
    (R*M + (((Q*(B*X))+(Q*(B*X))+(Q*(B*X))) +
      ((P*(B*Y))+(P*(B*Y))+(P*(B*Y)))) = L*Z) →
    (opticalSchwarzianFromDerivatives P Q R =
    M * opticalSchwarzianFromDerivatives X Y Z * M⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
