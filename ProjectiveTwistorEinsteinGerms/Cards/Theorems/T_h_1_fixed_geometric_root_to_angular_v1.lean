module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_geometric_root_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Read all original angular germs in the retained relative root, squaring
by its specified map and carrying the fixed passive frame from its reference
chart. The inverse symbol calibration sends the relative root frame to
the specified actual germ. -/
def T_h_1_fixed_geometric_root_to_angular_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    (G : H1FixedGeometricRootV1 Λ Q),
    ∃ A : H1FixedAngularSymbolCalibrationV1 Λ Q,
      (∀ i q (h : (q,(1 : ℂ)) ∈ Q.modDom 0 i), A.read i q (G.basis i q h) = 1) ∧
      (∀ i w, A.squareCoord i w = G.relativeSquare i w 1) ∧
      (∀ i, A.baseFrame i = Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ))

end ProjectiveTwistorEinsteinGerms.Cards

end
