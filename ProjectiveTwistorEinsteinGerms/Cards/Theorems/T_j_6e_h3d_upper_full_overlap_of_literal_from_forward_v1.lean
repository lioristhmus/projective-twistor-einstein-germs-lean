module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set

/-- The original upper B selected restriction has full contact overlap in the
chosen cells if its actual comparison has the literal forward inclusion.
This is not inferred from the one-way finite-refinement condition alone. -/
def T_j_6e_h3d_upper_full_overlap_of_literal_from_forward_v1 : Prop :=
  ∀ {m b : Type} (Q : IndependentOperatorTuple m) (B : IndependentOperatorTuple b)
    (rB : b → m) (fromB : CalibratedAffineHom b m),
    IsHoloAtlas 5 Q.UY Q.OY Q.phiY →
    IsHoloAtlas 5 B.UY B.OY B.phiY →
    (∀ i, B.UY i ⊆ Q.UY (rB i)) →
    fromB.Vsrc = B.UY →
    fromB.f = (fun p => (rB p.1,p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine B) (opToCalibratedAffine Q) fromB →
    ∀ i j, Q.OY (rB i) (rB j) ∩ B.UY i ∩ Q.phiY (rB i) (rB j) ⁻¹' B.UY j ⊆ B.OY i j

end ProjectiveTwistorEinsteinGerms.Cards
end
