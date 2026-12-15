module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- H.4 and J.6, comparison on a transverse slice. A calibrated
comparison transports the incidence, affine clock and normalized contact
coordinates on a germ at every labelled old sky point. This applies after
base pullback or re-marking. For any prechosen valid assignments it applies
simultaneously to both directions of all legs of the actual factorization
of beta, including the canonical quantizer. -/
def T_9_12_affine_slice_transport_v1 : Prop :=
  (∀ {ι κ : Type} (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ),
    IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
    IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
    IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q →
    IsCalibratedAffineComparison C D h → Thm912SliceTransportV1 C D h) ∧
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ g hg, IsValidJ6eCanonicalModelData Λ g (Can Λ g hg)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    Thm912SharedSliceTransportAtV1 Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
