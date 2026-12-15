module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Choose the chart inclusion of this exact, already fixed finite refinement.
One and the same affine comparison covers every chart representation of the
sky at each moving point where the refinement is locally valid. This does not
replace a fixed-mark operator comparison or make any assumption about its
arbitrarily presented inverse chart map. -/
def T_j_6e_h3c3_saturated_refinement_inclusion_v1 : Prop :=
  ∀ {Λ : ℂ} {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple α)
    (r : α → ι) (h_from : CalibratedAffineHom α ι),
    IsIndependentOperatorObjectV2 Λ O →
    IsIndependentOperatorObjectV2 Λ O' →
    IsOpFiniteRefinementV2 O O' r →
    h_from.base = id → h_from.Vsrc = O'.UY → h_from.f = (fun p => (r p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from →
    ∃ h_to : CalibratedAffineHom ι α,
      h_to.base = id ∧ h_to.Vtgt = O'.UY ∧ h_to.fInv = (fun p => (r p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      (∀ x, h4IsOpRefinementNear O O' r x →
        ∀ a b z j, AtlasInChart O.OY (O.Q x a b z) j →
          atlasCoord O.phiY (O.Q x a b z) j ∈ h_to.Vsrc j)

end ProjectiveTwistorEinsteinGerms.Cards
end
