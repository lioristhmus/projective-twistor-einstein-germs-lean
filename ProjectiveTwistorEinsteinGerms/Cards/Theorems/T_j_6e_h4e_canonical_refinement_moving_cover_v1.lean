module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- A single canonical refinement arrow supplies source-chart coverage at every point
with the certified local refinement data, not just at the marked origin. -/
def T_j_6e_h4e_canonical_refinement_moving_cover_v1 : Prop :=
  ∀ {Λ : ℂ} {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple α)
    (r : α → ι) (h_from : CalibratedAffineHom α ι),
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ O' →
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
