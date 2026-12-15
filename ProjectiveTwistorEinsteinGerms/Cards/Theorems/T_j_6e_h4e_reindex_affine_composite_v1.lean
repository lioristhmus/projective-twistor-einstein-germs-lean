module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

/-- Literal identities for the eta endpoint reindexing. They preserve the composite affine
   arrow and comparison domains, not the whole operator tuple or a rooted proof. -/
def T_j_6e_h4e_reindex_affine_composite_v1 : Prop :=
  ∀ {ι κ ξ : Type} (P : IndependentOperatorTuple κ) (Q : IndependentOperatorTuple ξ)
    (a : CalibratedAffineHom ι κ) (b : CalibratedAffineHom κ ξ),
    let Pb := h4ReindexPointV1 P a.base
    let a0 : CalibratedAffineHom ι κ := { a with base := id }
    let b0 : CalibratedAffineHom κ ξ := { b with base := b.base ∘ a.base }
    h4CompAffHom (opToCalibratedAffine Pb) a0 b0 =
      h4CompAffHom (opToCalibratedAffine P) a b ∧
    (∀ i j, opCompDtgt Pb Q b0 i j = opCompDtgt P Q b i j) ∧
    (∀ i j, opCompPhaseMap Pb b0 i j = opCompPhaseMap P b i j)

end ProjectiveTwistorEinsteinGerms.Cards

end
