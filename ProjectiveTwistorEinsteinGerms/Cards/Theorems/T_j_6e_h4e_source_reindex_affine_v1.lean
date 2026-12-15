module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Precompose the actual base map by a zero-fixing identity-jet map, reindexing exactly
the point-facing source fields. This does not change the target normal chart, the attained
point, the spin lift, or any of the underlying contact-affine chart maps. -/
def T_j_6e_h4e_source_reindex_affine_v1 : Prop :=
  ∀ {ι κ : Type} {O : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (F : MPt → MPt) (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin),
    AnalyticAt ℂ F 0 → F 0 = 0 →
    HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine P)
      rho E phi psi h s →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine (h4ReindexPointV1 O F))
      (opToCalibratedAffine P) rho E phi psi
      { h with base := fun x => h.base (F x) } s

end ProjectiveTwistorEinsteinGerms.Cards

end
