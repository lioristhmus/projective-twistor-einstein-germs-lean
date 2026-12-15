module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Fixed-mark physical comparisons at spin one give the genuine fixed-mark affine
comparison. A zero-fixing identity-jet reindexing then admits the same independent
operator tuple with its point-facing data pulled back, not merely its central fibre. -/
def T_j_6e_h4e_source_reindex_admission_v1 : Prop :=
  (∀ {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {P : CalibratedAffineTuple κ}
    {g hN : MetricField} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ},
    IsCanonicalNormalChartOf Λ g hN rho E phi psi → h.base 0 = 0 →
    IsCalibratedAffinePhysicalArrow C P rho E phi psi h 1 →
    IsCalibratedAffineComparison C P h) ∧
  (∀ {Λ : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι}
    (F : MPt → MPt),
    IsIndependentOperatorObjectV2 Λ O →
    AnalyticAt ℂ F 0 → F 0 = 0 →
    HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0 →
    IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
