module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_actual_vertical_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology

/-- The actual stored vertical data pass through the two given affine
refinements and the physical counit, at the same parameter and amplitude. -/
def T_h_5_stored_vertical_transport_through_refinements_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    ∀ (p : GenerationParam k), p ∈ B.nearby → ∀ (ε : ℂ), ε ∈ Metric.closedBall 0 B.Tc →
    ∀ {n m : ℕ} {ι : Type} (C₀ : CalibratedAffineTuple K5Chart)
      (C₁ : CalibratedAffineTuple (Fin m)) (C : CalibratedAffineTuple (Fin n))
      (D : CalibratedAffineTuple ι) (r₁ : Fin m → K5Chart) (r₂ : Fin n → Fin m)
      (gS gD : MetricField) (h : CalibratedAffineHom (Fin n) ι),
    IsCalibratedAffineObject (ε * a.label p) C₀ →
    IsCalibratedAffineObject (ε * a.label p) C₁ →
    IsCalibratedAffineObject (ε * a.label p) C →
    IsCalibratedAffineObject (ε * a.label p) D →
    CalibratedAffineRecovers C₀ gS → RayRecoversT (B.ray p ε) gS →
    CalibratedAffineRecovers C gS → CalibratedAffineRecovers D gD →
    (∀ i j, C₀.O i j ⊆ (B.ray p ε).2.1 i j) →
    HasH5StoredSkyRestriction C₀ (B.ray p ε) →
    h4IsCalibratedAffineFiniteRefinement C₀ C₁ r₁ →
    h4IsCalibratedAffineFiniteRefinement C₁ C r₂ →
    IsCalibratedAffineComparison C D h →
    HasH5ActualPhysicalVerticalBridge P (B.Y p ε) (B.ray p ε) C D (r₁ ∘ r₂) gD h

end ProjectiveTwistorEinsteinGerms.Cards

end
