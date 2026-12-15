module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The original root charts of a retained fibre cover every nearby
marked sky on one open physical neighbourhood. The calibrated flat
representative at each point uses the original cone frame there. -/
def T_h_4c2c_original_root_near_retained_center_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites)
    (p : H1PassiveParameterV1 k), p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
    let Q := O p.1 p.2
    IsIndependentOperatorObjectV2 (L p.1 p.2) Q ∧
    ∃ W : Set MPt, IsOpen W ∧ 0 ∈ W ∧
      ∀ y ∈ W,
        (p,y) ∈ B.pointParent ∧ Q.coneFrame y ≠ 0 ∧
        (∀ a, (p,0) ∈ B.rootAtlas.X a → (p,y) ∈ B.rootAtlas.X a) ∧
        h4HasLocalSkyModuleDataV1 Q y ∧ (∀ᶠ x in 𝓝 y, h4MovingAffineClockAtV1 Q x) ∧
        h4EndpointCanonicalRootFactorsV1 Q y ∧
        ∃ K : H4OriginalRootAtEndpointV1 (α := α) Q y,
          h4EndpointKeepsRootAtlasV1 B.rootAtlas (p,y) K

end ProjectiveTwistorEinsteinGerms.Cards

end
