module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.1, H.4 and J.6. On an open parameter neighborhood of the entire
retained set, each central sky has an endpoint root obtained from the
given relative atlas. It retains the original labels, standardizations,
root and base frames, projective flat readings and germ coordinates. -/
def T_9_12_open_roots_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    ∃ Δ : Set (H1PassiveParameterV1 k), IsOpen Δ ∧
      a.retained ×ˢ Metric.closedBall (0 : ℂ) R ⊆ Δ ∧ Δ ⊆ F.param ∧
      ∀ p ∈ Δ, ∃ R₀ : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0,
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,0) R₀

end ProjectiveTwistorEinsteinGerms.Cards
end
