module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Restrict the given bounded independent family's root atlas to an actual
retained endpoint of the physical diagram. The original root frames and
germ calibration remain the same. Normalize the flat frame by the one
specified physical vector, preserving all projective slit ratios. -/
def T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1 : Prop :=
  (∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O → ∀ᶠ x in 𝓝 (0 : MPt),
      h4EndpointCanonicalRootFactorsV1 O x) ∧
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites)
    (s : H1PassivePointV1 k), s ∈ B.pointCore →
    let Q := O s.1.1 s.1.2
    let x := s.2
    h4HasLocalSkyModuleDataV1 Q x →
    (h4EndpointCanonicalRootFactorsV1 Q x ∨
      (∀ i (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ Q.modDom x i →
        ∃ u, B.rootAtlas.index u = i ∧ s ∈ B.rootAtlas.X u ∧ q ∈ B.rootAtlas.V u)) →
    ∃ K : H4OriginalRootAtEndpointV1 (α := α) Q x,
      h4EndpointKeepsRootAtlasV1 B.rootAtlas s K

end ProjectiveTwistorEinsteinGerms.Cards

end
