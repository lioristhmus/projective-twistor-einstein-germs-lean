module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Topology
open scoped Topology

/-- The actual union of the selected old open charts in the supplied
separated representative is locally compact in its original topology.
The diagonal old overlap is jointly open and coincides with the old
chart, so no independent metric or joint chart openness is assumed. -/
def T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β Z : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace Z] [T2Space Z]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {Kc Kr : Set (H1PassivePointV1 k)}
    {realRay : H4RetainedSkyInputV1 k → Prop}
    (S : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := Z) F Ω Kc Kr realRay),
    IsOpen Ω → Ω ⊆ F.param →
    (∀ i, IsOpen (h4c2dActualGermChartV1 O Ω i)) ∧
    LocallyCompactSpace (↥(⋃ i, S.chart i))

end ProjectiveTwistorEinsteinGerms.Cards

end
