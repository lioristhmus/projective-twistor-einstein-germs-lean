module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Filter
open scoped Topology BigOperators

/-- In the finite normalizer, recover the inverse auxiliary metric near the
mark jointly in amplitude and point from the very same stored finite lift. -/
def T_6_3_nine_stored_inverse_at_mark : Prop :=
  ∀ (D : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (g : ℂ → MetricField), (HasCommonSkyBuffer D) → (StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) (.graph (false,false))) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedAuxiliaryMetric D (Y ε) (g ε)) → (∀ᶠ z : ℂ × MPt in 𝓝 (0,0), ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹).IsSymm) → (∀ j i, nineSpinEntries (nineGraphCovectors
      (fun x q => Y 0 (.graph (false,false)) (x,q)) 0 j) i = algebraMap ℚ ℂ (nineFlatCovectors j i)) → ∀ j, AnalyticAt ℂ (fun z : ℂ × MPt => nineInverseEntries
      ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹) j) (0,0)

end ProjectiveTwistorEinsteinGerms.Cards
