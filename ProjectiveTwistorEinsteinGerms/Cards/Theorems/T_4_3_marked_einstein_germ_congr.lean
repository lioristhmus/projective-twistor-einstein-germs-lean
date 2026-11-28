module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A marked Einstein metric germ is independent of its representative, including the
Ricci equation for the ordinary matrix inverse on a neighborhood of the marked point. -/
def T_4_3_marked_einstein_germ_congr : Prop :=
  ∀ (Λ : ℂ) (g h : MetricField), g =ᶠ[𝓝 0] h →
    IsMarkedEinsteinGerm Λ h → IsMarkedEinsteinGerm Λ g

end ProjectiveTwistorEinsteinGerms.Cards
