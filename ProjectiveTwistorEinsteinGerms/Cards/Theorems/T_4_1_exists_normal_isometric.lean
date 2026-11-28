module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Every marked Einstein germ is fixed-mark isometric (both ways) to a marked Einstein germ
in marked geodesic-normal coordinates on a positive ball (the exponential chart). -/
def T_4_1_exists_normal_isometric : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∃ h : MetricField, ∃ ρ : ℝ, IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧
      FixedMarkIsometric g h ∧ FixedMarkIsometric h g

end ProjectiveTwistorEinsteinGerms.Cards
