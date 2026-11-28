module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Proposition 4.1, last sentence (manuscript 473, 526–530): two marked Einstein germs with
the same `Λ` and the same complete free records are fixed-mark isometric. -/
def T_4_1_marked_isometry_uniqueness : Prop :=
  ∀ (Λ : ℂ) (g h : MetricField), IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
    germPlusRecord Λ g = germPlusRecord Λ h → germMinusRecord Λ g = germMinusRecord Λ h →
      FixedMarkIsometric g h

end ProjectiveTwistorEinsteinGerms.Cards
