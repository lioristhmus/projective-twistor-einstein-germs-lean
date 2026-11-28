module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Fixed-mark isometric marked Einstein germs have the same free records (manuscript 5873:
isometries intertwine the Levi-Civita connection, curvature and iterated covariant derivatives,
and the identity spin lift fixes the spin readout). -/
def T_4_1_record_fixed_mark_invariant : Prop :=
  ∀ (Λ : ℂ) (g h : MetricField), IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
    FixedMarkIsometric g h →
      germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h

end ProjectiveTwistorEinsteinGerms.Cards
