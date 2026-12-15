module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Spin factors interchanged: positive free records all zero ⇒ every ordered covariant derivative
at the mark has zero positive Weyl readout. -/
def T_7_2_jet_positive_weyl_vanishes : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → (∀ r, germPlusRecord Λ g r = 0) →
    ∀ (r : ℕ) (w : Fin r → Index) (A B C D : SpinIndex),
      OrderZeroCurvature.readPlus (markJetWeyl Λ g r w) A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
