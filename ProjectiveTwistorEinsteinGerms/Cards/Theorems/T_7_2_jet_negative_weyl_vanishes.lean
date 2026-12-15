module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- For a marked Einstein germ whose negative free records all vanish, every ordered covariant
derivative `∇^r R` at the mark has zero negative Weyl readout (all negative Weyl derivatives at
the mark vanish). -/
def T_7_2_jet_negative_weyl_vanishes : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → (∀ r, germMinusRecord Λ g r = 0) →
    ∀ (r : ℕ) (w : Fin r → Index) (A B C D : SpinIndex),
      OrderZeroCurvature.readMinus (markJetWeyl Λ g r w) A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
