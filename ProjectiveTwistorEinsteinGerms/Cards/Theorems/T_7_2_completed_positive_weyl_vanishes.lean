module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Spin factors interchanged: for every complete record whose positive part is zero, every
ordered jet of the polynomial completion has zero positive Weyl readout. -/
def T_7_2_completed_positive_weyl_vanishes : Prop :=
  ∀ (U : Spinor.FreeLists ℂ) (Λ : ℂ), (∀ r, (U r).1 = 0) →
    ∀ (r : ℕ) (w : Fin r → Index) (A B C D : SpinIndex),
      OrderZeroCurvature.readPlus
        (FiniteCurvature.candidateJet U Λ r w - FiniteCurvature.scalarJet r Λ w) A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
