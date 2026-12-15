module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Formal core (Lemma 7.2, first two proof sentences up to "all negative Weyl derivatives at the
mark vanish"): for every complete record whose negative part is zero, every ordered jet of the
polynomial completion has zero negative Weyl readout (scalar part removed at order `0`). -/
def T_7_2_completed_negative_weyl_vanishes : Prop :=
  ∀ (U : Spinor.FreeLists ℂ) (Λ : ℂ), (∀ r, (U r).2 = 0) →
    ∀ (r : ℕ) (w : Fin r → Index) (A B C D : SpinIndex),
      OrderZeroCurvature.readMinus
        (FiniteCurvature.candidateJet U Λ r w - FiniteCurvature.scalarJet r Λ w) A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
