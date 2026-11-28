module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open scoped Topology BigOperators

/-- Manuscript 532, last sentence ("Proposition 4.1 covers all marked analytic Einstein germs"):
every marked Einstein germ has an original record `X` (with the same `Λ` and free lists), and
is fixed-mark isometric to a realization of `X` in marked normal coordinates. -/
def T_4_1_covers_all_germs : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∃ R : ℝ, 0 < R ∧ ∃ X : Record R,
      scalarField (toFamily R X) = Λ ∧
      (∀ r : ℕ, freeFields (toFamily R X) r = (germPlusRecord Λ g r, germMinusRecord Λ g r)) ∧
      ∃ h : MetricField, ∃ ρ : ℝ, IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧
        germPlusRecord Λ h = germPlusRecord Λ g ∧ germMinusRecord Λ h = germMinusRecord Λ g ∧
        FixedMarkIsometric g h

end ProjectiveTwistorEinsteinGerms.Cards
