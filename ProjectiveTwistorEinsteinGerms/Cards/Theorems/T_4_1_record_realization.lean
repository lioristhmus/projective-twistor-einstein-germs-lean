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

/-- Proposition 4.1, first two sentences, in the language of `𝔈_Λ` (manuscript 471, 504–524):
every original record `X` of radius `R > 0` (the free lists `U` and `Λ`) is realized by a
marked holomorphic Einstein germ `g` with `Ric = Λ g`, in marked geodesic-normal coordinates
on some positive ball, with `∂g(0) = 0`, whose entire free record is the original one. -/
def T_4_1_record_realization : Prop :=
  ∀ R : ℝ, 0 < R → ∀ X : Record R,
    ∃ g : MetricField, ∃ ρ : ℝ,
      IsMarkedEinsteinGerm (scalarField (toFamily R X)) g ∧
      IsMarkedNormalEinsteinOn (scalarField (toFamily R X)) g ρ ∧
      (∀ b c : Index, fderiv ℂ (fun y => g y b c) 0 = 0) ∧
      ∀ r : ℕ,
        germPlusRecord (scalarField (toFamily R X)) g r = (freeFields (toFamily R X) r).1 ∧
        germMinusRecord (scalarField (toFamily R X)) g r = (freeFields (toFamily R X) r).2

end ProjectiveTwistorEinsteinGerms.Cards
