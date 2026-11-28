module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Spinor Filter
open scoped Topology

/-- Internal auxiliary card (moser-field, Checks.ActualCartanNormalTaylor.actualCartanNormalTaylor_eq_prescribed): the spatial Taylor matrix of a marked normal Einstein metric with free records U is the prescribed candidate metric of U and the label. -/
def T_2_4_actual_cartan_normal_taylor : Prop :=
  ∀ {Λ : ℂ} {g : MetricField} {ρ : ℝ},
    (IsMarkedNormalEinsteinOn Λ g ρ) →
    ∀ (U : FreeLists ℂ),
    (∀ r, germRecordPair Λ g r = U r) →
    ∀ (ha : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0),
    (ActualMarkedMetricTaylor.matrixTaylor g ha = FormalPrescribedMetric.candidateMetric U Λ)

end ProjectiveTwistorEinsteinGerms.Cards
