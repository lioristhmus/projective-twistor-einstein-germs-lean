module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_short_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)

/-- The metric read by the vertical pairing in the original presentation
recovers the calibrated germ and the given numerical label. The same
Einstein equation holds throughout any connected open parent containing
the mark on which this metric is analytic, symmetric and nondegenerate. -/
def T_9_12_original_local_ricci_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι},
    IsIndependentOperatorObjectV2 Λ O →
    ∀ (U : Set MPt) (g : MetricField), IsOpen U → 0 ∈ U → IsPreconnected U →
      (∀ y ∈ U, Thm912LiftAndPairingAtV1 (opToCalibratedAffine O) g y) →
      (∀ y ∈ U, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y) →
      (∀ y ∈ U, ∀ i j, g y i j = g y j i) →
      (∀ y ∈ U, (g y).det ≠ 0) →
      CalibratedAffineRecovers (opToCalibratedAffine O) g ∧
      normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
      IsMarkedEinsteinGerm Λ g ∧
      ∀ y ∈ U, ∀ i j, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y i j = Λ * g y i j

end ProjectiveTwistorEinsteinGerms.Cards
end
