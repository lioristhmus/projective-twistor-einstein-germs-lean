module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_geometry

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor
open CoordinateFields ActualMetricCovariantSlotCommutator MvPowerSeries Filter
open scoped BigOperators Topology

/-- Internal auxiliary card (Theorem 6.3): for a coordinate metric field analytic at the
origin, invertible there and symmetric nearby, the trace-free Schouten rows of the actual
metric are represented by the formal trace-free Schouten tensor of its Taylor matrix. -/
def T_5_5_marked_represents_native_schouten : Prop :=
  ∀ (g : CoordinateFields.MetricField) (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0),
    (g 0).det ≠ 0 → (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) →
    ∀ (a b : Index),
      (let M := matrixTaylor g hg
       let R := fun a b => ∑ i, FormalMetricCurvature.curvature M i a b i
       MarkedTrial.Represents (MarkedTrial.nativeP g a b) (C (1/2 : ℂ) * (R a b -
         C (1/4 : ℂ) * (∑ i, ∑ j, M⁻¹ i j * R j i) * M a b)))

end ProjectiveTwistorEinsteinGerms.Cards
