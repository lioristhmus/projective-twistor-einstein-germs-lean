module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric
open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback
open scoped Topology

/-- Group 4, analytic part: the amplitude jets of the pulled-back physical metric agree
near the mark. -/
def T_6_3_pullback_metric_jets : Prop :=
  ∀ (N : ℕ), ∀ (Ef : ℂ × MPt → MPt), ∀ (Ec : ℂ × MPt → MPt), (AnalyticAt ℂ Ef (0, 0)) → (AnalyticAt ℂ Ec (0, 0)) → (Ef (0, 0) = 0) → (Ec (0, 0) = 0) → (∀ᶠ y in 𝓝 (0:MPt), jetTruncVec N (fun ε => Ef (ε, y)) = jetTruncVec N (fun ε => Ec (ε, y))) → ∀ (gf : ℂ → CoordinateFields.MetricField), ∀ (gc : ℂ → CoordinateFields.MetricField), ∀ (r : ℝ), (0 < r) → (∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => gf u.1 u.2 a b) (ball 0 r ×ˢ ball 0 r)) → (∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => gc u.1 u.2 a b) (ball 0 r ×ˢ ball 0 r)) → (∀ y ∈ ball (0:PlaneWaves.Point) r, ∀ a b,
      jetTrunc N (fun ε => gf ε y a b) = jetTrunc N (fun ε => gc ε y a b)) → ∀ᶠ x in 𝓝 (0:MPt), ∀ a b,
      AnalyticAt ℂ (fun ε => pullback (fun y => Ef (ε, y)) (gf ε) x a b) 0 ∧
      AnalyticAt ℂ (fun ε => pullback (fun y => Ec (ε, y)) (gc ε) x a b) 0 ∧
      jetTrunc N (fun ε => pullback (fun y => Ef (ε, y)) (gf ε) x a b) =
        jetTrunc N (fun ε => pullback (fun y => Ec (ε, y)) (gc ε) x a b)

end ProjectiveTwistorEinsteinGerms.Cards
