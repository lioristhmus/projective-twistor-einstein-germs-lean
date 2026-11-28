module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Set
open scoped Topology

/-- Internal auxiliary card (§6.3). First differentiate the stored scalar graphs in the original direction
variables, then evaluate along the actual moving auxiliary rays. Matching
the scalar germs and the synchronized ray arguments determines the full
matrix jet at the time in question. -/
def T_6_3_native_hessian_along_rays : Prop :=
  ∀ (N : ℕ) (V : Set (MPt × K5Dir)) {r : ℝ},
    (0 < r) →
    (IsOpen V) →
    ∀ (G H : ℂ × (MPt × K5Dir) → ℂ),
    (AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ V)) →
    (AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ V)) →
    (∀ u ∈ V, jetTrunc N (fun ε => G (ε,u)) = jetTrunc N (fun ε => H (ε,u))) →
    ∀ (q : K5Dir) (x y : ℂ → MPt),
    ((x 0,q) ∈ V) →
    (AnalyticAt ℂ x 0) →
    (AnalyticAt ℂ y 0) →
    (jetTruncVec N x = jetTruncVec N y) →
    (∀ a b, jetTrunc N (fun ε => nativeAngleHessian (fun u => G (ε,x ε,u)) q a b) =
    jetTrunc N (fun ε => nativeAngleHessian (fun u => H (ε,y ε,u)) q a b))

end ProjectiveTwistorEinsteinGerms.Cards
