module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- In any unit frame (k,n,e₀,e₁) with null Gram block and orthonormal
screen block, the tidal matrix of the actual metric has trace Ric_g(k,k). -/
def T_5_3_metric_screen_ricci : Prop :=
  ∀ (g : MetricField) (x : Point) (F : Matrix Index Index ℂ),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → F.det ≠ 0 →
    F.transpose * g x * F =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) →
    let k := F.col (0,0)
    let E := fun i : Fin 2 => F.col (1,i)
    (opticalScreenCurvature g x k E).trace =
      metricPair (Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x)) k k

end ProjectiveTwistorEinsteinGerms.Cards
