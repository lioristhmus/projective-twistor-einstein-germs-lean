module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The optical potential of a normalized Jacobi graph with the metric tidal
source is half the null Ricci component of the same trial metric. -/
def T_5_3_metric_jacobi_potential : Prop :=
  ∀ (g : MetricField) (x : Point) (F : Matrix Index Index ℂ)
    (Y Z : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → F.det ≠ 0 →
    F.transpose * g x * F =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) →
    AnalyticAt ℂ Y u → AnalyticAt ℂ Z u → (Matrix.of (Y u)).det ≠ 0 →
    (∀ᶠ t in 𝓝 u,
      let U := Matrix.of (Y t)
      let V := matDeriv 1 Y t
      let J := Matrix.of (Z t)
      let K := matDeriv 1 Z t
      U.transpose * K - V.transpose * J = 1 ∧
      U.transpose * V = V.transpose * U ∧ J.transpose * K = K.transpose * J) →
    let k := F.col (0,0)
    let E := fun i : Fin 2 => F.col (1,i)
    matDeriv 2 Y u + opticalScreenCurvature g x k E * Matrix.of (Y u) = 0 →
    opticalPotential (fun t => (Matrix.of (Y t))⁻¹ * Matrix.of (Z t)) u =
      (1/2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x)) k k

end ProjectiveTwistorEinsteinGerms.Cards
