module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The full null-frame expansion of the true raised geodesic curvature and
the dual null component of a vector, prior to the restriction to the screen. -/
def T_5_3_tidal_frame_full : Prop :=
  ∀ (g : MetricField) (x : Point) (H : Matrix Index Index ℂ), H.det ≠ 0 →
    H.transpose * g x * H =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) →
    let k := H.col (0,0)
    ∀ (u : Point), metricPair (g x) k u = (H⁻¹.mulVec u) (0,1) ∧
      ∀ i : Fin 2,
      (H⁻¹.mulVec (fun m => ∑ a, ∑ b, ∑ c, u a*k b*k c*raisedCurvature g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c m)) (1,i) =
      ∑ l : Index, (H⁻¹.mulVec u) l * opticalMetricRiemann g x (H.col l) k k (H.col (1,i))

end ProjectiveTwistorEinsteinGerms.Cards
