module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

/-- Scalar products of two vectors perpendicular to the actual null
velocity are computed by the two screen coordinates of the same null
frame. The dual null component vanishes for both vectors. -/
def T_5_3_metric_pair_in_one_screen : Prop :=
  ∀ (g : MetricField) (x : Point) (H : Matrix Index Index ℂ),
    (H.det ≠ 0) →
    (H.transpose * g x * H =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0)) →
    ∀ (p n : Point),
    (metricPair (g x) (H.col (0,0)) p = 0) →
    (metricPair (g x) (H.col (0,0)) n = 0) →
    (metricPair (g x) p n =
    ∑ j : Fin 2, (H⁻¹.mulVec p) (1,j) * (H⁻¹.mulVec n) (1,j))

end ProjectiveTwistorEinsteinGerms.Cards
