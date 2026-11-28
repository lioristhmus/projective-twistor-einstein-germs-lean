module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The actual metric curvature with its last slot lowered, evaluated on four
tangent vectors using the manuscript's convention g(R(v,w)z,h). -/
def opticalMetricRiemann (g : MetricField) (x v w z h : Point) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, v a * w b * z c * h d *
    curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c d

/-- The screen tidal matrix in a normalized frame, with input column j and output row i. -/
def opticalScreenCurvature (g : MetricField) (x k : Point) (E : Fin 2 → Point) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => opticalMetricRiemann g x (E j) k k (E i)

end ProjectiveTwistorEinsteinGerms.Cards
