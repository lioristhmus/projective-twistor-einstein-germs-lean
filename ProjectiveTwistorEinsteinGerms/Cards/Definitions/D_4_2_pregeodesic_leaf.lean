module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp

/-- Endpoints on a connected immersed holomorphic null pregeodesic inside the
inner Hermitian ball. Only the metric and its Levi-Civita connection enter. -/
def shortPregeodesicArc (g : MetricField) (r : ℝ) (P Q : ShortDirection g r) : Prop :=
  ∃ (D : Set ℂ) (c : ℂ → Point) (s t : ℂ), IsOpen D ∧ IsPreconnected D ∧ s ∈ D ∧ t ∈ D ∧
    (∀ u ∈ D, AnalyticAt ℂ c u ∧ ‖(toLp 2 (c u) : EuclideanSpace ℂ Index)‖ < r ∧
      deriv c u ≠ 0 ∧ metricPair (g (c u)) (deriv c u) (deriv c u) = 0 ∧
      ∃ accelCoeff : ℂ, deriv (deriv c) u + christoffelAction g (c u) (deriv c u) (deriv c u) = accelCoeff • deriv c u) ∧
    shortRep P (c s) (deriv c s) ∧ shortRep Q (c t) (deriv c t)
end ProjectiveTwistorEinsteinGerms.Cards
