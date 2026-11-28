module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_pregeodesic_leaf

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp


/-- A short pregeodesic arc is equivalently an immersed curve in the inner
null-direction bundle with horizontal velocity and covariant direction
derivative both along the projective null line. -/
def T_4_2_short_projective_arc : Prop :=
  ∀ (g : MetricField) (r : ℝ) (P Q : ShortDirection g r), shortPregeodesicArc g r P Q ↔
    ∃ (D : Set ℂ) (c k : ℂ → Point) (s t : ℂ), IsOpen D ∧ IsPreconnected D ∧ s ∈ D ∧ t ∈ D ∧
      (∀ u ∈ D, AnalyticAt ℂ c u ∧ AnalyticAt ℂ k u ∧ ‖(toLp 2 (c u) : EuclideanSpace ℂ Index)‖ < r ∧
        k u ≠ 0 ∧ metricPair (g (c u)) (k u) (k u) = 0 ∧ deriv c u ≠ 0 ∧
        (∃ a : ℂ, deriv c u = a • k u) ∧
        ∃ b : ℂ, deriv k u + christoffelAction g (c u) (deriv c u) (k u) = b • k u) ∧
      shortRep P (c s) (k s) ∧ shortRep Q (c t) (k t)
end ProjectiveTwistorEinsteinGerms.Cards
