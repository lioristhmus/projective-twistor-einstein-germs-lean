module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_pregeodesic_leaf

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp


/-- The topological subspace of projective directions of a physical graph
has its free-coordinate topology, with inverse given by the base coordinate. -/
def T_4_2_short_plaque_homeomorphism : Prop :=
  ∀ (g : MetricField) (r δ : ℝ) (f : ℂ → Point) (θ : ℂ → ℂ) (p : Index),
    ContinuousOn (fun u => f (θ u)) (Metric.ball 0 δ) →
    ContinuousOn (fun u => deriv f (θ u)) (Metric.ball 0 δ) →
    (∀ u ∈ Metric.ball 0 δ, f (θ u) p = u ∧ deriv f (θ u) ≠ 0 ∧
      metricPair (g (f (θ u))) (deriv f (θ u)) (deriv f (θ u)) = 0) →
    let U := {u ∈ Metric.ball 0 δ | ‖(WithLp.toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)‖ < r}
    ∃ e : U ≃ₜ shortGraphPlaque g r δ f θ,
      (∀ u : U, shortRep (e u).val (f (θ u)) (deriv f (θ u))) ∧
      ∀ (P : shortGraphPlaque g r δ f θ) (x v : Point), shortRep P.val x v → (e.symm P).val = x p
end ProjectiveTwistorEinsteinGerms.Cards
