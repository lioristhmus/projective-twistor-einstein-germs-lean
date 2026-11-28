module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric


/-- A common radius, chosen before the metric, gives each whole short-flow class
a single convex complex chart with holomorphic base and parallel null representative. -/
def T_4_2_family_whole_integral_chart : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3*R ≤ T → R < ρ₀ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point), IsHitFlowData g F γ ρ₀ R K T → ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ P : ShortDirection g r,
      ∃ (U : Set ℂ) (p : Index) (c k : ℂ → Point), IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧
        ∃ e : U ≃ₜ {Q : ShortDirection g r | shortFlowRelated g γ r R K T P Q},
          (∀ u : U, shortRep (e u).val (c u) (k u)) ∧
          (∀ u ∈ U, AnalyticAt ℂ c u ∧ AnalyticAt ℂ k u ∧ c u p = u ∧ deriv c u p = 1 ∧
            ‖(WithLp.toLp 2 (c u) : EuclideanSpace ℂ Index)‖ < r ∧ deriv c u ≠ 0 ∧
            k u ≠ 0 ∧ metricPair (g (c u)) (k u) (k u) = 0 ∧
            (∃ a : ℂ, deriv c u = a • k u) ∧
            deriv k u + christoffelAction g (c u) (deriv c u) (k u) = 0) ∧
          ∀ u : U, ∀ x v, shortRep (e u).val x v → x p = u.val
end ProjectiveTwistorEinsteinGerms.Cards
