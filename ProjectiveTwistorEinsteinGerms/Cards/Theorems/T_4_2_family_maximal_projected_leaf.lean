module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology WithLp


/-- With common buffered flow constants, one inner radius works for every
metric and every direction: its short-flow class is the greatest connected
integral leaf for the projected null-direction equations. -/
def T_4_2_family_maximal_projected_leaf : Prop :=
  ∀ (ρ R K T : ℝ), 0 < R → 3*R ≤ T → R < ρ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point), IsHitFlowData g F γ ρ R K T → ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ P : ShortDirection g r,
    let integral := fun S : Set (ShortDirection g r) =>
      IsPreconnected S ∧ ∀ y : S,
        ∃ (V : Set ℂ) (c k : ℂ → Point) (e : V → S), IsOpen V ∧ IsPreconnected V ∧
          Topology.IsOpenEmbedding e ∧ y ∈ Set.range e ∧
          (∀ t : V, shortRep (e t).val (c t) (k t)) ∧
          ∀ u ∈ V, AnalyticAt ℂ c u ∧ AnalyticAt ℂ k u ∧
            ‖(toLp 2 (c u) : EuclideanSpace ℂ Index)‖ < r ∧ k u ≠ 0 ∧
            metricPair (g (c u)) (k u) (k u) = 0 ∧ deriv c u ≠ 0 ∧
            (∃ a : ℂ, deriv c u = a • k u) ∧
            ∃ b : ℂ, deriv k u + christoffelAction g (c u) (deriv c u) (k u) = b • k u
    IsGreatest {S | P ∈ S ∧ integral S} {Q | shortFlowRelated g γ r R K T P Q}
end ProjectiveTwistorEinsteinGerms.Cards
