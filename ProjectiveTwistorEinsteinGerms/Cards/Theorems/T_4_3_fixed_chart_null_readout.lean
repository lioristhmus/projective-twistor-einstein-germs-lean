module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Read the true null velocity in a prescribed spin chart
whose central component is nonzero. Keep its central normalized
angle and the actual central velocity factor. -/
def T_4_3_fixed_chart_null_readout : Prop :=
  ∀ (g : MetricField) (r : ℝ) (F : Point → Matrix Index Index ℂ),
    0 < r → IsRadialFrameOn g r F →
    ∀ (X V : (Fin 5 → ℂ) → Point) (y₀ : Fin 5 → ℂ),
      ∀ (c : Bool × Bool), X y₀ = 0 → V y₀ (p1Hat c.1,p1Hat c.2) ≠ 0 →
      (∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ X y ∧ DifferentiableAt ℂ V y ∧
        metricPair (g (X y)) (V y) (V y) = 0) →
      ∃ (z : (Fin 5 → ℂ) → ℂ × ℂ) (s : (Fin 5 → ℂ) → ℂ),
        s y₀ = V y₀ (p1Hat c.1,p1Hat c.2) ∧
        z y₀ = (V y₀ (p1Other c.1,p1Hat c.2) / s y₀,
          V y₀ (p1Hat c.1,p1Other c.2) / s y₀) ∧
        ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ z y ∧ DifferentiableAt ℂ s y ∧
          s y ≠ 0 ∧ V y = s y • (F (X y)).mulVec (nullDir c (z y))

end ProjectiveTwistorEinsteinGerms.Cards
