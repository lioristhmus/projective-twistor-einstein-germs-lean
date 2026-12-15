module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Use the prescribed marked pivot and the actual radial frame to read
the joint spin coordinates on the correspondence. Their values at the
mark belong to the interior of the canonical hit chart. -/
def T_4_3_phase_spin_coordinates : Prop :=
  ∀ (g : MetricField) (r : ℝ) (F : Point → Matrix Index Index ℂ),
    0 < r → IsRadialFrameOn g r F →
    ∀ (z₀ : ℂ × ℂ) (V : Point × (ℂ × ℂ) → Point) (p : Index),
      V (0,z₀) p = 1 → (∀ j, ‖V (0,z₀) j‖ ≤ 1) →
      (∀ᶠ u in 𝓝 ((0 : Point),z₀), DifferentiableAt ℂ V u ∧
        metricPair (g u.1) (V u) (V u) = 0) →
      ∃ (c : Bool × Bool) (D : Point × (ℂ × ℂ) → ℂ × ℂ) (s : Point × (ℂ × ℂ) → ℂ),
        (p1Hat c.1,p1Hat c.2) = p ∧ ‖(D (0,z₀)).1‖ ≤ 1 ∧ ‖(D (0,z₀)).2‖ ≤ 1 ∧
        ∀ᶠ u in 𝓝 ((0 : Point),z₀), DifferentiableAt ℂ D u ∧ DifferentiableAt ℂ s u ∧
          s u ≠ 0 ∧ V u = s u • (F u.1).mulVec (nullDir c (D u))

end ProjectiveTwistorEinsteinGerms.Cards
