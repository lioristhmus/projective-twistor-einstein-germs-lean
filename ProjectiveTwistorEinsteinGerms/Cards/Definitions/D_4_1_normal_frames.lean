module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

/-!
# Marked normal coordinates and radial frames on a ball (Proposition 4.1, manuscript 471–524)

`IsMarkedNormalEinsteinOn Λ g ρ`: on the ball of radius `ρ` the metric field `g` is
analytic, nondegenerate, symmetric, Einstein with constant `Λ`, and its coordinates are
geodesic normal: `Γ^m_{ab}(x) x^a x^b = 0` (every ray `t ↦ t v` is a geodesic), with the
fixed tangent form `η` at the mark.

`IsRadialFrameOn g ρ E`: `E` is an analytic tangent frame field on the same ball, equal to
the marked frame at the mark, `g`-orthonormal (`Eᵀ g E = η`) and parallel along every ray
(`∇_x E = 0`, i.e. `x^a ∂_a E + Γ(x)(x, E) = 0`). On a ball the spin lift of such a frame
with the identity lift at the mark is unique, so the frame carries the radial spin frame.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- `g` is a marked geodesic-normal Einstein metric (constant `Λ`) on the ball of radius `ρ`. -/
def IsMarkedNormalEinsteinOn (Λ : ℂ) (g : MetricField) (ρ : ℝ) : Prop :=
  0 < ρ ∧ g 0 = metric ∧
  ∀ x ∈ Metric.ball (0 : Point) ρ,
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
    (g x).det ≠ 0 ∧
    (∀ i j, g x i j = g x j i) ∧
    (∀ b c, WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x b c = Λ * g x b c) ∧
    ∀ m : Index, (∑ a : Index, ∑ b : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
        x a * x b) = 0

/-- `E` is a radially parallel `g`-orthonormal analytic frame on the ball of radius `ρ`,
equal to the marked frame at the mark. -/
def IsRadialFrameOn (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) : Prop :=
  E 0 = 1 ∧
  ∀ x ∈ Metric.ball (0 : Point) ρ,
    (∀ i k, AnalyticAt ℂ (fun y => E y i k) x) ∧
    (E x)ᵀ * g x * E x = metric ∧
    ∀ m k : Index,
      fderiv ℂ (fun y => E y m k) x x +
        ∑ a : Index, ∑ b : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
            x a * E x b k = 0

end ProjectiveTwistorEinsteinGerms.Cards
