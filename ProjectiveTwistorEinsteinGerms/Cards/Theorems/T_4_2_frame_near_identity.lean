module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Radially parallel orthonormal frame close to the marked frame (manuscript 473, 526, 581). If `g`
is analytic, symmetric and nondegenerate on the ball of radius `ρ₀ > 0` with `g 0 = η`, then for
every `ε > 0` there are `0 < R < ρ₀` and a frame field `F` with `IsRadialFrameOn g R F` whose
entries and the entries of its inverse are within `ε` of those of the identity on the ball of
radius `R`. -/
def T_4_2_frame_near_identity : Prop :=
  ∀ (g : MetricField) (ρ₀ : ℝ), 0 < ρ₀ → g 0 = metric →
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (R : ℝ) (F : Point → Matrix Index Index ℂ), 0 < R ∧ R < ρ₀ ∧ IsRadialFrameOn g R F ∧
        ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
          ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε ∧
          ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε

end ProjectiveTwistorEinsteinGerms.Cards
