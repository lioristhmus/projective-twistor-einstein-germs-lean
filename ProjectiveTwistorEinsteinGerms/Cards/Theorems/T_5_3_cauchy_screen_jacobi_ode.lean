module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_cauchy_screen_coordinate

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The actual covariant Jacobi equation projects to the metric screen
Jacobi ODE using the same parallel frame and primitive time. The contact
constraint removes the dual null coordinate of the variation. -/
def T_5_3_cauchy_screen_jacobi_ode : Prop :=
  ∀ (g : MetricField) (x k J B : ℂ → Point) (H : ℂ → Matrix Index Index ℂ) (T : ℝ),
    (∀ t : ℂ, ‖t‖ < T → (H t).col (0,0) = k t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (x t) * H t =
        Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) ∧
      ∀ i : Index, HasDerivAt (fun s => (H s).col i)
        (-christoffelAction g (x t) (k t) ((H t).col i)) t) →
    ∀ (t : ℂ),
    (‖t‖ < T) →
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) (x t)) →
    ((g (x t)).det ≠ 0) →
    (∀ᶠ y in 𝓝 (x t), ∀ i j, g y i j = g y j i) →
    (metricPair (g (x t)) (k t) (J t) = 0) →
    (HasDerivAt J (B t - christoffelAction g (x t) (k t) (J t)) t) →
    (let C := fun m => ∑ a, ∑ b, ∑ c, J t a * k t b * k t c * raisedCurvature g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (x t) a b c m
    HasDerivAt B (-(christoffelAction g (x t) (k t) (B t)) - C) t →
    let R := opticalScreenCurvature g (x t) (k t) ((H t).col ∘ fun i => (1,i))
    HasDerivAt (fun s => cauchyScreenCoordinate (H s) (J s))
      (cauchyScreenCoordinate (H t) (B t)) t ∧
    HasDerivAt (fun s => cauchyScreenCoordinate (H s) (B s))
      (-(R.mulVec (cauchyScreenCoordinate (H t) (J t)))) t)

end ProjectiveTwistorEinsteinGerms.Cards
