module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open WithLp

/-- Four spatial coordinates give the uniform factor two between the two ball norms.
On an open free-coordinate graph, projection of the complex velocity is one. -/
def T_4_2_short_graph_coordinates : Prop :=
  ∀ (G : ℂ → EuclideanSpace ℂ (Fin 2 × Fin 2)) (U : Set ℂ) (p : Fin 2 × Fin 2),
    IsOpen U → (∀ u ∈ U, G u p = u) →
    ∀ u ∈ U, DifferentiableAt ℂ G u →
      ‖(G u).ofLp‖ ≤ ‖G u‖ ∧ ‖G u‖ ≤ 2 * ‖(G u).ofLp‖ ∧
      deriv G u p = 1 ∧ 1 ≤ ‖deriv G u‖

end ProjectiveTwistorEinsteinGerms.Cards
