module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric

/-- A bounded, holomorphic four-component free graph has a uniform Hermitian
acceleration bound on the concentric disc of one quarter the parent radius. -/
def T_4_2_short_graph_cauchy : Prop :=
  ∀ (G : ℂ → EuclideanSpace ℂ (Fin 2 × Fin 2)) (d M : ℝ), 0 < d → 0 ≤ M →
    DifferentiableOn ℂ G (ball 0 (4 * d)) →
    (∀ u ∈ ball 0 (4 * d), ‖(G u).ofLp‖ ≤ M) →
    ∀ u ∈ ball 0 d, HasDerivAt G (deriv G u) u ∧
      HasDerivAt (deriv G) (deriv (deriv G) u) u ∧ ‖deriv (deriv G) u‖ ≤ 4 * M / d ^ 2

end ProjectiveTwistorEinsteinGerms.Cards
