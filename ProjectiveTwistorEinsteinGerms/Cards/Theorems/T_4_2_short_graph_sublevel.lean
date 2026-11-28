module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On a convex free-coordinate parent, complex velocity and acceleration bounds make
every positive-radius Hermitian graph sublevel convex and hence preconnected. -/
def T_4_2_short_graph_sublevel : Prop :=
  ∀ (G V A : ℂ → EuclideanSpace ℂ (Fin 2 × Fin 2)) (U : Set ℂ) (a C R : ℝ),
    Convex ℝ U → 0 < a → 0 ≤ R → R * C ≤ a ^ 2 →
    (∀ u ∈ U, HasDerivAt G (V u) u ∧ HasDerivAt V (A u) u ∧
      a ≤ ‖V u‖ ∧ ‖A u‖ ≤ C ∧ ‖G u‖ ≤ R) →
    ∀ r : ℝ, 0 < r →
      Convex ℝ {u ∈ U | ‖G u‖ < r} ∧ IsPreconnected {u ∈ U | ‖G u‖ < r}

end ProjectiveTwistorEinsteinGerms.Cards
