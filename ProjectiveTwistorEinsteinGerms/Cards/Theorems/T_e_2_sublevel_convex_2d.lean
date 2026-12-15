module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Strict sublevel convexity in two complex variables (Appendix E.2, eq:gg-penrose-whole-parent-convexity)

Two-dimensional analogue of `T_4_2_short_graph_sublevel`: if `G : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2 × Fin 2)`
is analytic on a convex open parent `U ⊆ ℂ²` with lower bound `‖DG(u) v‖ ≥ a ‖v‖₂`, upper norm
bound `‖G(u)‖ ≤ R`, second-derivative bound `‖D²G(u)(v, v)‖ ≤ C ‖v‖₂²`, and `R * C ≤ a²`,
then every positive-radius Hermitian sublevel `{u ∈ U | ‖G u‖ < r}` is convex and preconnected.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On a convex open parent in `ℂ²`, analytic first- and second-derivative bounds make every
positive-radius Hermitian sublevel convex and preconnected. -/
def T_e_2_sublevel_convex_2d : Prop :=
  ∀ (G : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2 × Fin 2)) (U : Set (Fin 2 → ℂ)) (a C R : ℝ),
    IsOpen U → Convex ℝ U → 0 < a → 0 ≤ R → R * C ≤ a ^ 2 →
    AnalyticOnNhd ℂ G U →
    (∀ u ∈ U, ‖G u‖ ≤ R ∧
      (∀ v : Fin 2 → ℂ, a * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖fderiv ℂ G u v‖) ∧
      (∀ v : Fin 2 → ℂ,
        ‖fderiv ℂ (fderiv ℂ G) u v v‖ ≤ C * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ^ 2)) →
    ∀ r : ℝ, 0 < r →
      Convex ℝ {u ∈ U | ‖G u‖ < r} ∧ IsPreconnected {u ∈ U | ‖G u‖ < r}

end ProjectiveTwistorEinsteinGerms.Cards
