module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient

/-!
# Appendix E.2. A common short-leaf radius for jointly holomorphic hit and graph maps

Take the initialized coordinates in both charts as input, with the free-coordinate
identity on the smaller parent. The radius is chosen after all derivative bounds.
The sublevel is convex even for a transverse value which gives an empty sublevel.
This analytic step is independent of the field equations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix

/-- Common spacetime, angular and transverse margins and convexity on a neighborhood
of the retained compactum, for the given family of graphs and hits. -/
def T_e_2_uniform_convex_graphs_v1 : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (V K : Set P) (s t : ℝ)
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsOpen V → IsCompact K → K ⊆ V → 0 < t → 4 * t ≤ s →
    (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
      (V ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) →
    (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
      (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ
        {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2}))) →
    (∀ b ∈ V, ∀ a, ∀ ζ ∈ ball (0 : ℂ) (7 / 2), H b a (0, ζ) = ![0, 0, ζ]) →
    (∀ b ∈ V, ∀ a, ∀ z : Fin 3 → ℂ, ‖z 0‖ < t → ‖z 1‖ < t → ‖z 2‖ < 2 →
      Γ b a 0 z = alphaSection a z ∧
      ∀ y ∈ ball (0 : Fin 2 → ℂ) t, alphaFree a (Γ b a y z).1 = y) →
    ∃ (U : Set P) (r M : ℝ),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧ 0 < r ∧ 1 ≤ M ∧ 2 * r ≤ t / 2 ∧
      (M + 1) * r ≤ t / 2 ∧ M * r < 1 / 16 ∧
      ∀ b ∈ U, ∀ a,
        (∀ x : Point, ‖x‖ ≤ t / 2 → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 →
          ‖H b a (x, ζ) - ![0, 0, ζ]‖ ≤ M * ‖x‖) ∧
        ∀ z : Fin 3 → ℂ, ‖z 0‖ < (M + 1) * r → ‖z 1‖ < (M + 1) * r → ‖z 2‖ < 3 / 2 →
          (∀ y ∈ ball (0 : Fin 2 → ℂ) (2 * r), (Γ b a y z).1 ∈ ball (0 : Point) t ∧
            ‖(Γ b a y z).2 - z 2‖ < 1 / 16) ∧
          Convex ℝ {y ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
            ‖(WithLp.toLp 2 (Γ b a y z).1 : EuclideanSpace ℂ Index)‖ < r} ∧
          IsPreconnected {y ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
            ‖(WithLp.toLp 2 (Γ b a y z).1 : EuclideanSpace ℂ Index)‖ < r}

end ProjectiveTwistorEinsteinGerms.Cards
