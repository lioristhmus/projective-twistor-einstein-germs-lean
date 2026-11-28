module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open WithLp Set

/-- Use the *actual* geodesic and its tangent at each inverse time. Its whole
Hermitian sublevel lifts to one preconnected subset of the tangent bundle, containing
every buffered chart hit in that parent whose base lies in the Hermitian ball.
The domain and bounds are on the free-coordinate graph, before taking the sublevel. -/
def T_4_2_short_hit_plaque : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (x k : Point), ‖x‖ < R → ‖k‖ < K →
    ∀ (U : Set ℂ) (θ : ℂ → ℂ) (p : Index),
    Convex ℝ U → ContinuousOn θ U →
    (∀ u ∈ U, ‖θ u‖ < T ∧ γ x k (θ u) p = u) →
    let G := fun u => (toLp 2 (γ x k (θ u)) : EuclideanSpace ℂ Index)
    ∀ (V A : ℂ → EuclideanSpace ℂ Index) (a C Rp : ℝ),
    0 < a → 0 ≤ Rp → Rp * C ≤ a ^ 2 →
    (∀ u ∈ U, HasDerivAt G (V u) u ∧ HasDerivAt V (A u) u ∧
      a ≤ ‖V u‖ ∧ ‖A u‖ ≤ C ∧ ‖G u‖ ≤ Rp) →
    ∀ r : ℝ, 0 < r →
    let S := {u ∈ U | ‖G u‖ < r}
    let lift := fun u => (γ x k (θ u), deriv (γ x k) (θ u))
    IsPreconnected (lift '' S) ∧
    (∀ q ∈ lift '' S, ‖(toLp 2 q.1 : EuclideanSpace ℂ Index)‖ < r ∧
      ‖q.1‖ < r ∧ q.1 p ∈ S ∧ lift (q.1 p) = q) ∧
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ) (s : ℂ) (u : ℂ), u ∈ U →
      canonHitAt F γ T x k c w s (θ u) →
      ‖(toLp 2 (hitBase c w) : EuclideanSpace ℂ Index)‖ < r →
      (hitBase c w, s • canonDir F c w) ∈ lift '' S)

end ProjectiveTwistorEinsteinGerms.Cards
