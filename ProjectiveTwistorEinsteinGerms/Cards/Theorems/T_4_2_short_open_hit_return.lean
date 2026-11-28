module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp

/-- A sky-branch hit actually starts the same ray through the original point on
its Hermitian graph plaque, with the reversed time and the projective velocity factor. -/
def T_4_2_short_open_hit_return : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (δ r : ℝ), 0 < δ → δ ≤ R → r ≤ δ/5 →
    ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
    ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r → ‖z.1‖ < 5/4 → ‖z.2‖ < 5/4 →
    ∀ (w : Fin 5 → ℂ) (s τ : ℂ), skyHits F γ T δ x c z w s τ →
    let p := (p1Hat c.1,p1Hat c.2)
    let f := γ (hitBase c w) (canonDir F c w)
    ∀ θ : ℂ → ℂ, (∀ u ∈ ball 0 δ, ‖θ u‖ < T/2 ∧ f (θ u) p = u) →
      x p ∈ ball 0 δ ∧ θ (x p) = -(s*τ) ∧
      f (θ (x p)) = x ∧ s • deriv f (θ (x p)) = (F x).mulVec (nullDir c z) ∧
      ‖(toLp 2 (f (θ (x p))) : EuclideanSpace ℂ Index)‖ < r

end ProjectiveTwistorEinsteinGerms.Cards
