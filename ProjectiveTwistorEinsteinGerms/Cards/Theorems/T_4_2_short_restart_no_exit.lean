module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set WithLp

/-- A geodesic restarted with any nonzero affine scaling on an inner plaque stays
on that plaque for its entire connected time set over the inner ball. No bound
on the composite time is assumed. The position and the rescaled velocity agree. -/
def T_4_2_short_restart_no_exit : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (x k : Point) (p : Index), ‖x‖ < R → ‖k‖ < K → 1/50 < ‖k p‖ →
    ∀ (δ r : ℝ) (θ : ℂ → ℂ), r ≤ δ → r ≤ R →
    (∀ u ∈ ball 0 δ, ‖θ u‖ < T/2 ∧ γ x k (θ u) p = u) →
    ∀ (u₀ : ℂ), u₀ ∈ ball 0 δ →
    let f := γ x k
    let y := f (θ u₀)
    ‖(toLp 2 y : EuclideanSpace ℂ Index)‖ < r →
    ∀ (a : ℂˣ), ‖(a:ℂ) • deriv f (θ u₀)‖ < K →
    let h := γ y ((a:ℂ) • deriv f (θ u₀))
    ∀ D : Set ℂ, IsPreconnected D → 0 ∈ D →
    (∀ t ∈ D, ‖t‖ < T ∧ ‖(toLp 2 (h t) : EuclideanSpace ℂ Index)‖ < r) →
    ∀ t ∈ D, h t p ∈ ball 0 δ ∧ θ u₀ + (a:ℂ)*t = θ (h t p) ∧
      h t = f (θ (h t p)) ∧ deriv h t = (a:ℂ) • deriv f (θ (h t p))

end ProjectiveTwistorEinsteinGerms.Cards
