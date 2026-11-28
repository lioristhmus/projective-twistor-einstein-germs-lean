module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set WithLp

/-- A single explicit free coordinate radius and acceleration bound work
for every metric, frame and flow with the same buffered flow data constants.
The inner graph sublevel is convex in each fiber. -/
def T_4_2_short_family_graph : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3*R ≤ T → R < ρ₀ →
    let d := T/32
    let C := 4*ρ₀/d^2
    let δ := min (min d R) ((1/72)/(C+1))
    0 < δ ∧ δ ≤ R ∧ 0 ≤ C ∧ (36*δ)*C < 1/2 ∧
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
    IsHitFlowData g F γ ρ₀ R K T → ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δ c →
    let p := (p1Hat c.1,p1Hat c.2)
    let f := γ (hitBase c w) (canonDir F c w)
    ∃ θ : ℂ → ℂ, θ 0 = 0 ∧ DifferentiableOn ℂ θ (ball 0 δ) ∧
      (∀ u ∈ ball 0 δ, ‖θ u‖ < T/2 ∧ f (θ u) p = u) ∧
      let G := fun u => (toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)
      (∀ u ∈ ball 0 δ, HasDerivAt G (deriv G u) u ∧
        HasDerivAt (deriv G) (deriv (deriv G) u) u ∧ 1 ≤ ‖deriv G u‖ ∧
        ‖deriv (deriv G) u‖ ≤ C ∧ ‖G u‖ ≤ 36*δ) ∧
      ∀ r : ℝ, 0 < r →
        let S := {u ∈ ball 0 δ | ‖G u‖ < r}
        let L := fun u => (f (θ u), deriv f (θ u))
        Convex ℝ S ∧ IsPreconnected (L '' S) ∧
        ∀ (b : Bool × Bool) (v : Fin 5 → ℂ) (s u : ℂ), u ∈ ball 0 δ →
          canonHitAt F γ T (hitBase c w) (canonDir F c w) b v s (θ u) →
          ‖(toLp 2 (hitBase b v) : EuclideanSpace ℂ Index)‖ < r →
          (hitBase b v, s • canonDir F b v) ∈ L '' S

end ProjectiveTwistorEinsteinGerms.Cards
