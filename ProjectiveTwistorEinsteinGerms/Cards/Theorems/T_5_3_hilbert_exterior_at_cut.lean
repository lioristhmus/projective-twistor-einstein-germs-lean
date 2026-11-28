module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology

/-- The exterior derivative of the Hilbert form on the actual cut reads the
actual initial position and covariant velocity of the physical variation.
The cut's position extraction is linear, and the remaining Christoffel
term cancels by torsion-freeness at this actual metric point. -/
def T_5_3_hilbert_exterior_at_cut : Prop :=
  ∀ {P : Type} (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (e : P ≃ Bool × Bool) (i : P) (w : Fin 5 → ℂ),
    (w ∈ canonChart R (e i)) →
    (DifferentiableAt ℂ (canonDir F (e i)) w) →
    ∀ (v u : Fin 5 → ℂ),
    (let c := e i
    let p := hitBase c
    let x := p w
    let k := canonDir F c w
    let n := fun v => fderiv ℂ (canonDir F c) w v + christoffelAction g x (p v) k
    formDeriv (hilbertForm g F e i) w v u =
      metricPair (g x) (n v) (p u) - metricPair (g x) (n u) (p v))

end ProjectiveTwistorEinsteinGerms.Cards
