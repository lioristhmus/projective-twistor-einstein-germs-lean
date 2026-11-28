module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Internal auxiliary card (Proposition 4.2). The instantaneous direction of a short physical flight returns to
its initial cut. The angular label here is the chart representative of
the actual tangent vector of that flight. -/
def T_4_2_physical_sky_through_actual_flight : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (P : Type) (e : P ≃ Bool × Bool) (i : P) (φ : P → P → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    (IsHitTransition F γ T R e φ) →
    ∀ (w : Fin 5 → ℂ),
    (w ∈ canonChart R (e i)) →
    ∀ (t a : ℂ) (u : ℂ × ℂ),
    (‖t‖ < T) →
    (a ≠ 0) →
    (let c := e i;
    let b := hitBase c w;
    let k := canonDir F c w;
    let η := γ b k;
    let x := η t;
    let Q := skyFamily F γ T R e x c.1 c.2 u;
    ‖x‖ < R/5 → ‖u.1‖ < 5/4 → ‖u.2‖ < 5/4 → ‖-a*t‖ < T →
    deriv η t = a • (F x).mulVec (nullDir c u) →
    AtlasInChart (fun i j => hitOverlap F γ T R (e i) (e j)) Q i ∧ atlasCoord φ Q i = w)

end ProjectiveTwistorEinsteinGerms.Cards
