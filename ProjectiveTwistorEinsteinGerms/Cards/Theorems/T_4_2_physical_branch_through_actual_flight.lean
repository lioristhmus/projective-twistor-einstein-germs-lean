module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Internal auxiliary card (Proposition 4.2). The selected branch in the actual launch chart returns to the same
physical cut when initialized with the instantaneous direction. -/
def T_4_2_physical_branch_through_actual_flight : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (P : Type) (e : P ≃ Bool × Bool) (i : P) (w : Fin 5 → ℂ),
    (w ∈ canonChart R (e i)) →
    ∀ (t a : ℂ) (u : ℂ × ℂ),
    (‖t‖ < T) →
    (a ≠ 0) →
    (let c := e i;
    let b := hitBase c w;
    let k := canonDir F c w;
    let η := γ b k;
    let x := η t;
    ‖x‖ < R/5 → ‖u.1‖ < 5/4 → ‖u.2‖ < 5/4 → ‖-a*t‖ < T →
    deriv η t = a • (F x).mulVec (nullDir c u) →
    (skyBranch F γ T R x c u).1 = w)

end ProjectiveTwistorEinsteinGerms.Cards
