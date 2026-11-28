module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (Proposition 4.2). Reading a marked sky point in its given spin chart recovers its angular input.
The proof identifies the actual transition time as zero, including a change
from the representative selected by the normalized-angle convention. -/
def T_4_2_central_marked_sky_angle : Prop :=
  ∀ {ι : Type} (e : ι ≃ Bool × Bool) (j : ι) (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    (IsHitTransition F γ T R e φ) →
    ∀ (u : ℂ × ℂ),
    (AtlasInChart (fun i l => hitOverlap F γ T R (e i) (e l))
      (skyFamily F γ T R e 0 (e j).1 (e j).2 u) j) →
    (let w := atlasCoord φ (skyFamily F γ T R e 0 (e j).1 (e j).2 u) j
    hitBase (e j) w = 0 ∧ u = hitDir w)

end ProjectiveTwistorEinsteinGerms.Cards
