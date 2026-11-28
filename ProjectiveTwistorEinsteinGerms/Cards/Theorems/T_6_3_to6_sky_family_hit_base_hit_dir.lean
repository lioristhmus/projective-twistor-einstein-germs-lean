module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Statement of `to6_skyFamily_hitBase_hitDir`. -/
def T_6_3_to6_sky_family_hit_base_hit_dir : Prop :=
  ∀ {g : MetricField}, ∀ {F : Point → Matrix Index Index ℂ}, ∀ {γ : Point → Point → ℂ → Point}, ∀ {ρ₀ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, ∀ {r : ℝ}, ∀ {Tm : ℝ}, ∀ {ι : Type}, ∀ {e : ι ≃ Bool × Bool}, ∀ {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}, (IsHitFlowData g F γ ρ₀ R K T) → (0 < r) → (r ≤ R) → (3 * r ≤ Tm) → (Tm ≤ T) → (IsHitTransition F γ Tm r e φ) → ∀ (i : ι), ∀ {m : Fin 5 → ℂ}, (‖hitBase (e i) m‖ < r / 5) → (‖m 3‖ < 5 / 4) → (‖m 4‖ < 5 / 4) → AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)) i ∧
      atlasCoord φ (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)) i =
        m

end ProjectiveTwistorEinsteinGerms.Cards
