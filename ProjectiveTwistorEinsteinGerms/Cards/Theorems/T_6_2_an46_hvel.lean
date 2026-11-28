module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_conjugate_graph_clause_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Statement card: physical velocity match `hvel` along concrete rays (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §4.2, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields

/-- Physical velocity match `skyTwist • F(Γ τ)·nullDir = deriv Γ τ` along every concrete
physical ray on `ball 0 (4 * δ₁)` when `5076 * δ₁ ≤ T`. -/
def T_6_2_an46_hvel : Prop :=
  ∀ {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ}, IsHitFlowData g F γ ρ₀ R K T →
  ∀ (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt},
    O₀ = (fun i j => hitOverlap F γ T R (e i) (e j)) →
    φ₀ = hitTransition F γ T R e →
    Q₀ = skyFamily F γ T R e →
  ∀ (α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)) {δ₁ R₁ : ℝ},
    (∀ l, ∀ y ∈ V l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁) →
    (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
    δ₁ ≤ R → R₁ ≤ 65 / 64 → 18 * δ₁ < R / 5 → 5076 * δ₁ ≤ T →
    ∀ i j, ∀ z ∈ launchConjugateOverlap Y V O₀ φ₀ i j,
      ∀ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
      e i = (!A, !Bb) → IsTangentSkyGraph O₀ φ₀ α Q₀ i
        (storedMoser Y i false z) (!A) (!Bb) (an20PhysRay e F γ Y i z) w₀ e₀ f₀
        (Metric.ball (0 : ℂ) (4 * δ₁)) M →
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ s).1‖ < 5 / 4 ∧ ‖(w₀ s).2‖ < 5 / 4) →
      ∀ τ ∈ Metric.ball (0 : ℂ) (4 * δ₁),
      skyTwist F γ T R e φ₀ ((an20PhysRay e F γ Y i z) τ) (!A) (!Bb) (w₀ τ) i •
        (F ((an20PhysRay e F γ Y i z) τ)).mulVec (nullDir (!A, !Bb) (w₀ τ)) =
      deriv (an20PhysRay e F γ Y i z) τ

end ProjectiveTwistorEinsteinGerms.Cards
