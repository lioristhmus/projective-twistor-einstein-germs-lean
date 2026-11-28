module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_object

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The ordered rulings of the central sky are `ℙ(S)` and `ℙ(S')` of the marking
(Proposition 4.2, manuscript 596–598; the last two conjuncts (R-a), (R-b) of `IsRayObject`).
Under `IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T`, `IsHitTransition F γ Tm r e φ`
and `g 0 = η`: at the central sky (`x = 0`) the contact Kodaira map of the Hilbert form
`hilbertForm g F e` along the sky family `skyFamily F γ Tm r e` is `v ↦ η(λ ⊗ π, v)` up to a
scalar absorbed in one factor, where fixing the point `(b, z₂)` of the second factor fixes a
nonzero `π` (for all `a, z₁` and charts `j` there is `λ`), and fixing `(a, z₁)` fixes a nonzero `λ`. -/
def T_4_2_ray_rulings : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ → g 0 = metric →
    (∀ (b : Bool) (z₂ : ℂ), ∃ π : Fin 2 → ℂ, π ≠ 0 ∧
      ∀ (a : Bool) (z₁ : ℂ) (j : ι),
        AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e 0 a b (z₁, z₂)) j →
        ∃ lam : Fin 2 → ℂ, ∀ v : MPt,
          skyKod φ (hilbertForm g F e) (skyFamily F γ Tm r e) 0 v a b (z₁, z₂) j =
            rayKodModel lam π v) ∧
    (∀ (a : Bool) (z₁ : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
      ∀ (b : Bool) (z₂ : ℂ) (j : ι),
        AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e 0 a b (z₁, z₂)) j →
        ∃ π : Fin 2 → ℂ, ∀ v : MPt,
          skyKod φ (hilbertForm g F e) (skyFamily F γ Tm r e) 0 v a b (z₁, z₂) j =
            rayKodModel lam π v)

end ProjectiveTwistorEinsteinGerms.Cards
