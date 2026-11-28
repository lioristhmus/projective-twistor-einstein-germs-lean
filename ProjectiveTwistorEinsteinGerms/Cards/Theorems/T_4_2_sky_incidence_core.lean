module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The sky incidence of the canonical ray geometry (Proposition 4.2, manuscript 596–598),
core form: from the frame and geodesic flow data, the hit chart atlas (`canonChart`,
`hitOverlap`, hit transitions `φ`), the Hilbert contact form and the contact line transitions
`hitContactScale`, the explicit sky family `skyFamily` is a sky incidence (`IsSkyIncidence`:
holomorphic atlas, contact structure, holomorphic family of embedded Legendrian `ℙ¹ × ℙ¹` with
contact line `𝒪(1,1)`, bijective contact Kodaira map, submersive `q`). Completeness is the
Kodaira bijection (reading H4); the identification with the universal family of Lemma D.1 is not
included. -/
def T_4_2_sky_incidence_core : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    IsSkyIncidence (fun i => canonChart r (e i)) (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
      (hilbertForm g F e) (hitContactScale F γ Tm e φ) (skyFamily F γ Tm r e)

end ProjectiveTwistorEinsteinGerms.Cards
