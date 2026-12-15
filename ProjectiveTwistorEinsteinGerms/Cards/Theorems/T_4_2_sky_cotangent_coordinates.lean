module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cotangent transition in the two standard spin coordinate inversions,
in the frames with the sign of the inverted differential absorbed. -/
def T_4_2_sky_cotangent_coordinates : Prop :=
  ∀ (z : ℂ × ℂ) (μ ν : ℂ) (l l' : (ℂ × ℂ) →ₗ[ℂ] ℂ), μ ≠ 0 → ν ≠ 0 →
    let e₁ : ℂ × ℂ := (1,0)
    let e₂ : ℂ × ℂ := (0,1)
    (z.1 ≠ 0 → μ = z.1⁻¹ * ν →
      (∀ t, l t = l' (fderiv ℂ (fun y : ℂ × ℂ => (y.1⁻¹,y.2)) z t)) →
      l e₁ / μ = z.1⁻¹ * (-(l' e₁ / ν)) ∧ l e₂ / μ = z.1 * (l' e₂ / ν)) ∧
    (z.2 ≠ 0 → μ = z.2⁻¹ * ν →
      (∀ t, l t = l' (fderiv ℂ (fun y : ℂ × ℂ => (y.1,y.2⁻¹)) z t)) →
      l e₁ / μ = z.2 * (l' e₁ / ν) ∧ l e₂ / μ = z.2⁻¹ * (-(l' e₂ / ν)))
end ProjectiveTwistorEinsteinGerms.Cards
