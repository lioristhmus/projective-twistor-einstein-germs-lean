module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Inside an actual transverse incidence box every other regular
parametrization of the same fibre gives the same projected projective
velocity at its own point. -/
def T_4_3_common_plaque_velocity : Prop :=
  ∀ (q : Point × (ℂ × ℂ) → (Fin 5 → ℂ)) (p : Index)
    (e : OpenPartialHomeomorph (Point × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)),
    (∀ u, e u = (q u,u.1 p)) →
    ∀ (C : ℂ → Point) (Z : ℂ → ℂ × ℂ) (t : ℂ) (y : Fin 5 → ℂ),
      DifferentiableAt ℂ C t → deriv C t ≠ 0 →
      (∀ᶠ r in 𝓝 t, (C r,Z r) ∈ e.source ∧ q (C r,Z r) = y) →
      DifferentiableAt ℂ e.symm (y,C t p) →
      let X := fun r : ℂ => (e.symm (y,r)).1
      C t = X (C t p) ∧ deriv C t p ≠ 0 ∧
        deriv X (C t p) = (deriv C t p)⁻¹ • deriv C t

end ProjectiveTwistorEinsteinGerms.Cards

