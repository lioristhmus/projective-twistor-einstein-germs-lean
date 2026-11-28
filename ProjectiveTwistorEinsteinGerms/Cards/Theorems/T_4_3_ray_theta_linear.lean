module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `θ = rayTheta A ξ x` (`θ(v) = ∂_v ξ + A(v) ξ`) is linear in `v`, hence
`θ(v) = Σ_b v^b θ(e_b)` in the marked coordinate basis. -/
def T_4_3_ray_theta_linear : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x v w : MPt) (c : ℂ),
    rayTheta A ξ x (v + w) = rayTheta A ξ x v + rayTheta A ξ x w ∧
    rayTheta A ξ x (c • v) = c • rayTheta A ξ x v ∧
    rayTheta A ξ x v = ∑ b, v b • rayTheta A ξ x (Pi.single b 1)

end ProjectiveTwistorEinsteinGerms.Cards
