module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Coordinates of the canonical tractor in the supplied reconstruction frame.
The two scalar slots are sent to the scale plane with basis
`I + (Λ/6) X, X`, and the tangent slot is sent by the solder map. -/
def rayTractorSplit (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ιI ξ : MPt → (Fin 6 → ℂ)) (x : MPt) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l k =>
    let u : Fin 6 → ℂ := Pi.single k 1
    (u 0 • (ιI x + (Λ / 6) • ξ x) + rayTheta A ξ x (trMu u) + u 5 • ξ x) l

end ProjectiveTwistorEinsteinGerms.Cards
