module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The screen `W_scr = (ℂ I + ℂ X)^⊥` is the image of `θ` (manuscript 617): if the Gram matrix
of `(I, X)` is `[[-Λ/3, 1], [1, 0]]` and `θ = rayTheta A ξ x` is injective with values
`H`-orthogonal to `I` and `X` (N1), then `rayProj` lands in `W_scr` and every vector of the
form `rayProj u` is `θ(v)` for some `v` (dimension count `6 - 2 = 4`). -/
def T_4_3_screen_decomposition : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 → bundleForm (Hm x) (ξ x) (ξ x) = 0 →
    bundleForm (Hm x) (ιI x) (ξ x) = 1 → bundleForm (Hm x) (ξ x) (ιI x) = 1 →
    Function.Injective (rayTheta A ξ x) →
    (∀ v, bundleForm (Hm x) (ιI x) (rayTheta A ξ x v) = 0 ∧
      bundleForm (Hm x) (ξ x) (rayTheta A ξ x v) = 0) →
    ∀ u : Fin 6 → ℂ,
      bundleForm (Hm x) (ιI x) (rayProj Λ (Hm x) (ιI x) (ξ x) u) = 0 ∧
      bundleForm (Hm x) (ξ x) (rayProj Λ (Hm x) (ιI x) (ξ x) u) = 0 ∧
      ∃ v : MPt, rayProj Λ (Hm x) (ιI x) (ξ x) u = rayTheta A ξ x v

end ProjectiveTwistorEinsteinGerms.Cards
