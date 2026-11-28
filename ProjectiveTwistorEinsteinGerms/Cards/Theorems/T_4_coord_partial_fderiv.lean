module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- The library's coordinate-line derivative `coordPartial i f x` (the derivative of
`t ↦ f(x + t e_i)` at `0`) of a function differentiable at `x` is its Fréchet derivative in
the direction `e_i`; hence `fderiv f x v = Σ_i v^i ∂_i f(x)`. -/
def T_4_coord_partial_fderiv : Prop :=
  ∀ (f : Point → ℂ) (x : Point), DifferentiableAt ℂ f x →
    (∀ i, coordPartial i f x = fderiv ℂ f x (Pi.single i 1)) ∧
    ∀ v : Point, fderiv ℂ f x v = ∑ i, v i * coordPartial i f x

end ProjectiveTwistorEinsteinGerms.Cards
