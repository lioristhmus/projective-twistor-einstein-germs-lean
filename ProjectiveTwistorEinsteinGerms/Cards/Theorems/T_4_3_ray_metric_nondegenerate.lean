module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The recovered metric `g(v, w) = H(θ(v), θ(w))` is symmetric and nondegenerate at `x`
(manuscript 617, 625: `H|_{W_scr}` and `g` are nondegenerate) when the frame Gram matrix
`Hm x` is symmetric and nondegenerate, the Gram matrix of `(I, X)` is `[[-Λ/3, 1], [1, 0]]`,
and `θ` is injective with values `H`-orthogonal to `I` and `X` (N1). -/
def T_4_3_ray_metric_nondegenerate : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    (Hm x).transpose = Hm x → (Hm x).det ≠ 0 →
    bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 → bundleForm (Hm x) (ξ x) (ξ x) = 0 →
    bundleForm (Hm x) (ιI x) (ξ x) = 1 → bundleForm (Hm x) (ξ x) (ιI x) = 1 →
    Function.Injective (rayTheta A ξ x) →
    (∀ v, bundleForm (Hm x) (ιI x) (rayTheta A ξ x v) = 0 ∧
      bundleForm (Hm x) (ξ x) (rayTheta A ξ x v) = 0) →
    (∀ a b, rayMetric A ξ Hm x a b = rayMetric A ξ Hm x b a) ∧ (rayMetric A ξ Hm x).det ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
