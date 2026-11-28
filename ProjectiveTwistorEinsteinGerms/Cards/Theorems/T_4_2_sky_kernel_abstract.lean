module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Linear algebra of the `q`-fibers (Proposition 4.2): a surjective complex linear map
`L : MPt × ℂ² → ℂ⁵` (dimension `6 → 5`) whose kernel contains `(k, w₀)` with `k ≠ 0` has
kernel spanned by `(k, w₀)`. Hence `L (0, w) = 0` forces `w = 0`, and every kernel vector
`(v, w)` has `v` a multiple of `k`. -/
def T_4_2_sky_kernel_abstract : Prop :=
  ∀ (L : (MPt × (ℂ × ℂ)) →L[ℂ] (Fin 5 → ℂ)) (k : MPt) (w₀ : ℂ × ℂ),
    Function.Surjective L → L (k, w₀) = 0 → k ≠ 0 →
    (∀ w : ℂ × ℂ, L (0, w) = 0 → w = 0) ∧
    (∀ (v : MPt) (w : ℂ × ℂ), L (v, w) = 0 → ∃ a : ℂ, v = a • k)

end ProjectiveTwistorEinsteinGerms.Cards
