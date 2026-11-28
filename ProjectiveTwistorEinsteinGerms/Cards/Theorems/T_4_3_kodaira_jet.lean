module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Kodaira section of a `q`-fiber direction vanishes to first order (manuscript 613: "the
projected ray line is the kernel of its first-jet evaluation"). Let `q : M × ℂ² → ℂ⁵` be `C²`
at `(x, z)` (the chart coordinates of the sky family), `α` a one-form on `ℂ⁵` differentiable at
`q (x, z)`, and suppose every sky near `(x, z)` is Legendrian: `α(q p)(dq_p(0, w)) = 0` for all
`p` near `(x, z)` and all `w`. If `(v, w₀)` is killed by `dq_{(x,z)}`, then the Kodaira function
`z' ↦ α(q(x, z'))(∂_v q(x, z'))` vanishes at `z` together with its derivative. -/
def T_4_3_kodaira_jet : Prop :=
  ∀ (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (x : MPt)
    (z : ℂ × ℂ) (v : MPt) (w₀ : ℂ × ℂ),
    ContDiffAt ℂ 2 q (x, z) → DifferentiableAt ℂ α (q (x, z)) →
    (∀ᶠ p in nhds (x, z), ∀ w : ℂ × ℂ, α (q p) (fderiv ℂ q p (0, w)) = 0) →
    fderiv ℂ q (x, z) (v, w₀) = 0 →
    α (q (x, z)) (fderiv ℂ (fun x' => q (x', z)) x v) = 0 ∧
    ∀ w : ℂ × ℂ, fderiv ℂ (fun z' => α (q (x, z')) (fderiv ℂ (fun x' => q (x', z')) x v)) z w = 0

end ProjectiveTwistorEinsteinGerms.Cards
