module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The curvature of `D = d + A` as a commutator (manuscript 627–638): for a section `s` of the
frame (components `MPt → Fin 6 → ℂ`) that is `C²` at `x`, with `A` differentiable at `x`, and
`D_w s (y) = ∂_w s (y) + A_y(w) s(y)`, the commutator of covariant derivatives in constant
directions is the curvature: `D_v (D_w s) - D_w (D_v s) = F^D(v, w) s` at `x`. -/
def T_4_3_frame_curvature_commutator : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (s : MPt → (Fin 6 → ℂ)) (x : MPt),
    ContDiffAt ℂ 2 s x → (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    ∀ v w : MPt,
      (fderiv ℂ (fun y => fderiv ℂ s y w + fun l => ∑ k, A y l k w * s y k) x v +
          fun l => ∑ k, A x l k v * (fderiv ℂ s x w k + ∑ m, A x k m w * s x m)) -
        (fderiv ℂ (fun y => fderiv ℂ s y v + fun l => ∑ k, A y l k v * s y k) x w +
          fun l => ∑ k, A x l k w * (fderiv ℂ s x v k + ∑ m, A x k m v * s x m)) =
        (rayCurv A x v w).mulVec (s x)

end ProjectiveTwistorEinsteinGerms.Cards
