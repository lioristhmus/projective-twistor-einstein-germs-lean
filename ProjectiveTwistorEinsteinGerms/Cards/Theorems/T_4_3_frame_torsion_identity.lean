module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The torsion identity of Proposition 4.3 (manuscript 627–631): for `D = d + A` and
`θ(w) = D_w X` (`X = Σ ξ_k E_k`), `D_v θ(w) - D_w θ(v) = F^D(v, w) X` (constant directions
`v, w`), when `ξ` is `C²` and `A` is differentiable at `x`. -/
def T_4_3_frame_torsion_identity : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x : MPt),
    ContDiffAt ℂ 2 ξ x → (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    ∀ v w : MPt,
      (fderiv ℂ (fun y => rayTheta A ξ y w) x v +
          fun l => ∑ k, A x l k v * rayTheta A ξ x w k) -
        (fderiv ℂ (fun y => rayTheta A ξ y v) x w +
          fun l => ∑ k, A x l k w * rayTheta A ξ x v k) =
        (rayCurv A x v w).mulVec (ξ x)

end ProjectiveTwistorEinsteinGerms.Cards
