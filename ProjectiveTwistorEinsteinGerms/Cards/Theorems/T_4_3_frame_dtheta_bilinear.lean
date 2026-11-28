module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `D_v θ(w) = ∂_v (θ(w)) + A(v) θ(w)` is bilinear in the constant directions `(v, w)`:
`D_v θ(w) = Σ_{a,b} v^a w^b D_{e_a} θ(e_b)`, when `ξ` is `C²` and `A` is differentiable at
`x`. -/
def T_4_3_frame_dtheta_bilinear : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x : MPt),
    ContDiffAt ℂ 2 ξ x → (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    ∀ v w : MPt,
      (fderiv ℂ (fun y => rayTheta A ξ y w) x v +
          fun l => ∑ k, A x l k v * rayTheta A ξ x w k) =
        ∑ a, ∑ b, (v a * w b) •
          (fderiv ℂ (fun y => rayTheta A ξ y (Pi.single b 1)) x (Pi.single a 1) +
            fun l => ∑ k, A x l k (Pi.single a 1) * rayTheta A ξ x (Pi.single b 1) k)

end ProjectiveTwistorEinsteinGerms.Cards
