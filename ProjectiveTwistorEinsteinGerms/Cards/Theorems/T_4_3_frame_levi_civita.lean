module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The recovered connection is Levi-Civita (manuscript 625–633): in a reconstruction frame
with `DH = DI = 0` at `x`, N1 near `x`, N1–N3 at `x` (`IsRegularNormalAt`), a symmetric
nondegenerate frame Gram matrix and the `(I, X)` Gram matrix `[[-Λ/3, 1], [1, 0]]`, the
projected derivative `pr(D_v θ(w))` is `θ(Γ(v, w))`, where `Γ` are the coordinate Christoffel
symbols of the recovered metric `g = rayMetric A ξ Hm`:
`Γ(v, w)^m = Σ_{a,b} v^a w^b Γ^m_{ab}`. -/
def T_4_3_frame_levi_civita : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    ContDiffAt ℂ 2 ξ x → (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) x) → DifferentiableAt ℂ ιI x →
    (∀ v k l, fderiv ℂ (fun y => Hm y k l) x v =
      ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) →
    (∀ v l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0) →
    (∀ᶠ y in 𝓝 x, ∀ w, bundleForm (Hm y) (ιI y) (rayTheta A ξ y w) = 0 ∧
      bundleForm (Hm y) (ξ y) (rayTheta A ξ y w) = 0) →
    (Hm x).transpose = Hm x → (Hm x).det ≠ 0 →
    bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 → bundleForm (Hm x) (ξ x) (ξ x) = 0 →
    bundleForm (Hm x) (ιI x) (ξ x) = 1 → bundleForm (Hm x) (ξ x) (ιI x) = 1 →
    IsRegularNormalAt Λ A ιI ξ Hm x →
    ∀ v w : MPt,
      rayProj Λ (Hm x) (ιI x) (ξ x)
          (fderiv ℂ (fun y => rayTheta A ξ y w) x v +
            fun l => ∑ k, A x l k v * rayTheta A ξ x w k) =
        rayTheta A ξ x (fun m => ∑ a, ∑ b, v a * w b *
          connection (rayMetric A ξ Hm)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
            x a b m)

end ProjectiveTwistorEinsteinGerms.Cards
