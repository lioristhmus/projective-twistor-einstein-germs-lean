module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The middle curvature (manuscript 633–638): if near `x` the connection formula holds with
the coordinate Christoffel symbols `Γ` of the recovered metric `g = rayMetric A ξ Hm`,
`D_w θ(u) = θ(Γ(w, u)) - g(w, u) I - (Λ/3) g(w, u) X`, and `DI = 0` at `x`, then
`pr(F^D(v, w) θ(u)) = θ(R(v, w)u - (Λ/3)(g(w, u) v - g(v, u) w))` at `x`, where
`R(v, w)u^m = Σ v^a w^b u^c R^m_{c a b}` is the raised coordinate curvature of `g`
(`raisedCurvature g g⁻¹ x a b c m`). Regularity: `θ(u)` is `C²`, `A`, `Γ`, `g`, `ιI`, `ξ`
are differentiable at `x`; the `(I, X)` Gram matrix is `[[-Λ/3, 1], [1, 0]]` and N1 holds at
`x`. -/
def T_4_3_frame_middle_curvature : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    (∀ u, ContDiffAt ℂ 2 (fun y => rayTheta A ξ y u) x) →
    (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    (∀ a b m, DifferentiableAt ℂ (fun y => connection (rayMetric A ξ Hm)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) y a b m) x) →
    (∀ a b, DifferentiableAt ℂ (fun y => rayMetric A ξ Hm y a b) x) →
    DifferentiableAt ℂ ιI x → DifferentiableAt ℂ ξ x →
    (∀ v l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0) →
    (∀ᶠ y in 𝓝 x, ∀ w u : MPt,
      (fderiv ℂ (fun y' => rayTheta A ξ y' u) y w +
          fun l => ∑ k, A y l k w * rayTheta A ξ y u k) =
        rayTheta A ξ y (fun m => ∑ a, ∑ b, w a * u b *
          connection (rayMetric A ξ Hm)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
            y a b m) -
          metricPair (rayMetric A ξ Hm y) w u • ιI y -
          ((Λ / 3) * metricPair (rayMetric A ξ Hm y) w u) • ξ y) →
    bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 → bundleForm (Hm x) (ξ x) (ξ x) = 0 →
    bundleForm (Hm x) (ιI x) (ξ x) = 1 → bundleForm (Hm x) (ξ x) (ιI x) = 1 →
    (∀ v, bundleForm (Hm x) (ιI x) (rayTheta A ξ x v) = 0 ∧
      bundleForm (Hm x) (ξ x) (rayTheta A ξ x v) = 0) →
    ∀ v w u : MPt,
      rayProj Λ (Hm x) (ιI x) (ξ x) ((rayCurv A x v w).mulVec (rayTheta A ξ x u)) =
        rayTheta A ξ x (fun m =>
          (∑ a, ∑ b, ∑ c, v a * w b * u c *
            raisedCurvature (rayMetric A ξ Hm)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
              x a b c m) -
          (Λ / 3) * (metricPair (rayMetric A ξ Hm x) w u * v m -
            metricPair (rayMetric A ξ Hm x) v u * w m))

end ProjectiveTwistorEinsteinGerms.Cards
