module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The analytic core of 4.3 (i) (manuscript 617–640, R16–R22), with no geometry: let `A`,
`ιI`, `ξ`, `Hm` satisfy, at every point `x` near the mark: `ξ`, `A`, `Hm`, `ιI` complex
differentiable at `x`; `Hm x` symmetric with nonzero determinant; `(ιI x, ξ x)` with Gram
matrix `[[-Λ/3, 1], [1, 0]]` (both orders); `DH = 0` and `DI = 0` at `x` in every direction;
and the regular-normal conditions at `x`. Then the recovered metric `g = rayMetric A ξ Hm` has
entries analytic at the mark, is symmetric near the mark, and satisfies
`ricci g g⁻¹ = Λ g` near the mark. The value of `g` at the mark is not addressed. -/
def T_4_3_frame_einstein_local : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
    (∀ᶠ x in nhds (0 : MPt),
      DifferentiableAt ℂ ξ x ∧ (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) ∧
      (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) x) ∧ DifferentiableAt ℂ ιI x ∧
      (Hm x).transpose = Hm x ∧ (Hm x).det ≠ 0 ∧
      bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 ∧ bundleForm (Hm x) (ξ x) (ξ x) = 0 ∧
      bundleForm (Hm x) (ιI x) (ξ x) = 1 ∧ bundleForm (Hm x) (ξ x) (ιI x) = 1 ∧
      (∀ v : MPt,
        (∀ k l, fderiv ℂ (fun y => Hm y k l) x v =
          ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) ∧
        (∀ l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0)) ∧
      IsRegularNormalAt Λ A ιI ξ Hm x) →
    (∀ a b, AnalyticAt ℂ (fun x => rayMetric A ξ Hm x a b) 0) ∧
    (∀ᶠ x in nhds (0 : MPt), ∀ a b, rayMetric A ξ Hm x a b = rayMetric A ξ Hm x b a) ∧
    (∀ᶠ x in nhds (0 : MPt), ∀ b c,
      WaveMetricGeometry.ricci (rayMetric A ξ Hm)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) x b c =
        Λ * rayMetric A ξ Hm x b c)

end ProjectiveTwistorEinsteinGerms.Cards
