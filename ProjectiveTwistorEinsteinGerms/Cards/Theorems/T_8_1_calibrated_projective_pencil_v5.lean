module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology Matrix

/-- Proposition 8.1, lines 1547–1557 and D.8, lines 3463–3487.
Complete the represented comparison in the actual rank-six bundle.
Homogeneous coordinates are nonzero pairs modulo simultaneous scaling.
The evaluation of the retained section is the second coordinate, including
at infinity. In a normalized Wronskian frame the initialized root of the
inverse clock derivative is that evaluation, with the target clock tested
in the pulled-back ray frame. This statement works for every such frame. -/
def T_8_1_calibrated_projective_pencil_v5 : Prop :=
  ∀ {ι κ : Type} {l : ℂ} (S : RayTuple ι) (T : RayTuple κ)
    (h : RayHom ι κ) V W R U,
    IsRayObjectT l S → IsRayObjectT l T → IsRayComparisonT S T h →
    IsContactDualTranslation S V R → IsContactDualTranslation T W U →
    ∀ i j i' j' P B Q,
      IsCalibratedChartTransition S V R i i' P →
      IsProp81ChartComparison S T V R W U h i' j' B →
      IsCalibratedChartTransition T W U j j' Q →
      let A := (P.comp B).comp Q.inverse
      ∀ z ∈ A.ray.source,
      let w := A.ray z
      let d := A.unit z
      let u := A.shift z
      let J := (r4G T j j' w)⁻¹ * (h.2.2.2.2.2 i' j' (P.ray z) * r4G S i i' z)
      let L := fun v : ℂ × ℂ => (d⁻¹ * v.1 + u * v.2, v.2)
      let M := fun v : ℂ × ℂ => (d * (v.1 - u * v.2), v.2)
      let X := fun v : ℂ × ℂ => v.2 • r4Y S i z + v.1 • R i z
      let Y := fun v : ℂ × ℂ => v.2 • r4Y T j w + v.1 • U j w
      d ≠ 0 ∧ J.det ≠ 0 ∧ J.transpose * r4H T j w * J = r4H S i z ∧
      J.mulVec (r4I S i z) = r4I T j w ∧
      J⁻¹.mulVec (r4I T j w) = r4I S i z ∧
      bundleForm (r4H S i z) (r4I S i z) (r4I S i z) = -l / 3 ∧
      bundleForm (r4H T j w) (r4I T j w) (r4I T j w) = -l / 3 ∧
      (∀ v, M (L v) = v ∧ L (M v) = v ∧
        (∀ c : ℂ, L (c • v) = c • L v ∧ M (c • v) = c • M v) ∧
        (v ≠ 0 → L v ≠ 0 ∧ M v ≠ 0 ∧ X v ≠ 0 ∧ Y v ≠ 0) ∧
        J.mulVec (X v) = Y (L v) ∧ J⁻¹.mulVec (Y v) = X (M v) ∧
        bundleForm (r4H S i z) (r4I S i z) (X v) = v.2 ∧
        bundleForm (r4H T j w) (r4I T j w) (Y (L v)) = v.2) ∧
      ∀ s t : ℂ → ℂ, s 0 ≠ 0 →
        (∀ᶠ a in 𝓝 (0 : ℂ), DifferentiableAt ℂ s a ∧ DifferentiableAt ℂ t a ∧
          s a * deriv t a - t a * deriv s a = 1) →
        let τ := fun a => t a / s a
        let τ' := fun a => (L (t a,s a)).1 / (L (t a,s a)).2
        (∀ᶠ a in 𝓝 (0 : ℂ), deriv τ a = (s a ^ 2)⁻¹ ∧
          d * deriv τ' a = (s a ^ 2)⁻¹ ∧
          bundleForm (r4H T j w) (r4I T j w) (Y (L (t a,s a))) = s a) ∧
        ∀ σ : ℂ → ℂ, ContinuousAt σ 0 → σ 0 = s 0 →
          (∀ᶠ a in 𝓝 (0 : ℂ), σ a ^ 2 = (d * deriv τ' a)⁻¹) → σ =ᶠ[𝓝 0] s

end ProjectiveTwistorEinsteinGerms.Cards
end
