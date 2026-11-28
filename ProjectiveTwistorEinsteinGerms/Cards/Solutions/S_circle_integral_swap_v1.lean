module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_swap
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_circle_integral_swap_v1 : T_circle_integral_swap := by
  unfold T_circle_integral_swap
  intro Φ R₁ R₂ hΦ
  have hc : Continuous (fun q : ℝ × ℝ => (circleMap 0 R₂ q.1 * Complex.I) *
      ((circleMap 0 R₁ q.2 * Complex.I) * Φ (circleMap 0 R₁ q.2) (circleMap 0 R₂ q.1))) :=
    (((continuous_circleMap 0 R₂).comp continuous_fst).mul continuous_const).mul
      ((((continuous_circleMap 0 R₁).comp continuous_snd).mul continuous_const).mul
        (hΦ.comp continuous_swap))
  have hi : MeasureTheory.IntegrableOn
      (Function.uncurry fun (x y : ℝ) => (circleMap 0 R₂ x * Complex.I) *
        ((circleMap 0 R₁ y * Complex.I) * Φ (circleMap 0 R₁ y) (circleMap 0 R₂ x)))
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  simp only [← intervalIntegral.integral_const_mul]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hi]
  refine intervalIntegral.integral_congr (fun θ₁ _ => ?_)
  refine intervalIntegral.integral_congr (fun θ₂ _ => ?_)
  ring

end ProjectiveTwistorEinsteinGerms.Cards
