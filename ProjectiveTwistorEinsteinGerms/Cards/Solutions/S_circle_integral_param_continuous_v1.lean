module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_param_continuous
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_circle_integral_param_continuous_v1 : T_circle_integral_param_continuous := by
  unfold T_circle_integral_param_continuous
  intro X _ Φ R hΦ
  have hd : deriv (circleMap 0 R) = fun θ => circleMap 0 R θ * Complex.I :=
    funext (deriv_circleMap 0 R)
  have h : Continuous (fun q : X × ℝ => (circleMap 0 R q.2 * Complex.I) • Φ q.1 (circleMap 0 R q.2)) :=
    (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).smul hΦ
  have h' := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun (x : X) (θ : ℝ) => (circleMap 0 R θ * Complex.I) • Φ x (circleMap 0 R θ)) h 0
    (2 * Real.pi)
  simp only [circleIntegral, hd]
  exact h'

end ProjectiveTwistorEinsteinGerms.Cards
