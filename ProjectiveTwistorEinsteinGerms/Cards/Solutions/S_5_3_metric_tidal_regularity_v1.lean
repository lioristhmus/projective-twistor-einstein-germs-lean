module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_tidal_regularity
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_5_3_metric_tidal_regularity_v1 : T_5_3_metric_tidal_regularity := by
  intro g f k E t hg hdet hf hk he i j
  have hc (a b c d : Index) := (ActualFullRiemannJets.analyticAt_curvature g (f t)
    hg hdet a b c d).differentiableAt.comp t hf
  unfold opticalScreenCurvature opticalMetricRiemann
  simp only [Matrix.of_apply]
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
      (((((differentiableAt_pi.mp (he j) a).mul (differentiableAt_pi.mp hk b)).mul
        (differentiableAt_pi.mp hk c)).mul (differentiableAt_pi.mp (he i) d)).mul (hc a b c d))

end ProjectiveTwistorEinsteinGerms.Cards
