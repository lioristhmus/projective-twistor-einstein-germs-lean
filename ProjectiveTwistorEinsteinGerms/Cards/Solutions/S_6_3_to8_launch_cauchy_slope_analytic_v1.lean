module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_cauchy_slope_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_cauchy_slope_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_analytic_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- Analytic side: the slope of the stored Cauchy state, uniform in the amplitude, with K1
from the v009 analytic predicate. Remaining hypothesis: `atMark`. -/
private theorem to8_launchCauchySlope_analytic (to7_launchCauchySlope_analytic : T_6_3_to7_launch_cauchy_slope_analytic) (to8_launchAnalyticSkyLabels_uniform : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to8_launch_analytic_sky_labels_uniform) (basic : T_4_2_sky_basic)
    (atlas : T_4_2_hit_atlas_core) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k}
    (hWit : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) (i : K5Chart)
    (atMark : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1))
    {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      B.Y p v.1 (.cauchy i 1) v.2 = fderiv ℂ (fun y : MPt => B.Y p v.1 (.density false) y)
        (launchRayStart P (B.Y p v.1) i v.2)
        (launchRayField (B.Y p v.1) (W.metric p v.1) i (launchRayAngle v.2)
          (launchRayStart P (B.Y p v.1) i v.2)) :=
  to7_launchCauchySlope_analytic hWit hB hp i atMark hz₀
    (to8_launchAnalyticSkyLabels_uniform basic atlas hWit hB hp)

/-- The card `T_6_3_to8_launch_cauchy_slope_analytic`. -/
theorem S_6_3_to8_launch_cauchy_slope_analytic_v1
    (h1 : T_6_3_to7_launch_cauchy_slope_analytic)
    (h2 : T_6_3_to8_launch_analytic_sky_labels_uniform)
    (h3 : T_4_2_sky_basic)
    (h4 : T_4_2_hit_atlas_core) :
    T_6_3_to8_launch_cauchy_slope_analytic := by
  unfold T_6_3_to8_launch_cauchy_slope_analytic
  intro k P a W B hWit hB p hp i atMark z₀ hz₀
  exact @to8_launchCauchySlope_analytic h1 (fun _ _ => h2) h3 h4 k P a W B hWit hB p hp i atMark z₀ hz₀

end ProjectiveTwistorEinsteinGerms.Cards
