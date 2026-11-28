module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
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

/-- Analytic side: the slope of the stored Cauchy state, uniform in the amplitude. K1 in the
joint form is kept as the hypothesis `hK1`. -/
def T_6_3_to7_launch_cauchy_slope_analytic : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsCartanGenerationWitness P a W) → (IsLaunchAnalyticNormalization P a W B) → ∀ {p : GenerationParam k}, (p ∈ B.nearby) → ∀ (i : K5Chart), (∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1)) → ∀ {z₀ : P9Pt}, (CompactModelSky z₀) → (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match B.ray p w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u') → ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      B.Y p v.1 (.cauchy i 1) v.2 = fderiv ℂ (fun y : MPt => B.Y p v.1 (.density false) y)
        (launchRayStart P (B.Y p v.1) i v.2)
        (launchRayField (B.Y p v.1) (W.metric p v.1) i (launchRayAngle v.2)
          (launchRayStart P (B.Y p v.1) i v.2))

end ProjectiveTwistorEinsteinGerms.Cards
