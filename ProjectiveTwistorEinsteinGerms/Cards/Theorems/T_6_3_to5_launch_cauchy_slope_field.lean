module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- 筋 (e): the slope of the stored Cauchy state at one amplitude is the derivative of the
density along the stored ray field at the stored start. Hypotheses beyond one amplitude of the
normalization: the chart point is well inside (`hsmall`), the density is differentiable at the
start, the local inverse `ψ` of the launch label through `(x₀, q_z)` (K2), the analyticity of the
stored graph there, K1 near `x₀` (`hcomp`, `hinj`), and 筋 (a) `hOnGraph`: `z = j¹f_{i,x₀}(q_z)`. -/
def T_6_3_to5_launch_cauchy_slope_field : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : StoredRayTuple ℂ}, ∀ {phys : RayTuple K5Chart}, ∀ {S : RayTuple K5Chart}, ∀ {g : MetricField}, (IsLaunchChartNormalization P D Y phys S) → (IsStoredRayGeometry D Y S) → (IsLaunchFreshStoredOptics P D Y S g) → (IsPrescribedAuxiliaryMetric D Y g) → ∀ (i : K5Chart), ∀ (z : P9Pt), (z ∈ D.chart i) → (‖launchRayStart P Y i z‖ < D.pointRadius / 2) → (DifferentiableAt ℂ (fun y : MPt => Y (.density false) y) (launchRayStart P Y i z)) → ∀ {ψ : MPt → K5Dir}, (DifferentiableAt ℂ ψ (launchRayStart P Y i z)) → (ψ (launchRayStart P Y i z) = launchRayAngle z) → (‖launchRayAngle z‖ < D.directionRadius) → (∀ᶠ x in 𝓝 (launchRayStart P Y i z), generationLaunchLabel Y i x (ψ x) =
      generationLaunchLabel Y i (launchRayStart P Y i z) (launchRayAngle z)) → (AnalyticAt ℂ (fun y : MPt × K5Dir => Y (.graph i) y)
      (launchRayStart P Y i z, launchRayAngle z)) → (z = k5Jet1 (fun q' => Y (.graph i) (launchRayStart P Y i z, q'))
      (launchRayAngle z)) → match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      (∀ᶠ x in 𝓝 (launchRayStart P Y i z), IsSkyChartCompatible O φ (Q x)) →
      (∀ a b u a' b' u', AtlasSame O φ (Q (launchRayStart P Y i z) a b u)
        (Q (launchRayStart P Y i z) a' b' u') → P1P1Same a b u a' b' u') →
      Y (.cauchy i 1) z = fderiv ℂ (fun y : MPt => Y (.density false) y) (launchRayStart P Y i z)
        (launchRayField Y g i (launchRayAngle z) (launchRayStart P Y i z))

end ProjectiveTwistorEinsteinGerms.Cards
