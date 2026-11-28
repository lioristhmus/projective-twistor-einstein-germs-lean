module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- **Native span at one point.** -/
def T_6_3_tp4_native_span_at : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : StoredRayTuple ℂ}, ∀ {phys : RayTuple K5Chart}, ∀ {S : RayTuple K5Chart}, (IsLaunchChartNormalization P D Y phys S) → (IsStoredRayGeometry D Y S) → ∀ (i : K5Chart), ∀ {x₁ : MPt}, (x₁ ∈ Metric.ball (0 : MPt) D.pointRadius) → ∀ {q : K5Dir}, (‖q‖ < D.directionRadius) → ∀ {z : P9Pt}, (z = k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q) → (AnalyticAt ℂ (fun q' => Y (.graph i) (x₁, q')) q) → (DifferentiableAt ℂ (fun q' => generationLaunchLabel Y i x₁ q') q) → match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      IsSkyChartCompatible O φ (Q x₁) →
      ∀ (A B : Bool) (w₁ : ℂ × ℂ), P1P1Same A B w₁ i.2 i.1 (generationLaunchLabel Y i x₁ q) →
      ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
        fderiv ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁ t =
          ∑ k, c k • (nativeOpticalE z k +
            ∑ l, nativeAngleHessian (fun q' => Y (.graph i) (x₁, q')) q k l • nativeOpticalF z l)

end ProjectiveTwistorEinsteinGerms.Cards
