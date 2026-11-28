module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_clocked_optical_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- **The native optical family of one side.** -/
def T_6_3_tp4_native_family_side : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ {phys : ℂ → RayTuple K5Chart}, ∀ {S : ℂ → RayTuple K5Chart}, ∀ {g : ℂ → MetricField}, ∀ (i : K5Chart), (∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε)) → (0 < D.pointRadius) → ∀ {z₀ : P9Pt}, (‖launchRayAngle z₀‖ < D.directionRadius) → (Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2)
      (𝓝 ((0 : ℂ), z₀)) (𝓝 0)) → (AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) → (∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) → (∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) → (∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
        (launchRayAngle v.2)) → (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match S w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u') → ∀ {ρ : ℝ}, ∀ {X : ℂ → P9Pt → ℂ → MPt}, (0 < ρ) → (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ (x : ℂ → MPt) (U : Set ℂ),
      IsLaunchOpticsRay P (Y y.1) (S y.1) (g y.1) i y.2 x U →
        Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)) → (launchRayStart P (Y 0) i z₀ = 0) → (X 0 z₀ 0 = launchRayStart P (Y 0) i z₀) → (AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2) ((0 : ℂ), z₀, (0 : ℂ))) → (∃ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y 0) (S 0) (g 0) i z₀ x U) → ((S 0).2.2.2.1 i =ᶠ[𝓝 z₀] k5AlphaCLM) → ∃ r : ℝ, 0 < r ∧ ∃ Fm : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => Fm q.1 q.2.1 q.2.2 m n)
        ((0 : ℂ), z₀, (0 : ℂ))) ∧
      ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ (ε : ℂ) (y : P9Pt), ‖ε‖ < r' → dist y z₀ < r' →
        TP4NativeReads P (Y ε) (S ε) (g ε) i y (Metric.ball (0 : ℂ) r') (tp4T Y X i ε y)
          (Fm ε y) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) r',
          AnalyticAt ℂ (fun e : ℂ × ℂ => tp4T Y X i e.1 y e.2) (ε, t) ∧
          AnalyticAt ℂ (fun e : ℂ × ℂ => fun a b => Fm e.1 y e.2 a b) (ε, t)

end ProjectiveTwistorEinsteinGerms.Cards
