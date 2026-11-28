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

/-- 筋 (b)–(d): the Kodaira map of the normalized sky at a sky point lying in chart `i` on the
stored graph `j¹f_{i,x₀}(q)` is the `x`-derivative of the stored graph at the angle `q`. -/
def T_6_3_to5_sky_kod_eq_graph_fderiv : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : StoredRayTuple ℂ}, ∀ {phys : RayTuple K5Chart}, ∀ {S : RayTuple K5Chart}, (IsLaunchChartNormalization P D Y phys S) → (IsStoredRayGeometry D Y S) → ∀ (i : K5Chart), ∀ {x₀ : MPt}, (x₀ ∈ Metric.ball (0 : MPt) D.pointRadius) → ∀ {ψ : MPt → K5Dir}, ∀ {q : K5Dir}, (DifferentiableAt ℂ ψ x₀) → (ψ x₀ = q) → (‖q‖ < D.directionRadius) → (∀ᶠ x in 𝓝 x₀, generationLaunchLabel Y i x (ψ x) = generationLaunchLabel Y i x₀ q) → (AnalyticAt ℂ (fun y : MPt × K5Dir => Y (.graph i) y) (x₀, q)) → match S with
    | (_, O, φ, α, _, Q, _, _, _, _, _) =>
      (∀ᶠ x in 𝓝 x₀, IsSkyChartCompatible O φ (Q x)) →
      (∀ a b u a' b' u', AtlasSame O φ (Q x₀ a b u) (Q x₀ a' b' u') →
        P1P1Same a b u a' b' u') →
      ∀ (A B : Bool) (w₀ : ℂ × ℂ), AtlasInChart O (Q x₀ A B w₀) i →
        atlasCoord φ (Q x₀ A B w₀) i = k5Jet1 (fun q' => Y (.graph i) (x₀, q')) q →
        ∀ u : MPt, skyKod φ α Q x₀ u A B w₀ i = fderiv ℂ (fun y : MPt => Y (.graph i) (y, q)) x₀ u

end ProjectiveTwistorEinsteinGerms.Cards
