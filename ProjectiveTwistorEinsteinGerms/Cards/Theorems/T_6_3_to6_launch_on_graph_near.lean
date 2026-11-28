module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Statement of `to6_launchOnGraph_near`. -/
def T_6_3_to6_launch_on_graph_near : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ {phys : ℂ → RayTuple K5Chart}, ∀ {S : ℂ → RayTuple K5Chart}, ∀ (i : K5Chart), ∀ {r : ℝ}, (0 < r) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε)) → (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ D.chart i,
      storedMoser (Y ε) i true (storedMoser (Y ε) i false z) = z) → (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
      (ρ₀ R K T Tm : ℝ),
      phys ε = generationRayTupleWithFrame P Λ g F γ A r Tm ∧ IsHitFlowData g F γ ρ₀ R K T ∧
      r ≤ R ∧ 3 * r ≤ Tm ∧ Tm ≤ T ∧
      IsHitTransition F γ Tm r P.physicalChart (hitTransition F γ Tm r P.physicalChart)) → (0 < D.pointRadius) → ∀ {z₀ : P9Pt}, (z₀ ∈ D.chart i) → (IsOpen (D.chart i)) → (z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0) → (‖z₀ 2‖ < 5 / 4) → (‖z₀ 4‖ < 5 / 4) → (‖launchRayAngle z₀‖ < D.directionRadius) → (storedMoser (Y 0) i false z₀ = generationFlatToPhysical z₀) → (∀ s, ContinuousAt (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z₀)) → (∀ s, ContinuousAt (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2)
      ((0 : ℂ), (0 : MPt))) → (storedEval (Y 0) false 0 = 0) → (∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation true s) v.2)
      ((0 : ℂ), (0 : MPt))) → (storedEval (Y 0) true 0 = 0) → (HasFDerivAt (storedEval (Y 0) true) (ContinuousLinearMap.id ℂ MPt) 0) → (∀ s, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) → (∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) → ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
        (launchRayAngle v.2)

end ProjectiveTwistorEinsteinGerms.Cards
