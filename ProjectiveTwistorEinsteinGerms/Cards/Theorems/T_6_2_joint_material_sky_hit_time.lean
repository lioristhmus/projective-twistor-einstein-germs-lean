module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- Internal auxiliary card (moser-field, Checks.JointMaterialHitTime.jointMaterialSkyHitTime): on the material sky domain the jointly analytic geodesic flow is analytic in (parameter, time) and the hit time of the existing sky branch is analytic in the parameter. -/
def T_6_2_joint_material_sky_hit_time : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E},
    (IsOpen Ω) →
    ∀ (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point) {ρ R K T r Tm : ℝ},
    (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p,y)) (fun x k t => Γ (p,x,k,t)) ρ R K T) →
    (∀ i j, AnalyticOnNhd ℂ (fun py => F py i j) (Ω ×ˢ Metric.ball 0 R)) →
    (AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom R K T)) →
    (0 < r) →
    (r ≤ R) →
    (3 * r ≤ Tm) →
    (Tm ≤ T) →
    ∀ (c : Bool × Bool),
    (AnalyticOnNhd ℂ (materialSkyFlow F Γ c) (materialSkyDomain Ω r ×ˢ Metric.ball 0 Tm) ∧
    AnalyticOnNhd ℂ (fun q => (materialSkyBranch F Γ Tm r c q).2.2) (materialSkyDomain Ω r))

end ProjectiveTwistorEinsteinGerms.Cards
