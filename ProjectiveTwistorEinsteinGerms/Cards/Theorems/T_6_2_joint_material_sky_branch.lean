module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- Internal auxiliary card (moser-field, Checks.JointMaterialSkyHit.jointMaterialSkyBranch): each retained spin chart has a jointly analytic physical hit point, speed and time in the family parameter, base point and affine spin directions. -/
def T_6_2_joint_material_sky_branch : Prop :=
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
    (AnalyticOnNhd ℂ (materialSkyBranch F Γ Tm r c) (materialSkyDomain Ω r))

end ProjectiveTwistorEinsteinGerms.Cards
