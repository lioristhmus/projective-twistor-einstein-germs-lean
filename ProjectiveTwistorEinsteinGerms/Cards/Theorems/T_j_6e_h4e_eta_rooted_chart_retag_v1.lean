module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Retag an already rooted comparison at an anchored endpoint. The base map may be an
   isometry germ different from `id`; only its value at the centre is fixed. -/
def T_j_6e_h4e_eta_rooted_chart_retag_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
      (fun _ => c.affHom.base 0) rt),
    IsCanonicalNormalChartOf Λ g hN ρ E φ ψ → 0 < ρ →
    c.affHom.base 0 = 0 →
    IsRootedOpPhysicalComparisonV1 O₁ O₂ 1 (fun _ => 1) id id c Cs Ct →
    IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct

end ProjectiveTwistorEinsteinGerms.Cards

end
