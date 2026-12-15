module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology BigOperators

/-- H.5. On the open parameter domain of an actual AN49 normalization,
at each amplitude including zero, its inverse chart unit times the transported
translation is contact dual on the same prescribed chart subsets. -/
def T_h_5_an49_open_clock_dual_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k) (ε : ℂ),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    p ∈ B.nearby → ε ∈ closedBall (0 : ℂ) B.Tc →
    let Y := B.Y p ε
    let S := B.ray p ε
    let S₀ := W.ray p ε
    S = normalizedTractorCompletion Y S₀ S →
    B.comparison p ε = an49Comparison B.D Y S₀.2.2.2.2.2.2.1 →
    (∀ i, ∀ z ∈ B.D.chart i, storedMoser Y i false z ∈ S₀.1 i) →
    ∀ V Tcal, IsContactDualTranslation S V Tcal →
      IsContactDualTranslation S V (fun i z => (an20ChartUnit Y i z)⁻¹ • S.2.2.2.2.2.2.2.2.2.2 i z)

end ProjectiveTwistorEinsteinGerms.Cards
end
