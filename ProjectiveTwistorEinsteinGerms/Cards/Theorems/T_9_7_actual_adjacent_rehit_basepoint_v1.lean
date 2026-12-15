module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- Comparing the actual adjacent re-hits uses the three graph observations
at the same fixed angles and the actual normal-chart hyperplane. A local
comparison of the normal maps supplies the only remaining geometric input. -/
def T_9_7_actual_adjacent_rehit_basepoint_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) (N : ℕ) (p : GenerationParam k)
    (L L' : FiniteSourceMetricLift) (A A' : FinitePhysicalRayFlow)
    (S S' : ℂ → RayTuple K5Chart) (Y Y' : ℂ → StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt),
    let R := E.readout N p
    let R' := E.readout (N + 1) p
    let U := ball (0 : MPt) R.pointRadius ∩ ball (0 : MPt) R'.pointRadius
    let r := min R.directionRadius R'.directionRadius
    let x₀ := ft2RayBase i z
    let q : K5Dir := ![z 2, z 4]
    let τ := fun ε => L.physicalHitTime ε i z
    let τ' := fun ε => L'.physicalHitTime ε i z
    IsGenerationPresentation P → HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    IsFiniteSixComponentProlongationWitness P a E F (N + 1) p L' A' S' Y' →
    (∀ x ∈ U, ∀ j : K5Chart, ∀ v : K5Dir, ‖v‖ < r →
      restriction N ((E.stage (N + 1) p).graph j x v) = (E.stage N p).graph j x v) →
    z ∈ (E.stage N p).chart i → z ∈ (E.stage (N + 1) p).chart i →
    x₀ ∈ U → ‖q‖ < r →
    AnalyticAt ℂ τ 0 → AnalyticAt ℂ τ' 0 → τ 0 = 0 → τ' 0 = 0 →
    AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x₀) →
    AnalyticAt ℂ (fun v : ℂ × MPt => L'.toNormal v.1 v.2) (0, x₀) →
    (∀ᶠ x in 𝓝 x₀, L.toNormal 0 x = x) →
    (∀ᶠ x in 𝓝 x₀, jetTruncVec N (fun ε => L.toNormal ε x) = jetTruncVec N (fun ε => L'.toNormal ε x)) →
    jetTruncVec N (fun ε => L.rayPoint ε i z (τ ε)) = jetTruncVec N (fun ε => L'.rayPoint ε i z (τ' ε))

end ProjectiveTwistorEinsteinGerms.Cards

end
