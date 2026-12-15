module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- At the actual adjacent re-hits the source angular jets equal the marked
angles, and the two raw velocities agree through degree N. The two clocks
and source curves are those of the actual finite lifts. -/
def T_9_7_adjacent_raw_rehit_velocity_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) (L L' : FiniteSourceMetricLift) (i : K5Chart) (z : P9Pt),
    let R := E.readout N p
    let R' := E.readout (N + 1) p
    let U := ball (0 : MPt) R.pointRadius ∩ ball (0 : MPt) R'.pointRadius
    let r := min R.directionRadius R'.directionRadius
    let x₀ := ft2RayBase i z
    let q : K5Dir := ![z 2,z 4]
    let τ := fun (M : FiniteSourceMetricLift) ε => M.physicalHitTime ε i z
    let X := fun (M : FiniteSourceMetricLift) ε => M.rayPoint ε i z (τ M ε)
    let Q := fun (M : FiniteSourceMetricLift) ε =>
      ![(M.rayDir ε i z (τ M ε)).1,(M.rayDir ε i z (τ M ε)).2]
    let V := fun (M : FiniteSourceMetricLift) ε => deriv (M.rayPoint ε i z) (τ M ε)
    HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    L.toRawSourceOpticalLift = R.lift → L'.toRawSourceOpticalLift = R'.lift →
    (∀ x ∈ U, ∀ j : K5Chart, ∀ v : K5Dir, ‖v‖ < r →
      restriction N ((E.stage (N + 1) p).graph j x v) = (E.stage N p).graph j x v) →
    (∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x) →
    z ∈ (E.stage N p).chart i → z ∈ (E.stage (N + 1) p).chart i →
    x₀ ∈ U → ‖q‖ < r →
    AnalyticAt ℂ (τ L) 0 → AnalyticAt ℂ (τ L') 0 → τ L 0 = 0 → τ L' 0 = 0 →
    jetTruncVec N (X L) = jetTruncVec N (X L') →
    AnalyticAt ℂ (X L) 0 ∧ AnalyticAt ℂ (X L') 0 ∧
    AnalyticAt ℂ (V L) 0 ∧ AnalyticAt ℂ (V L') 0 ∧
    jetTruncVec N (Q L) = jetTruncVec N (fun _ => q) ∧
    jetTruncVec (N + 1) (Q L') = jetTruncVec (N + 1) (fun _ => q) ∧
    jetTruncVec N (V L) = jetTruncVec N (V L')

end ProjectiveTwistorEinsteinGerms.Cards

end
