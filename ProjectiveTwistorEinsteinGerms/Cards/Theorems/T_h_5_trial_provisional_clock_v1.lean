module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_provisional_clock_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Amplitude
open scoped Topology

/-- The actual uncorrected §5 trial already supplies a local optical clock
on each chosen ray with the same adapted columns as D.9. Its vertical
derivative is a unit at the cut at every retained Artin order. -/
def T_h_5_trial_provisional_clock_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
    HasNonCircularSec5TrialStageAt P a E N p →
    ∀ (i : K5Chart) (z : P9Pt), z ∈ (E.trial N p).chart i →
    ft2RayBase i z ∈ ball (0 : MPt) (E.trialReadout N p).pointRadius →
    let R := strictTrialRebundle (E.trial N p) (E.trialReadout N p)
    let L := R.lift
    let σ := fun ε => finiteSourceState L ε i z 0
    let A := fun ε t => h5TrialClockColumns L ε i z t
    let τ := fun ε t => h5TrialProvisionalClock L ε i z t
    let slope := fun ε => (σ ε)⁻¹ ^ 2
    σ 0 = 1 ∧ AnalyticAt ℂ slope 0 ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      σ ε ≠ 0 ∧ A ε 0 = p57Frame (h5TrialState L ε i z) ∧
      τ ε 0 = 0 ∧ HasDerivAt (τ ε) (slope ε) 0 ∧
      ∀ t ∈ R.rayDomain i z, A ε t 0 0 ≠ 0 →
        HasDerivAt (τ ε) ((A ε t 0 0)⁻¹ ^ 2) t) ∧
    residue (N + 1) (jetTrunc (N + 1) slope) = 1 ∧ IsUnit (jetTrunc (N + 1) slope) ∧
    ∀ j, z ∈ (E.trial N p).overlap i j → ∀ ε,
      let φ := h5TrialPointMap L ε i j
      let c := (L.raw ε).2.2.2.2.1 i j z
      (p57Frame (h5TrialState L ε j (φ z)))⁻¹ *
        (!![1, 0; 0, c] * A ε (L.hitTime ε i j z)) =
      p57Adapt φ (h5TrialState L ε j) (h5TrialState L ε i) (finiteSourceOpticalMatrix L ε i j) z

end ProjectiveTwistorEinsteinGerms.Cards
end
