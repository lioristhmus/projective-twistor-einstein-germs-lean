module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_joint_fundamental_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set

/-- The original uncorrected optical trial has the same normalized
fundamental matrix in jointly holomorphic finite coefficients on its own
open ray charts. The polynomial ray gives the original Ricci potential
through the same retained order. -/
def T_h_5_trial_joint_fundamental_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k},
    HasNonCircularSec5TrialStageAt P a E N p →
    let C := E.trial N p
    let R := E.trialReadout N p
    ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ R.rayDomain i z,
      AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) =>
        h5TrialRayPolynomialPotential N R i v.1 v.2.1 v.2.2) (0,z,t) ∧
      jetTrunc (N+1) (fun ε => h5TrialRayPolynomialPotential N R i ε z t) =
        jetTrunc (N+1) (fun ε => ft14LightStageOptPot R.lift ε i z t) ∧
      AnalyticAt ℂ (fun ε => ft14LightStageOptPot R.lift ε i z t) 0 ∧
      ∀ a b : Fin 2,
        (∀ n ≤ N+1, AnalyticOnNhd ℂ (fun v : P9Pt × ℂ =>
          ampTaylorCoeff (fun ε => R.lift.fundamental ε i v.2 v.1 a b) n)
          (C.chart i ×ˢ R.rayDomain i z)) ∧
        AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) =>
          h5TrialFundamentalPolynomial N R i v.1 v.2.2 v.2.1 a b) (0,z,t) ∧
        jetTrunc (N+1) (fun ε => h5TrialFundamentalPolynomial N R i ε t z a b) =
          jetTrunc (N+1) (fun ε => R.lift.fundamental ε i t z a b)

end ProjectiveTwistorEinsteinGerms.Cards

end
