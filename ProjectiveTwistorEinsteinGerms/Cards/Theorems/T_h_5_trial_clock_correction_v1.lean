module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_clock_correction_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- On the actual moving overlap of the same uncorrected trial, the
first two clock-derivative mismatches recover the highest Cauchy defect.
The resulting cochain supplies the correction in the executed successor. -/
def T_h_5_trial_clock_correction_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
    HasNonCircularSec5TrialStageAt P a E N p →
    let C := E.trial N p
    let R := E.trialReadout N p
    let R' := strictTrialRebundle C R
    let L := R'.lift
    (∀ i j, ∀ z ∈ C.overlap i j,
      let w := fun ε => ft4PolyTransition C.point ε i j z
      let h := fun ε => L.hitTime ε i j z
      let c := fun ε => strictContactMultiplier C ε i j z
      (∀ b : Index,
        jetTrunc (N+1) (fun ε => L.rayPoint ε i z (h ε) b) =
          jetTrunc (N+1) (fun ε => L.rayPoint ε j (w ε) 0 b) ∧
        jetTrunc (N+1) (fun ε => c ε * deriv (L.rayPoint ε i z) (h ε) b) =
          jetTrunc (N+1) (fun ε => deriv (L.rayPoint ε j (w ε)) 0 b)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), c ε ≠ 0 ∧ h ε ∈ R'.rayDomain i z ∧
        finiteSourceState L ε j (w ε) 0 ≠ 0 ∧ (h5TrialClockColumns L ε i z (h ε)) 0 0 ≠ 0) ∧
      (∀ y ∈ C.chart j, ∀ t ∈ R.rayDomain j y, ∀ b d : Fin 2,
        AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) =>
          h5TrialFundamentalPolynomial N R j v.1 v.2.2 v.2.1 b d) (0,y,t) ∧
        jetTrunc (N+1) (fun ε => h5TrialFundamentalPolynomial N R j ε t y b d) =
          jetTrunc (N+1) (fun ε => L.fundamental ε j t y b d)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        let u := finiteSourceState L ε j (w ε)
        let τ := h5TrialTargetClock C R ε i j z
        deriv τ 0 = (u 0)⁻¹ ^ 2 ∧ deriv (deriv τ) 0 = -2 * u 1 * (u 0)⁻¹ ^ 3) ∧
      ∀ b : Fin 2,
        jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
        (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
          trialActualDefectAtOrder N R' i j z b) ∧
    ∃ r : ℝ, 1 < r ∧
      (∀ m, h5TrialClockCochain C R r m = trialActualDefectCochain N R' m ∧
        h5TrialClockCochain C R r m = h5D9Cochain C R r m) ∧
      H5D9CorrectionAt P a E N p r (h5TrialClockCochain C R r)

end ProjectiveTwistorEinsteinGerms.Cards
end
