module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_provisional_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_joint_fundamental_v1

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Classical

/-- The actual source clock, centered at its re-hit and expressed in the
target's ray parameter. The affine time law is source time h+c*s. -/
def h5TrialClockAtHit {N : ℕ} (C : GenerationStage (N+1)) (R : SourceStageReadout)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt) (s : ℂ) : ℂ :=
  let L := (strictTrialRebundle C R).lift
  let h := L.hitTime ε i j z
  let c := strictContactMultiplier C ε i j z
  let τ := h5TrialProvisionalClock L ε i z
  c⁻¹ * (τ (h + c * s) - τ h)

/-- The normalized target clock from the actual joint fundamental
representative, evaluated at the same moving target label. -/
def h5TrialTargetClock {N : ℕ} (C : GenerationStage (N+1)) (R : SourceStageReadout)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt) (s : ℂ) : ℂ :=
  let L := (strictTrialRebundle C R).lift
  let w := ft4PolyTransition C.point ε i j z
  let A := h5TrialFundamentalPolynomial N R j ε s w * p57Frame (h5TrialState L ε j w)
  A 0 1 / A 0 0

/-- Compare the first and second time derivatives at the same actual hit. -/
def h5TrialClockMismatch {N : ℕ} (C : GenerationStage (N+1)) (R : SourceStageReadout)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt) : Fin 2 → ℂ :=
  let τᵢ := h5TrialClockAtHit C R ε i j z
  let τⱼ := h5TrialTargetClock C R ε i j z
  ![deriv τⱼ 0 - deriv τᵢ 0, deriv (deriv τⱼ) 0 - deriv (deriv τᵢ) 0]

/-- The highest defect as recovered from the same ray's clock derivatives.
As in the D.9 readout, the off-overlap totalization is fixed by definition. -/
def h5TrialClockCochain {N : ℕ} (C : GenerationStage (N+1)) (R : SourceStageReadout)
    (r : ℝ) (m : ℕ) : WChart1 := fun s t p =>
  if p ∈ p1p1Overlap r s t then
    trialSpatialHomogeneous m fun x =>
      let i := trialK5Chart t
      let j := trialK5Chart s
      let z := trialFlatSkyPoint t (p1p1Coord s t p) x
      let coeff := fun b : Fin 2 =>
        (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1)
      coeff 0 + (ft2Sign j * x (wPivot s)) * coeff 1
  else trialActualDefectCochain N (strictTrialRebundle C R) m s t p

end ProjectiveTwistorEinsteinGerms.Cards
end
