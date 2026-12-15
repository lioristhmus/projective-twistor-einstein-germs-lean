module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

/-- Joint finite representative formed from the actual ray coefficients of a
specified readout, through the highest retained order `N + 1`. -/
def h5TrialRayPolynomial (N : ℕ) (R : SourceStageReadout) (i : K5Chart) (ε : ℂ) (z : P9Pt) (t : ℂ) (a : Index) : ℂ :=
  ∑ k ∈ Finset.range (N + 2), ampTaylorCoeff (fun e => R.lift.rayPoint e i z t a) k * ε ^ k

/-- Same-order polynomial representative of the actual overlap hit time. -/
def h5TrialHitPolynomial (N : ℕ) (R : SourceStageReadout) (i j : K5Chart) (ε : ℂ) (z : P9Pt) : ℂ :=
  ∑ k ∈ Finset.range (N + 2), ampTaylorCoeff (fun e => R.lift.hitTime e i j z) k * ε ^ k

end ProjectiveTwistorEinsteinGerms.Cards

end
