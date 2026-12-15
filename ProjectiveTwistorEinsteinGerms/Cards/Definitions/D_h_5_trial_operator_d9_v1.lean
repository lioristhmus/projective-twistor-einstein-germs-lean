module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_embedded_support_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- The target-minus-source optical column at the actual trial edge.
F.1 supplies its point and contact factor. The original execution's
trial readout supplies the clock, fundamental matrix and both states. -/
def h5OperatorOpticalColumn {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt) : Fin 2 → ℂ :=
  let R := E.trialReadout N p
  let L := (strictTrialRebundle (E.trial N p) R).lift
  let B := !![1, 0; 0, h5TrialOperatorMultiplier E N p ε i j z] *
    R.lift.fundamental ε i (R.lift.hitTime ε i j z) z
  finiteSourceState L ε j (h5TrialOperatorTransition E N p ε i j z) -
    B.mulVec (finiteSourceState L ε i z)

/-- The D.9 scalar uses the source overlap point in the chart (t), with
the target weight read in (s). -/
def h5OperatorOpticalScalar {k : ℕ} (E : Sec5ExecutionTranscript k) (N : ℕ)
    (p : GenerationParam k) (s t : P1P1Chart) (q : ℂ × ℂ) (x : MPt) : ℂ :=
  let i := trialK5Chart t
  let j := trialK5Chart s
  let z := trialFlatSkyPoint t (p1p1Coord s t q) x
  ampTaylorCoeff (fun ε => h5OperatorOpticalColumn E N p ε i j z 0) (N+1) +
    (ft2Sign j * x (wPivot s)) *
      ampTaylorCoeff (fun ε => h5OperatorOpticalColumn E N p ε i j z 1) (N+1)

end ProjectiveTwistorEinsteinGerms.Cards

end
