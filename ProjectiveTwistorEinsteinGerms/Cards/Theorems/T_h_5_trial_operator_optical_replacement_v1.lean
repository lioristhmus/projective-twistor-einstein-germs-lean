module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set
open scoped Classical

/-- Same-trial optical replacement in H.5: use the operator-read point and
contact factor with the ray and Cauchy data of the canonical executed finite trial. -/
def T_h_5_trial_operator_optical_replacement_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k},
    HasNonCircularSec5TrialStageAt P a E N p → ∀ (i j : K5Chart),
    P.independent i j → ∀ z, z ∈ (E.trial N p).overlap i j →
    let R := E.trialReadout N p
    let L := (strictTrialRebundle (E.trial N p) R).lift
    (∀ b : Index,
      jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) =
        jetTrunc (N + 1) (fun ε =>
          R.lift.rayPoint ε j (h5TrialOperatorTransition E N p ε i j z) 0 b)) ∧
    ∀ ε : ℂ,
      let B := !![1, 0; 0, h5TrialOperatorMultiplier E N p ε i j z] *
        R.lift.fundamental ε i (R.lift.hitTime ε i j z) z
      B = finiteSourceOpticalMatrix L ε i j z ∧
      finiteSourceState L ε j (h5TrialOperatorTransition E N p ε i j z) -
        B.mulVec (finiteSourceState L ε i z) = finiteSourceOpticalDefect L ε i j z

end ProjectiveTwistorEinsteinGerms.Cards

end
