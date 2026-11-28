module

public import ProjectiveTwistorEinsteinGerms.Analysis.JointLinearOperatorAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanNativePrimitives

/-!
The actual vertical native record flow as an operator-valued analytic map.
The derivative is taken at zero RECORD, so its analytic radius is chosen
before any initial record. Its values are the same bounded spin transport,
with the same physical source/output radii and norm bound K^4.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalVerticalOperatorAnalytic

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalCartanNativePrimitives
open OriginalSpinExponential OriginalSpinExponentialBound FullSpinRecordCompatibility
open JointLinearOperatorAnalytic OriginalCoefficientOperatorNorms FullSpinBoundedParameters

def verticalJoint {A M R : ℝ} (d : StepDomain 2 A M R)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F) : ℂ × Record R → Record d.radius :=
  fun y => verticalStep d D F hD hF y.2 y.1

def verticalOperator {A M R : ℝ} (d : StepDomain 2 A M R)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F) (z : ℂ) :
    NormedOperator (Record R) (Record d.radius) :=
  partialAtZero (verticalJoint d D F hD hF) z

theorem verticalJoint_analyticAt {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F) (z : ℂ)
    (hz : EntriesBound (spinExp D F hD hF z) 2) :
    AnalyticAt ℂ (verticalJoint d D F hD hF) (z, (0 : Record R)) := by
  have h := verticalStep_joint_analyticAt d hstrict D F hD hF
    (fun X : Record R => X) ((0 : Record R), z) analyticAt_id hz
  exact h.comp (x := (z, (0 : Record R))) (f := fun y : ℂ × Record R => (y.2, y.1))
    (analyticAt_snd.prod analyticAt_fst)

/-- The derivative-defined operator is the SAME actual transport, not a proxy. -/
theorem verticalOperator_eq_transport {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F) (z : ℂ)
    (hz : EntriesBound (spinExp D F hD hF z) 2) :
    verticalOperator d D F hD hF z =
      transport (spinExp D F hD hF z)⁻¹ R d.radius d.K
        (d.admissible _ (entriesBound_inverse _ 2 hz)) := by
  apply partialAtZero_eq
  · exact (verticalJoint_analyticAt d hstrict D F hD hF z hz).differentiableAt
  · intro X
    exact (verticalStep_native d hstrict D F hD hF X z hz).symm

theorem verticalOperator_apply {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F) (z : ℂ)
    (hz : EntriesBound (spinExp D F hD hF z) 2) (X : Record R) :
    verticalOperator d D F hD hF z X = verticalStep d D F hD hF X z := by
  rw [verticalOperator_eq_transport d hstrict D F hD hF z hz]
  exact verticalStep_native d hstrict D F hD hF X z hz

theorem verticalOperator_norm_le {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F) (z : ℂ)
    (hz : EntriesBound (spinExp D F hD hF z) 2) :
    ‖verticalOperator d D F hD hF z‖ ≤ d.K^4 := by
  rw [verticalOperator_eq_transport d hstrict D F hD hF z hz]
  exact transport_norm_bound _ _ _ _ _

/-- No initial X appears in this analytic-at-zero operator theorem. -/
theorem verticalOperator_analyticAt_zero {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F) :
    AnalyticAt ℂ (verticalOperator d D F hD hF) 0 := by
  let : CompleteSpace (Record d.radius) := record_complete d.radius
  have hz : EntriesBound (spinExp D F hD hF 0) 2 := by
    rw [spinExp_zero]
    intro i j
    constructor <;> change ‖(1 : SpinMatrix) i j‖ ≤ (2 : ℝ) <;>
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  exact partialAtZero_analyticAt (verticalJoint d D F hD hF) 0
    (verticalJoint_analyticAt d hstrict D F hD hF 0 hz)

end ProjectiveTwistorEinsteinGerms.OriginalVerticalOperatorAnalytic
