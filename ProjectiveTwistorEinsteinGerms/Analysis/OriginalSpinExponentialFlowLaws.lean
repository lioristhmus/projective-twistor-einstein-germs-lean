module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinExponentialFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinExponentialFlowLaws

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction
open FullSpinRecordCompatibility FullSpinBoundedParameters FullSpinRecordJointAnalytic
open SpinRankTransportIdentification WeightedRecordRankMaps OriginalSpinGeneratorHilbert
open OriginalSpinRecordDerivative OriginalSpinExponential OriginalSpinExponentialBound
open OriginalSpinExponentialFlow

/-- A second ACTUAL exponential action on the actual current Record. -/
def step (R : ℝ) (P : Domains R) (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z w : ℂ) : Record P.lower :=
  recordCurve P.radius P.lower (spinExp D E hD hE) (flow R P D E hD hE X z) w

/-- Pointwise composition,after supplying actual admissibility on both routes. -/
theorem composition (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z w : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2)
    (hw : EntriesBound (spinExp D E hD hE w) 2)
    (hzw : EntriesBound (spinExp D E hD hE (z+w)) 2) :
    step R P D E hD hE X z w = lowerFlow R P D E hD hE X (z+w) := by
  apply record_toFamily_injective P.lower P.lower_pos
  change toFamily P.lower (spinRecordMap P.radius P.lower (spinExp D E hD hE w)⁻¹
    (flow R P D E hD hE X z)) =
    toFamily P.lower (restrict P.lower P.radius P.lower_pos P.radius_pos
      P.lower_lt_radius.le (flow R P D E hD hE X (z+w)))
  rw [spinRecordMap_eq_transport _ P.radius P.lower P.J (P.lower_cert _ hw).2 P.lower_strict,
    transport_toFamily,flow_toFamily R P D E hD hE X z hz,restrict_toFamily,
    flow_toFamily R P D E hD hE X (z+w) hzw,spinExp_add,mul_inv_rev,familyAction_mul]

theorem bounded_composition (R : ℝ) (P : Domains R) (M : ℝ) (hM : 0 ≤ M)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ M) (he : ∀ i j, ‖E i j‖ ≤ M)
    (X : Record R) (z w : ℂ) (hz : ‖z‖ ≤ timeRadius M) (hw : ‖w‖ ≤ timeRadius M)
    (hzw : ‖z+w‖ ≤ timeRadius M) :
    step R P D E hD hE X z w = lowerFlow R P D E hD hE X (z+w) :=
  composition R P D E hD hE X z w (entries_bound M hM D E hD hE hd he z hz)
    (entries_bound M hM D E hD hE hd he w hw)
    (entries_bound M hM D E hD hE hd he (z+w) hzw)

theorem initial (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) :
    lowerFlow R P D E hD hE X 0 = restrict P.lower R P.lower_pos P.source_pos
      (P.lower_lt_radius.le.trans P.radius_lt_source.le) X := by
  have hz : EntriesBound (spinExp D E hD hE 0) 2 := by
    rw [spinExp_zero]
    exact identity_entries_bound
  apply record_toFamily_injective P.lower P.lower_pos
  change toFamily P.lower (restrict P.lower P.radius P.lower_pos P.radius_pos
    P.lower_lt_radius.le (flow R P D E hD hE X 0)) = _
  rw [restrict_toFamily,flow_toFamily R P D E hD hE X 0 hz,
    spinExp_zero,inv_one,familyAction_one,restrict_toFamily]

/-- Actual inverse time returns the SAME original family at a positive smaller
radius;it is not a carrier automorphism or an assumed inverse-flow field. -/
theorem inverse_time (R : ℝ) (P : Domains R) (M : ℝ) (hM : 0 ≤ M)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ M) (he : ∀ i j, ‖E i j‖ ≤ M)
    (X : Record R) (z : ℂ) (hz : ‖z‖ ≤ timeRadius M) :
    step R P D E hD hE X z (-z) = restrict P.lower R P.lower_pos P.source_pos
      (P.lower_lt_radius.le.trans P.radius_lt_source.le) X := by
  have hn : ‖-z‖ ≤ timeRadius M := by simpa only [norm_neg] using hz
  have hsum : ‖z+(-z)‖ ≤ timeRadius M := by
    simpa only [add_neg_cancel,norm_zero] using (timeRadius_pos M hM).le
  rw [bounded_composition R P M hM D E hD hE hd he X z (-z) hz hn hsum,
    add_neg_cancel,initial]

theorem step_norm_bound (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z w : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2)
    (hw : EntriesBound (spinExp D E hD hE w) 2) :
    ‖step R P D E hD hE X z w‖ ≤ (P.J^4*P.K^4)*‖X‖ := by
  change ‖spinRecordMap P.radius P.lower (spinExp D E hD hE w)⁻¹
    (flow R P D E hD hE X z)‖ ≤ _
  rw [spinRecordMap_eq_transport _ P.radius P.lower P.J (P.lower_cert _ hw).2 P.lower_strict]
  calc
    _ ≤ P.J^4*‖flow R P D E hD hE X z‖ :=
      ((transport _ P.radius P.lower P.J (P.lower_cert _ hw).2).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (transport_norm_bound _ P.radius P.lower P.J
          (P.lower_cert _ hw).2) (norm_nonneg _))
    _ ≤ P.J^4*(P.K^4*‖X‖) := mul_le_mul_of_nonneg_left
      (flow_norm_bound R P D E hD hE X z hz) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem scalar_constant (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    currentScalar (toFamily P.radius (flow R P D E hD hE X z)) = currentScalar (toFamily R X) := by
  rw [flow_toFamily R P D E hD hE X z hz]
  rfl

/-- Joint holomorphy of the ACTUAL time/input map,without input smallness. -/
theorem joint_analytic (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    AnalyticAt ℂ (fun p : ℂ × Record R => flow R P D E hD hE p.2 p.1) (z,X) :=
  changed_frame_family_joint_analytic (spinExp D E hD hE) z
    (spinExp_entry_analytic D E hD hE z) R P.radius P.K
    (P.source_cert _ hz).2 P.source_strict X

/-- The SAME velocity has the exact ORIGINAL factorial/radius weight in each
original Hilbert rank;no uniform physical decoder is introduced. -/
theorem weighted_velocity (R : ℝ) (P : Domains R) (M : ℝ) (hM : 0 ≤ M)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ M) (he : ∀ i j, ‖E i j‖ ≤ M)
    (X : Record R) (z : ℂ) (hz : ‖z‖ < timeRadius M) (r : ℕ) :
    rankRead P.lower r (velocity R P D E hD hE X z) =
      (weight P.lower r : ℂ) • fiberEquiv r
        (groupedGenerator D E r (toFamily P.radius (flow R P D E hD hE X z) r)) := by
  rw [rankRead_toFamily P.lower P.lower_pos,(at_time R P M hM D E hD hE hd he X z hz).2.1]

end ProjectiveTwistorEinsteinGerms.OriginalSpinExponentialFlowLaws
