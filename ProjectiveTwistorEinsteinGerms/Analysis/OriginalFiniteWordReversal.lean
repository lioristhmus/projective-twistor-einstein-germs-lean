module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteWords
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalShiftedFlowUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteWordReversal

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction FullSpinRecordCompatibility
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalRadiusLossBanachFlow OriginalJointRecordSeries OriginalShiftedFlowUniqueness
open OriginalRecordInvolution OriginalFormalInvolution OriginalSpinInvolution
open OriginalFiniteStepDomains OriginalFiniteWords
open scoped ComplexConjugate Topology

def inverseInstruction : Instruction → Instruction
  | .horizontal a z => .horizontal a (-z)
  | .spin g => .spin g⁻¹

theorem inverseInstruction_inverseInstruction (i : Instruction) :
    inverseInstruction (inverseInstruction i) = i := by
  cases i <;> simp only [inverseInstruction,neg_neg,inv_inv]

theorem allowed_inverse {B A time : ℝ} (i : Instruction) (hi : Allowed B A time i) :
    Allowed B A time (inverseInstruction i) := by
  cases i with
  | horizontal a z => simpa only [Allowed,inverseInstruction,norm_neg] using hi
  | spin g => exact entriesBound_inverse g B hi

theorem real_inverse (i : Instruction) (hi : RealInstruction i) :
    RealInstruction (inverseInstruction i) := by
  cases i with
  | horizontal a z =>
    exact ⟨hi.1,by simp only [map_neg,hi.2]⟩
  | spin g =>
    change barSwap g⁻¹ = g⁻¹
    rw [barSwap_inv,show barSwap g = g from hi]

def inverseWord {n : ℕ} (w : Fin n → Instruction) : Fin n → Instruction :=
  fun i => inverseInstruction (w i.rev)

theorem inverseWord_inverseWord {n : ℕ} (w : Fin n → Instruction) :
    inverseWord (inverseWord w) = w := by
  funext i
  simp only [inverseWord,Fin.rev_rev,inverseInstruction_inverseInstruction]

theorem inverseWord_bounded {B A time : ℝ} {n : ℕ} (w : Fin n → Instruction)
    (hw : WordBounded B A time w) : WordBounded B A time (inverseWord w) :=
  fun i => allowed_inverse (w i.rev) (hw i.rev)

theorem inverseWord_real {n : ℕ} (w : Fin n → Instruction) (hw : WordReal w) :
    WordReal (inverseWord w) := fun i => real_inverse (w i.rev) (hw i.rev)

/-- One positive time precedes every instruction and restart input for these
two proved primitive domains, even when their source radii/budgets differ. -/
def pairTime {B A M R N S : ℝ} (d : StepDomain B A M R) (e : StepDomain B A N S) : ℝ :=
  min (d.time/4) (e.time/4)

theorem pairTime_pos {B A M R N S : ℝ} (d : StepDomain B A M R)
    (e : StepDomain B A N S) : 0 < pairTime d e :=
  lt_min (div_pos d.time_pos (by norm_num)) (div_pos e.time_pos (by norm_num))

theorem pairTime_le_left {B A M R N S : ℝ} (d : StepDomain B A M R)
    (e : StepDomain B A N S) : pairTime d e ≤ d.time := by
  have h : pairTime d e ≤ d.time/4 := min_le_left _ _
  linarith [d.time_pos]

theorem pairTime_le_right {B A M R N S : ℝ} (d : StepDomain B A M R)
    (e : StepDomain B A N S) : pairTime d e ≤ e.time := by
  have h : pairTime d e ≤ e.time/4 := min_le_right _ _
  linarith [e.time_pos]

/-- Actual restarted composition on ANY two certified original domains.
The restart may be represented at another positive radius. Its original norm
bound and physical family equality are explicit, not inferred from carrier types. -/
theorem restarted_composition {B A M R N S : ℝ}
    (d : StepDomain B A M R) (e : StepDomain B A N S)
    (X : Record R) (Y : Record S) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ N)
    (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) (sigma : ℂ)
    (hsigma : ‖sigma‖ < pairTime d e)
    (hstart : toFamily S Y = toFamily d.radius (jointSum R d.radius ((X,a),sigma))) :
    ∀ tau : ℂ, ‖tau‖ < pairTime d e →
      toFamily e.radius (jointSum S e.radius ((Y,a),tau)) =
        toFamily d.radius (jointSum R d.radius ((X,a),sigma+tau)) := by
  have hd : 0 < pairTime d e := pairTime_pos d e
  have hds : pairTime d e ≤ d.time/4 := min_le_left _ _
  have hdf : pairTime d e ≤ e.time/4 := min_le_right _ _
  have hdFresh : pairTime d e < e.time := by linarith [e.time_pos]
  have hdd : pairTime d e+pairTime d e < d.time := by linarith [d.time_pos]
  obtain ⟨u,hu,huMin,hTheta⟩ := common_output_radius (min d.radius e.radius)
    (max d.bound e.bound) (lt_min d.radius_pos e.radius_pos)
  have hut : u < d.radius := huMin.trans_le (min_le_left _ _)
  have huv : u < e.radius := huMin.trans_le (min_le_right _ _)
  let F : ℂ → Record d.radius := fun z => jointSum R d.radius ((X,a),z)
  let G : ℂ → Record e.radius := fun z => jointSum S e.radius ((Y,a),z)
  have hshift (w : ℂ) (hw : ‖w‖ < pairTime d e) : ‖sigma+w‖ < d.time :=
    (norm_add_le sigma w).trans_lt ((add_lt_add hsigma hw).trans hdd)
  have hnorm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (pairTime d e)) :
      ‖z‖ < pairTime d e := by
    simpa only [Metric.mem_ball,dist_zero_right] using! hz
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 d.time) := by
    intro z hz
    have hz' : ‖z‖ < d.time := by simpa only [Metric.mem_ball,dist_zero_right] using! hz
    have hp : AnalyticAt ℂ (fun w : ℂ => ((X,a),w)) z := analyticAt_const.prod analyticAt_id
    exact (d.flow_analytic X a hX ha z hz').comp hp
  have hG : AnalyticOnNhd ℂ G (Metric.ball 0 (pairTime d e)) := by
    intro z hz
    have hp : AnalyticAt ℂ (fun w : ℂ => ((Y,a),w)) z := analyticAt_const.prod analyticAt_id
    exact (e.flow_analytic Y a hY ha z ((hnorm hz).trans hdFresh)).comp hp
  have hThetaF (z : ℂ) (hz : ‖z‖ < d.time) : theta groupedB u ‖F z‖ < 1 :=
    (theta_mono_mass u _ _ ((d.flow_bound X a hX ha z hz.le).trans
      (le_max_left d.bound e.bound))).trans_lt hTheta
  have hThetaG (z : ℂ) (hz : ‖z‖ < pairTime d e) : theta groupedB u ‖G z‖ < 1 :=
    (theta_mono_mass u _ _ ((e.flow_bound Y a hY ha z (hz.trans hdFresh).le).trans
      (le_max_right d.bound e.bound))).trans_lt hTheta
  have hinitial : toFamily d.radius (F sigma) = toFamily e.radius (G 0) :=
    hstart.symm.trans (e.flow_initial Y a hY ha).symm
  have h := shifted_radius_loss_family_unique u d.radius e.radius d.time (pairTime d e)
    hu d.radius_pos e.radius_pos hut huv hd F G a sigma hshift hF hG hinitial hThetaF hThetaG
    (fun z hz => d.flow_derivative X a hX ha u hu hut z hz (hThetaF z hz))
    (fun z hz => e.flow_derivative Y a hY ha u hu huv z (hz.trans hdFresh) (hThetaG z hz))
  intro tau htau
  exact (h tau htau).symm

/-- Genuine negative-time cancellation returns the ORIGINAL physical family,
including when the restarted point has a different source radius. -/
theorem restarted_reversal {B A M R N S : ℝ}
    (d : StepDomain B A M R) (e : StepDomain B A N S)
    (X : Record R) (Y : Record S) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ N)
    (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) (sigma : ℂ)
    (hsigma : ‖sigma‖ < pairTime d e)
    (hstart : toFamily S Y = toFamily d.radius (jointSum R d.radius ((X,a),sigma))) :
    toFamily e.radius (jointSum S e.radius ((Y,a),-sigma)) = toFamily R X := by
  have hneg : ‖-sigma‖ < pairTime d e := by simpa only [norm_neg] using hsigma
  have h := restarted_composition d e X Y hX hY a ha sigma hsigma hstart (-sigma) hneg
  have h0 : toFamily e.radius (jointSum S e.radius ((Y,a),-sigma)) =
      toFamily d.radius (jointSum R d.radius ((X,a),0)) := by
    simpa only [add_neg_cancel] using h
  exact h0.trans (d.flow_initial X a hX ha)

/-- One original instruction cancels its actual inverse on any bounded restart
with the same physical family. All certificates come from the common pair time. -/
theorem evalStep_inverse_restarted {B A M R N S : ℝ}
    (d : StepDomain B A M R) (e : StepDomain B A N S)
    (i : Instruction) (hi : Allowed B A (pairTime d e) i)
    (X : Record R) (Y : Record S) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ N)
    (hstart : toFamily S Y = toFamily d.radius
      (evalStep d i (allowed_mono (pairTime_le_left d e) i hi) X)) :
    toFamily e.radius (evalStep e (inverseInstruction i)
      (allowed_mono (pairTime_le_right d e) _ (allowed_inverse i hi)) Y) = toFamily R X := by
  cases i with
  | horizontal a z => exact restarted_reversal d e X Y hX hY a hi.1 z hi.2 hstart
  | spin g =>
    have hstart' : toFamily S Y = familyAction g (toFamily R X) := by
      simpa only [evalStep,spinMap,transport_toFamily] using hstart
    change toFamily e.radius (spinMap e g⁻¹ _ Y) = toFamily R X
    simp only [spinMap,transport_toFamily,hstart',familyAction_inverse_left]

end ProjectiveTwistorEinsteinGerms.OriginalFiniteWordReversal
