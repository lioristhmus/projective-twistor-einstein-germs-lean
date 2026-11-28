module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCommonFlowTraces
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformSpinFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNormalSpinCovariance

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters FullSpinUniformDirectionBound
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction FullSpinRecordCompatibility
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalRadiusLossBanachFlow OriginalJointRecordSeries OriginalFlowRadiusCoherence
open OriginalSpinLeadingRecordCovariance
open OriginalSpinTransportedCurve OriginalRecordInvolution OriginalFormalInvolution OriginalFlowInvolution
open OriginalFiniteStepDomains OriginalFiniteWords OriginalStrictFiniteDomains OriginalNormalFiniteDomains
open scoped ComplexConjugate

def spinTime {B A M R : ℝ} (d : StepDomain B A M R)
    (e : StepDomain B ((4*B^2)*A) d.bound d.radius) : ℝ := min d.time e.time

/-- The SAME second actual domain receives either the evolved record before
Spin,or the bounded Spin-transformed initial record and direction before flow. -/
def SpinLaw {B A M R : ℝ} (d : StepDomain B A M R)
    (e : StepDomain B ((4*B^2)*A) d.bound d.radius) : Prop :=
  ∀ (g : Spin) (hg : EntriesBound g B) (X : Record R) (a : EuclideanSpace ℂ Index),
    ‖X‖ ≤ M → ‖a‖ ≤ A → ∀ z : ℂ, ‖z‖ < spinTime d e →
      spinMap e g hg (jointSum R d.radius ((X,a),z)) =
        jointSum d.radius e.radius ((spinMap d g hg X,directionAction g a),z)

/-- Actual full-Spin covariance for ANY two compatible certified domains.
Auxiliary equation radii are chosen from bounds before ALL g/inputs/times.
The two output values agree at the SAME existing positive radius e.radius. -/
theorem step_spin_covariance {B A M R : ℝ} (d : StepDomain B A M R) (hB : 0 ≤ B)
    (e : StepDomain B ((4*B^2)*A) d.bound d.radius) : SpinLaw d e := by
  obtain ⟨P,hP,hPt,hThetaP⟩ := common_output_radius d.radius d.bound d.radius_pos
  obtain ⟨V,J,hV,_hVP,_hJ,hLower⟩ := uniform_admissible_parent B P hB hP
  obtain ⟨u,hu,huMin,hThetaU⟩ := common_output_radius (min e.radius V) e.bound (lt_min e.radius_pos hV)
  have hue : u < e.radius := huMin.trans_le (min_le_left _ _)
  have huV : u ≤ V := (huMin.trans_le (min_le_right _ _)).le
  have lower (g : Spin) (hg : EntriesBound g B) : Admissible g P u J :=
    admissible_shrink_target g P V J u (hLower g hg).1 hu huV
  have htime : 0 < spinTime d e := lt_min d.time_pos e.time_pos
  have htd : spinTime d e ≤ d.time := min_le_left _ _
  have hte : spinTime d e ≤ e.time := min_le_right _ _
  intro g hg X a hX ha
  let Xg : Record d.radius := spinMap d g hg X
  let ag : EuclideanSpace ℂ Index := directionAction g a
  have hXg : ‖Xg‖ ≤ d.bound := spinMap_norm d g hg X hX
  have hag : ‖ag‖ ≤ (4*B^2)*A := directionAction_uniform g B A hB hg a ha
  let Y : ℂ → Record d.radius := fun z => jointSum R d.radius ((X,a),z)
  let Z : ℂ → Record e.radius := fun z => jointSum d.radius e.radius ((Xg,ag),z)
  let U : Set ℂ := Metric.ball 0 (spinTime d e)
  have hnorm {z : ℂ} (hz : z ∈ U) : ‖z‖ < spinTime d e := by
    simpa only [U,Metric.mem_ball,dist_zero_right] using hz
  have hY : AnalyticOnNhd ℂ Y U := by
    intro z hz
    exact AnalyticAt.comp (f := fun w : ℂ => ((X,a),w)) (g := jointSum R d.radius)
      (d.flow_analytic X a hX ha z ((hnorm hz).trans_le htd))
      (analyticAt_const.prod analyticAt_id)
  have hZ : AnalyticOnNhd ℂ Z U := by
    intro z hz
    exact AnalyticAt.comp (f := fun w : ℂ => ((Xg,ag),w)) (g := jointSum d.radius e.radius)
      (e.flow_analytic Xg ag hXg hag z ((hnorm hz).trans_le hte))
      (analyticAt_const.prod analyticAt_id)
  have hYbound (z : ℂ) (hz : z ∈ U) : ‖Y z‖ ≤ d.bound :=
    d.flow_bound X a hX ha z ((hnorm hz).trans_le htd).le
  have hZbound (z : ℂ) (hz : z ∈ U) : ‖Z z‖ ≤ e.bound :=
    e.flow_bound Xg ag hXg hag z ((hnorm hz).trans_le hte).le
  have hThetaY (z : ℂ) (hz : z ∈ U) : theta groupedB P ‖Y z‖ < 1 :=
    (theta_mono_mass P _ _ (hYbound z hz)).trans_lt hThetaP
  have hThetaTransport (z : ℂ) (hz : z ∈ U) :
      theta groupedB u ‖transport g d.radius e.radius e.K (e.admissible g hg) (Y z)‖ < 1 :=
    (theta_mono_mass u _ _ (spinMap_norm e g hg (Y z) (hYbound z hz))).trans_lt hThetaU
  have hThetaZ (z : ℂ) (hz : z ∈ U) : theta groupedB u ‖Z z‖ < 1 :=
    (theta_mono_mass u _ _ (hZbound z hz)).trans_lt hThetaU
  have hinitial : familyAction g (toFamily d.radius (Y 0)) = toFamily e.radius (Z 0) := by
    calc
      _ = familyAction g (toFamily R X) := congrArg (familyAction g) (d.flow_initial X a hX ha)
      _ = toFamily d.radius Xg := by simp only [Xg,spinMap,transport_toFamily]
      _ = _ := (e.flow_initial Xg ag hXg hag).symm
  have hfamily := transported_family_unique_on g d.radius e.radius P u e.radius e.K J
    (e.admissible g hg) hP hPt hu hue e.radius_pos hue (lower g hg) Y Z a U
    Metric.isOpen_ball (convex_ball (0 : ℂ) (spinTime d e)).isPreconnected
    (by simpa only [U,Metric.mem_ball,dist_self] using htime)
    hY hZ hinitial hThetaY hThetaTransport hThetaZ
    (fun z hz => d.flow_derivative X a hX ha P hP hPt z ((hnorm hz).trans_le htd) (hThetaY z hz))
    (fun z hz => e.flow_derivative Xg ag hXg hag u hu hue z ((hnorm hz).trans_le hte) (hThetaZ z hz))
  intro z hz
  apply record_toFamily_injective e.radius e.radius_pos
  have hzU : z ∈ U := by simpa only [U,Metric.mem_ball,dist_zero_right] using hz
  simpa only [Y,Z,Xg,ag,spinMap,transport_toFamily] using hfamily hzU

/-- Normal and strict domains for the SAME covariant routes,selected before
every bounded actual full-Spin element,input,direction and common time. -/
theorem uniform_normal_spin_domains (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ d : StepDomain B A M R, Normal d ∧ d.radius*d.K^2 < R ∧
      ∃ e : StepDomain B ((4*B^2)*A) d.bound d.radius,
        Normal e ∧ e.radius*e.K^2 < d.radius ∧ 0 < spinTime d e ∧ SpinLaw d e := by
  obtain ⟨d,hd,hnd⟩ := nonempty_normal_strict_stepDomain B A M R hB hA hM hR
  have hA' : 0 ≤ (4*B^2)*A := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hA
  obtain ⟨e,he,hne⟩ := nonempty_normal_strict_stepDomain B ((4*B^2)*A) d.bound d.radius
    hB hA' d.bound_nonneg d.radius_pos
  exact ⟨d,hnd,hd,e,hne,he,lt_min d.time_pos e.time_pos,step_spin_covariance d hB e⟩

/-- Conjugate time is the SAME actual flow on the SAME numerical domain;
the conjugated series is genuinely summable,not only a total-value identity. -/
theorem step_conjugate_time_convergence {B A M R : ℝ} (d : StepDomain B A M R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (hX : ‖X‖ ≤ M) (ha : ‖a‖ ≤ A)
    (z : ℂ) (hz : ‖z‖ ≤ d.time) :
    cRecord d.radius (jointSum R d.radius ((X,a),z)) =
      jointSum R d.radius ((cRecord R X,cDirection a),conj z) ∧
      Summable (fun v => jointTerm R d.radius v ((cRecord R X,cDirection a),conj z)) := by
  refine ⟨?_,?_⟩
  · simpa only [parameterKappa] using jointSum_kappa R d.radius ((X,a),z)
  · simpa only [parameterKappa] using
      (joint_summable_kappa R d.radius ((X,a),z)).mpr (d.flow_summable X a hX ha z hz)

/-- Two genuine original flow representatives with the same physical input agree
at every legitimate common positive target. Both source summabilities are proved
by their actual domains before target restriction transports either infinite sum. -/
theorem flow_at_common_radius {B A C M R N S : ℝ}
    (d : StepDomain B A M R) (e : StepDomain B C N S)
    (X : Record R) (Y : Record S) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ N)
    (hXY : toFamily R X = toFamily S Y) (a : EuclideanSpace ℂ Index)
    (ha : ‖a‖ ≤ A) (ha' : ‖a‖ ≤ C) (z : ℂ) (hz : ‖z‖ ≤ d.time) (hz' : ‖z‖ ≤ e.time)
    (u : ℝ) (hu : 0 < u) (hud : u ≤ d.radius) (hue : u ≤ e.radius) :
    restriction u d.radius hu d.radius_pos hud (jointSum R d.radius ((X,a),z)) =
      restriction u e.radius hu e.radius_pos hue (jointSum S e.radius ((Y,a),z)) := by
  rw [jointSum_target_restriction R d.radius u d.radius_pos hu hud ((X,a),z)
      (d.flow_summable X a hX ha z hz),
    jointSum_target_restriction S e.radius u e.radius_pos hu hue ((Y,a),z)
      (e.flow_summable Y a hY ha' z hz')]
  unfold jointSum
  apply tsum_congr
  intro v
  simp only [jointTerm,hXY]

theorem evalStep_physical_congr {B A C M R N S : ℝ}
    (d : StepDomain B A M R) (e : StepDomain B C N S)
    (i : Instruction) (hi : Allowed B A d.time i) (hi' : Allowed B C e.time i)
    (X : Record R) (Y : Record S) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ N)
    (hXY : toFamily R X = toFamily S Y) :
    toFamily d.radius (evalStep d i hi X) = toFamily e.radius (evalStep e i hi' Y) := by
  cases i with
  | horizontal a z =>
    let u : ℝ := min d.radius e.radius/2
    have hm : 0 < min d.radius e.radius := lt_min d.radius_pos e.radius_pos
    have hu : 0 < u := half_pos hm
    have hud : u ≤ d.radius := (half_lt_self hm).le.trans (min_le_left _ _)
    have hue : u ≤ e.radius := (half_lt_self hm).le.trans (min_le_right _ _)
    have h := congrArg (toFamily u)
      (flow_at_common_radius d e X Y hX hY hXY a hi.1 hi'.1 z hi.2.le hi'.2.le u hu hud hue)
    simpa only [evalStep,restriction_toFamily] using h
  | spin g =>
    simpa only [evalStep,spinMap,transport_toFamily] using congrArg (familyAction g) hXY

/-- The SAME finite word has the same physical value on ANY two certified Plans
and physical representatives. Actual output norms propagate through the induction. -/
theorem eval_physical_congr {B A C R M : ℝ} {n : ℕ} (p : Plan B A n R M) :
    ∀ {S N : ℝ} (q : Plan B C n S N) (w : Fin n → Instruction)
      (hp : WordBounded B A (commonTime p) w) (hq : WordBounded B C (commonTime q) w)
      (X : Record R) (Y : Record S), ‖X‖ ≤ M → ‖Y‖ ≤ N → toFamily R X = toFamily S Y →
      toFamily (outputRadius p) (eval p w hp X) = toFamily (outputRadius q) (eval q w hq Y) := by
  induction p with
  | nil hR hM =>
    intro S N q w hp hq X Y hX hY hXY
    cases q
    exact hXY
  | cons d tail ih =>
    intro S N q w hp hq X Y hX hY hXY
    cases q with
    | cons e rest =>
      have hd := head_allowed (s := d.time) (t := commonTime tail) w hp
      have he := head_allowed (s := e.time) (t := commonTime rest) w hq
      have ht := tail_bounded (s := d.time) (t := commonTime tail) w hp
      have hr := tail_bounded (s := e.time) (t := commonTime rest) w hq
      have h := ih rest (Fin.tail w) ht hr (evalStep d (w 0) hd X) (evalStep e (w 0) he Y)
        (evalStep_norm d (w 0) hd X hX) (evalStep_norm e (w 0) he Y hY)
        (evalStep_physical_congr d e (w 0) hd he X Y hX hY hXY)
      simpa only [outputRadius,eval] using h

end ProjectiveTwistorEinsteinGerms.OriginalNormalSpinCovariance
