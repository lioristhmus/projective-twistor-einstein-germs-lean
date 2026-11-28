module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanVerticalChart

open FixedTangent PlaneWaves Spinor FiniteCurvature SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalFiniteWords
open OriginalFiniteWordCancellation OriginalStrictFiniteDomains
open OriginalCartanTransport OriginalCartanColumnExtension OriginalCartanNativePrimitives
open OriginalCartanNativeAnchorExtension CartanFiniteCoordinates OriginalCartanStandardExtension
open OriginalFlowPolynomialEvaluation OriginalNativeCartanChart
open DirectionalDerivatives
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinExponentialFlow
open OriginalSpinInfinitesimalTangentAction FullSpinBoundedParameters
open OriginalSpinGeneratorReadout
open scoped Topology BigOperators

theorem vertical_chart_step {n : ℕ} {A R M : ℝ} {w : Fin n → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) (hC : Constructed C)
    (d : StepDomain 2 A (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius*d.K^2 < outputRadius C.plan) (v : Fin 3 ⊕ Fin 3) :
    ∃ C' : Chart A R M (Fin.snoc w (verticalIndex v)) X₀, Constructed C' := by
  let D := alpha (LinearMap.toMatrix' (verticalFrame v))
  let F := beta (LinearMap.toMatrix' (verticalFrame v))
  have hD_bound : ∀ i j, ‖D i j‖ ≤ verticalBudget := fun i j => (verticalBudget_bounds v i j).1
  have hF_bound : ∀ i j, ‖F i j‖ ≤ verticalBudget := fun i j => (verticalBudget_bounds v i j).2
  obtain ⟨hD, hF, c, r, hr, hrC, hc⟩ := exists_vertical_extension d hd v verticalBudget
    verticalBudget_nonneg C.U 0 C.radius C.radius_pos C.analytic_record C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ))
    (C.analytic_columns 0 (Metric.mem_ball_self C.radius_pos))
    (fun i q hq f => C.anchor q hq i f) hD_bound hF_bound
  have hDF : tangentAction D F = verticalFrame v := by
    obtain ⟨_, _, h⟩ := recover_original_frame_generator (verticalFrame v) (verticalFrame_skew v)
    exact h
  let P := snocPlan C.plan d
  let s := min r (min (timeRadius verticalBudget) (commonTime P))
  have hs : 0 < s := lt_min hr
    (lt_min (timeRadius_pos verticalBudget verticalBudget_nonneg) (commonTime_pos P))
  have hsr : s ≤ r := min_le_left _ _
  have hsC : s ≤ C.radius := hsr.trans hrC
  have hst : s ≤ timeRadius verticalBudget := (min_le_right _ _).trans (min_le_left _ _)
  have hsP : s ≤ commonTime P := (min_le_right _ _).trans (min_le_right _ _)
  have hprod (y : (Fin n → ℂ) × ℂ) (hy : y ∈ Metric.ball (0, 0) s) :
      y.1 ∈ Metric.ball 0 C.radius ∧ ‖y.2‖ < timeRadius verticalBudget := by
    have h := ball_projections (0 : Fin n → ℂ) s y hy
    exact ⟨Metric.ball_subset_ball hsC h.1, h.2.trans_le hst⟩
  have hdom (x : Fin (n+1) → ℂ) (hx : x ∈ Metric.ball 0 s) :
      (snocIso n).symm x ∈ Metric.ball (0, 0) s := (snocIso_symm_mem_ball n s x).mpr hx
  have hentry (y : (Fin n → ℂ) × ℂ) (hy : y ∈ Metric.ball (0, 0) s) :
      EntriesBound (spinExp D F hD hF y.2) 2 :=
    entries_bound verticalBudget verticalBudget_nonneg D F hD hF hD_bound hF_bound y.2
      (hprod y hy).2.le
  have he : ∀ f, AnalyticOnNhd ℂ (fun y => verticalEvaluation d D F hD hF C.U y f)
      (Metric.ball (0, 0) s) := by
    intro f y hy
    have hrec : AnalyticAt ℂ
        (fun z : (Fin n → ℂ) × ℂ => verticalStep d D F hD hF (C.U z.1) z.2) y :=
      verticalStep_joint_analyticAt (E := Fin n → ℂ) d hd D F hD hF C.U y
        (C.analytic_record y.1 (hprod y hy).1) (hentry y hy)
    exact evaluation_analyticAt d.radius
      (fun z : (Fin n → ℂ) × ℂ => verticalStep d D F hD hF (C.U z.1) z.2) y hrec f
  have hstd := extension_to_standard (verticalIndex v) (verticalEvaluation d D F hD hF C.U)
    C.columns c s he (extensionLaw_mono hc hsr)
  let U' : (Fin (n+1) → ℂ) → Record d.radius :=
    fun x => verticalStep d D F hD hF (C.U (Fin.init x)) (x (Fin.last n))
  let a' : (Fin (n+1) → ℂ) → Fin (n+1) → Column := fun x => c ((snocIso n).symm x)
  let W : (Fin (n+1) → ℂ) → Fin (n+1) → Instruction := fun x =>
    Fin.snoc (C.word (Fin.init x)) (.spin (spinExp D F hD hF (x (Fin.last n)))⁻¹)
  have hallowed : ∀ x ∈ Metric.ball (0 : Fin (n+1) → ℂ) s,
      ∀ t : ℝ, ‖x‖ < t → WordBounded 2 A t (W x) := by
    intro x hx t ht i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [W, Fin.snoc_last, Allowed, snocIso_symm_apply] using
        entriesBound_inverse _ 2 (hentry _ (hdom x hx))
    · simpa only [W, Fin.snoc_castSucc] using
        C.coordinate_allowed (Fin.init x) (hprod _ (hdom x hx)).1 t
          ((init_norm_le x).trans_lt ht) j
  refine ⟨{
    plan := P
    strict := by exact strict_snoc C.plan C.strict d hd
    radius := s
    radius_pos := hs
    radius_time := hsP
    U := U'
    columns := a'
    word := W
    coordinate_allowed := hallowed
    native := ?_
    analytic_record := ?_
    analytic_columns := hstd.1
    mark_evaluation := ?_
    mark_columns := ?_
    anchor := ?_ }, ?_⟩
  · intro x hx
    have hold := chart_native_eq C (Fin.init x) (hprod _ (hdom x hx)).1
    have hnorm : ‖x‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hB := hallowed x hx (commonTime P) (hnorm.trans_le hsP)
    change toFamily (outputRadius (snocPlan C.plan d)) (U' x) =
      toFamily (outputRadius (snocPlan C.plan d)) (eval (snocPlan C.plan d) (W x) hB X₀)
    rw [outputRadius_snocPlan, eval_snocPlan]
    simp only [W, Fin.init_snoc, Fin.snoc_last]
    rw [← hold]
    exact congrArg (toFamily d.radius)
      (verticalStep_native d hd D F hD hF (C.U (Fin.init x)) (x (Fin.last n))
        (by simpa only [snocIso_symm_apply] using hentry _ (hdom x hx))).symm
  · intro x hx
    have hy := hprod _ (hdom x hx)
    have h := verticalStep_joint_analyticAt (E := Fin n → ℂ) d hd D F hD hF C.U
      ((snocIso n).symm x) (C.analytic_record _ hy.1) (hentry _ (hdom x hx))
    exact analyticAt_standardize
      (fun y : (Fin n → ℂ) × ℂ => verticalStep d D F hD hF (C.U y.1) y.2) x h
  · intro f
    change evaluation (outputRadius (snocPlan C.plan d)) (U' 0) f = _
    rw [outputRadius_snocPlan]
    change evaluation d.radius (verticalStep d D F hD hF (C.U 0) 0) f = _
    rw [verticalStep_initial d hd D F hD hF (C.U 0) f]
    exact C.mark_evaluation f
  · intro i
    have hinit := hc.2.1 (0 : (Fin n → ℂ) × ℂ) (Metric.mem_ball_self hr)
    have ha0 : a' 0 = Fin.snoc (C.columns 0) (Pi.single (verticalIndex v) (1 : ℂ)) := by
      simpa [a'] using! hinit
    rw [ha0]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.snoc_castSucc] using C.mark_columns j
  · intro x hx i f
    change directional (Pi.single i (1 : ℂ))
      (fun y => evaluation (outputRadius (snocPlan C.plan d)) (U' y) f) x = _
    rw [outputRadius_snocPlan]
    simpa only [a', U', verticalEvaluation, snocIso_symm_apply] using hstd.2.2.2.2 x hx i f
  · exact Constructed.vertical C hC d hd v D F hD hF hDF c r hr hrC hc _ rfl hsr rfl rfl rfl

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanVerticalChart
