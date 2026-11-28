module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCoefficientOperatorNorms
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Genuine bounded bilinear application of a continuous operator path to
one vector. Source and target may be DIFFERENT original weighted spaces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ConstantOperatorPathApplication

open AnalyticRadialLift OriginalCoefficientOperatorNorms
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def applyPath (T : C(Segment, E →L[ℂ] F)) (v : E) : C(Segment, F) :=
  ⟨fun s => T s v, T.continuous.clm_apply continuous_const⟩

theorem applyPath_apply (T : C(Segment, E →L[ℂ] F)) (v : E) (s : Segment) :
    applyPath T v s = T s v := rfl

theorem applyPath_norm_le (T : C(Segment, E →L[ℂ] F)) (v : E) :
    ‖applyPath T v‖ ≤ ‖T‖ * ‖v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg v))).mpr
  intro s
  exact ((T s).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (T.norm_coe_le_norm s) (norm_nonneg v))

def applyPathLinear (T : C(Segment, E →L[ℂ] F)) : E →ₗ[ℂ] C(Segment, F) where
  toFun := applyPath T
  map_add' u v := by ext s; exact (T s).map_add u v
  map_smul' c v := by ext s; exact (T s).map_smul c v

def applyPathCLM (T : C(Segment, E →L[ℂ] F)) : NormedOperator E C(Segment, F) :=
  (applyPathLinear T).mkContinuous ‖T‖ (applyPath_norm_le T)

theorem applyPathCLM_apply (T : C(Segment, E →L[ℂ] F)) (v : E) :
    applyPathCLM T v = applyPath T v := rfl

theorem applyPathCLM_norm_le (T : C(Segment, E →L[ℂ] F)) : ‖applyPathCLM T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  exact applyPath_norm_le T

def applicationLinear : C(Segment, E →L[ℂ] F) →ₗ[ℂ] NormedOperator E C(Segment, F) where
  toFun := applyPathCLM
  map_add' T S := by ext v s; rfl
  map_smul' c T := by ext v s; rfl

def applicationCLM : NormedOperator C(Segment, E →L[ℂ] F)
    (NormedOperator E C(Segment, F)) := by
  let L : C(Segment, E →L[ℂ] F) →ₗ[ℂ] (E →L[ℂ] C(Segment, F)) := applicationLinear
  have hb : ∀ T, ‖L T‖ ≤ 1 * ‖T‖ := by
    intro T
    simpa only [one_mul] using! applyPathCLM_norm_le T
  exact LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := C(Segment, E →L[ℂ] F)) (F := E →L[ℂ] C(Segment, F))
    (σ := RingHom.id ℂ) L 1 hb

theorem applicationCLM_apply (T : C(Segment, E →L[ℂ] F)) (v : E) :
    applicationCLM T v = applyPath T v := rfl

theorem analyticAt_applyPath {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : G → C(Segment, E →L[ℂ] F)) (v : G → E) (x : G)
    (hT : AnalyticAt ℂ T x) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun y => applyPath (T y) (v y)) x := by
  have ha := (applicationCLM.analyticAt (T x)).comp (f := T) hT
  exact ((ContinuousLinearMap.id ℂ (E →L[ℂ] C(Segment, F))).analyticAt_bilinear _).comp₂ ha hv

variable [CompleteSpace F]

/-- One scalar-time operator path domain is chosen before ALL input vectors. -/
theorem exists_scalar_operator_path (T : ℂ → E →L[ℂ] F) (hT : AnalyticAt ℂ T 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℂ → C(Segment, E →L[ℂ] F),
      AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) r) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s : Segment, B z s = T (((s : ℝ) : ℂ) * z) := by
  let A : ℂ × ℂ → E →L[ℂ] F := fun y => T y.2
  have hA : AnalyticAt ℂ A ((0 : ℂ), (0 : ℂ)) :=
    hT.comp (x := ((0 : ℂ), (0 : ℂ))) (f := fun y : ℂ × ℂ => y.2) analyticAt_snd
  obtain ⟨P, r, hr, hP, hvalues⟩ := exists_radial_lift_common_ball A (0 : ℂ) hA
  obtain ⟨u, hu, hPu⟩ := hP.exists_ball_analyticOnNhd
  let δ : ℝ := min r u
  have hδ : 0 < δ := lt_min hr hu
  have hp (z : ℂ) {a : ℝ} (hz : ‖z‖ < a) :
      ((0 : ℂ), z) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) a := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖(0 : ℂ) - 0‖ ‖z - 0‖ < a
    simpa only [sub_self, sub_zero, norm_zero, max_eq_right (norm_nonneg z)] using hz
  let B : ℂ → C(Segment, E →L[ℂ] F) := fun z => P (0, z)
  refine ⟨δ, hδ, B, ?_, ?_⟩
  · intro z hz
    have hn : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact (hPu (0, z) (hp z (hn.trans_le (min_le_right r u)))).comp
      (x := z) (f := fun w : ℂ => ((0 : ℂ), w)) (analyticAt_const.prod analyticAt_id)
  · intro z hz s
    have hn : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact hvalues (0, z) (hp z (hn.trans_le (min_le_left r u))) s

end ProjectiveTwistorEinsteinGerms.ConstantOperatorPathApplication
