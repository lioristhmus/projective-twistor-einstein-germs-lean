module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointCoefficientPathDomain

/-!
Uniform norm control for the existing lifted series, and holomorphy of the
SAME inverse-defined Volterra solution at every point where its actual
operator is small. The initial vector may vary analytically. No auxiliary
solution field or input-dependent choice of a convergence radius is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformVolterraSolutionDomain

open AnalyticRadialLift AnalyticVolterraPath NormalFamilyPowerSeriesSum
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The actual lift has one norm bound on the whole closed unit input ball. -/
theorem liftedSum_norm_le (p : FormalMultilinearSeries ℂ (E × ℂ) F)
    (hp : Summable (fun n => ‖p n‖)) (y : E × ℂ) (hy : ‖y‖ ≤ 1) :
    ‖(liftSeries p).sum y‖ ≤ ∑' n, ‖p n‖ := by
  have hb (n : ℕ) : ‖liftSeries p n (fun _ => y)‖ ≤ ‖p n‖ := by
    have hd := diagonal_norm_le n (liftSeries p n) y 1 hy
    simp only [NNReal.coe_one, one_pow, mul_one] at hd
    exact hd.trans (coefficient_norm_le (p n))
  change ‖∑' n, liftSeries p n (fun _ => y)‖ ≤ ∑' n, ‖p n‖
  exact tsum_of_norm_bounded hp.hasSum hb

def constantPathLinear : F →ₗ[ℂ] Path F where
  toFun := ContinuousMap.const Segment
  map_add' u v := by ext s; rfl
  map_smul' c u := by ext s; rfl

def constantPathCLM : F →L[ℂ] Path F :=
  constantPathLinear.mkContinuous 1 (by
    intro v
    simpa only [one_mul] using!
      (ContinuousMap.norm_le (ContinuousMap.const Segment v) (norm_nonneg v)).mpr
        (fun _ => le_rfl))

theorem constantPathCLM_apply (v : F) :
    constantPathCLM v = ContinuousMap.const Segment v := rfl

variable [NormedSpace ℝ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F]

theorem analyticAt_operator_general
    (A : G → C(Segment, F →L[ℂ] F)) (z : G → ℂ) (x : G)
    (hA : AnalyticAt ℂ A x) (hz : AnalyticAt ℂ z x) :
    AnalyticAt ℂ (fun y => operator (A y) (z y)) x := by
  have hc : AnalyticAt ℂ
      (fun B : C(Segment, F →L[ℂ] F) => ContinuousPathOperator.coefficientCLM B)
      (A x) := by
    simpa only using! ContinuousLinearMap.analyticAt (𝕜 := ℂ)
      (E := C(Segment, F →L[ℂ] F)) (F := Path F →L[ℂ] Path F)
      (ContinuousPathOperator.coefficientCLM (F := F)) (A x)
  have hp : AnalyticAt ℂ
      (fun _ : G => (VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F)) x :=
    analyticAt_const
  have hm : AnalyticAt ℂ (fun y : G =>
      (VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F) *
        ContinuousPathOperator.coefficientCLM (A y)) x := by
    simpa only using! AnalyticAt.mul (𝕜 := ℂ) (A := Path F →L[ℂ] Path F)
      (E := G) hp (hc.comp (f := A) hA)
  have : IsBoundedSMul ℂ (Path F →L[ℂ] Path F) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := Path F →L[ℂ] Path F)
  exact AnalyticAt.smul (𝕜 := ℂ) (A := ℂ) (E := G)
    (F := Path F →L[ℂ] Path F) hz hm

/-- Analyticity is attached to the actual unit, away from zero time too. -/
theorem analyticAt_inverse_operator
    (A : G → C(Segment, F →L[ℂ] F)) (z : G → ℂ) (x : G)
    (hA : AnalyticAt ℂ A x) (hz : AnalyticAt ℂ z x)
    (hk : ‖operator (A x) (z x)‖ < 1) :
    AnalyticAt ℂ (fun y => Ring.inverse (1 + operator (A y) (z y))) x := by
  have hu := isUnit_one_add_operator (A x) (z x) hk
  have hi : AnalyticAt ℂ Ring.inverse (1 + operator (A x) (z x)) :=
    analyticOnNhd_inverse (𝕜 := ℂ) (A := Path F →L[ℂ] Path F) _ hu
  exact hi.comp (f := fun y => 1 + operator (A y) (z y))
    (analyticAt_const.add (analyticAt_operator_general A z x hA hz))

/-- The genuine inverse solution, including analytic variable initial data. -/
theorem analyticAt_variable_solution
    (A : G → C(Segment, F →L[ℂ] F)) (z : G → ℂ) (v : G → F) (x : G)
    (hA : AnalyticAt ℂ A x) (hz : AnalyticAt ℂ z x) (hv : AnalyticAt ℂ v x)
    (hk : ‖operator (A x) (z x)‖ < 1) :
    AnalyticAt ℂ (fun y => solution (A y) (z y) (v y)) x := by
  have hi := analyticAt_inverse_operator A z x hA hz hk
  have hc : AnalyticAt ℂ (fun y => ContinuousMap.const Segment (v y)) x := by
    simpa only [constantPathCLM_apply] using!
      (constantPathCLM.analyticAt (v x)).comp (f := v) hv
  exact ((ContinuousLinearMap.id ℂ (Path F →L[ℂ] Path F)).analyticAt_bilinear _).comp₂ hi hc

end ProjectiveTwistorEinsteinGerms.UniformVolterraSolutionDomain
