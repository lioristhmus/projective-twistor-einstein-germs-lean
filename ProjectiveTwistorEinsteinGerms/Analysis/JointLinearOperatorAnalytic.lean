module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCoefficientOperatorNorms
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Recover an operator-valued analytic family from the actual joint map,
using its derivative at ZERO in the linear input. The analytic radius then
depends on the operator family, not on a chosen nonzero input vector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.JointLinearOperatorAnalytic

open OriginalCoefficientOperatorNorms

variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

def inputInjection : E →L[ℂ] G × E :=
  (0 : E →L[ℂ] G).prod (ContinuousLinearMap.id ℂ E)

def partialAtZero (f : G × E → F) (z : G) : NormedOperator E F :=
  (fderiv ℂ f (z, 0)).comp inputInjection

theorem partialAtZero_eq (f : G × E → F) (z : G) (T : E →L[ℂ] F)
    (hf : DifferentiableAt ℂ f (z, 0)) (hs : ∀ v : E, f (z, v) = T v) :
    partialAtZero f z = T := by
  have he : HasFDerivAt (fun v : E => (z, v)) inputInjection (0 : E) := by
    simpa only [inputInjection, _root_.id] using
      (hasFDerivAt_const z (0 : E)).prodMk (hasFDerivAt_id (0 : E))
  have hd := hf.hasFDerivAt.comp (0 : E) he
  have hfun : (fun v : E => f (z, v)) = T := funext hs
  change HasFDerivAt (fun v : E => f (z, v)) (partialAtZero f z) 0 at hd
  rw [hfun] at hd
  exact hd.unique T.hasFDerivAt

variable [CompleteSpace F]

theorem partialAtZero_analyticAt (f : G × E → F) (z : G)
    (hf : AnalyticAt ℂ f (z, 0)) : AnalyticAt ℂ (partialAtZero f) z := by
  let P : NormedOperator (NormedOperator (G × E) F) (NormedOperator E F) :=
    (ContinuousLinearMap.compL ℂ E (G × E) F).flip inputInjection
  have hd : AnalyticAt ℂ (fun w : G => fderiv ℂ f (w, 0)) z :=
    hf.fderiv.comp (f := fun w : G => (w, 0)) (analyticAt_id.prod analyticAt_const)
  exact (P.analyticAt (fderiv ℂ f (z, 0))).comp
    (f := fun w : G => fderiv ℂ f (w, 0)) hd

end ProjectiveTwistorEinsteinGerms.JointLinearOperatorAnalytic
