module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_gap_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_form_joint_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

open scoped Topology BigOperators

/-- Joint analyticity of the actual, signed Hilbert gap in the fixed model
chart, with exactly the parameterized metric and frame supplied as inputs. -/
private theorem analyticAt_actualHilbertGap_joint
    (analyticAt_actualHilbertForm_joint : T_6_3_analytic_at_actual_hilbert_form_joint_type0)
    (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (v : U × P9Pt)
    (hχ : AnalyticAt ℂ (P.toPhysical i) v.2)
    (hg : ∀ p q, AnalyticAt ℂ (fun w : U × Point => g w.1 w.2 p q)
      (v.1, hitBase (P.physicalChart i) (P.toPhysical i v.2)))
    (hF : ∀ p q, AnalyticAt ℂ (fun w : U × Point => F w.1 w.2 p q)
      (v.1, hitBase (P.physicalChart i) (P.toPhysical i v.2))) :
    AnalyticAt ℂ (fun w : U × P9Pt => actualHilbertGap P (g w.1) (F w.1) i w.2) v := by
  let χ := fun w : U × P9Pt => (w.1, P.toPhysical i w.2)
  have hLift : AnalyticAt ℂ χ v := analyticAt_fst.prod (hχ.comp analyticAt_snd)
  have hForm := (analyticAt_actualHilbertForm_joint P.physicalChart i g F (χ v) hg hF).comp hLift
  have hSigned := hForm.fun_const_smul (c := generationHilbertFrameSign i)
  have hD : AnalyticAt ℂ (fun w : U × P9Pt => fderiv ℂ (P.toPhysical i) w.2) v :=
    hχ.fderiv.comp analyticAt_snd
  have hComp := ((ContinuousLinearMap.compL ℂ P9Pt P9Pt ℂ).analyticAt_bilinear _).comp₂ hSigned hD
  exact hComp.fun_sub ((analyticAt_generationFlatModelForm v.2).comp analyticAt_snd)

/-- The card `T_6_3_analytic_at_actual_hilbert_gap_joint`. -/
theorem S_6_3_analytic_at_actual_hilbert_gap_joint_v1
    (card_h1 : T_6_3_analytic_at_actual_hilbert_form_joint_type0)
    (card_h2 : T_6_3_analytic_at_generation_flat_model_form) :
    T_6_3_analytic_at_actual_hilbert_gap_joint := by
  unfold T_6_3_analytic_at_actual_hilbert_gap_joint
  intro U x_2 x_3 P i g F v hχ hg hF
  exact @analyticAt_actualHilbertGap_joint card_h1 card_h2 U x_2 x_3 P i g F v hχ hg hF

end ProjectiveTwistorEinsteinGerms.Cards
