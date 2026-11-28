module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

open scoped Topology BigOperators

private theorem modelCoordinate_analyticAt (w : P9Pt) (j : Fin 5) :
    AnalyticAt ℂ (fun x : P9Pt => x j) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt w

/-- The fixed Darboux one-form is holomorphic as a covector field. -/
private theorem analyticAt_generationFlatModelForm (z : P9Pt) : AnalyticAt ℂ k5AlphaCLM z := by
  unfold k5AlphaCLM
  exact (analyticAt_const.fun_add
    ((modelCoordinate_analyticAt z 2).fun_smul analyticAt_const)).fun_add
    ((modelCoordinate_analyticAt z 3).fun_smul analyticAt_const)

/-- The card `T_6_3_analytic_at_generation_flat_model_form`. -/
theorem S_6_3_analytic_at_generation_flat_model_form_v1 :
    T_6_3_analytic_at_generation_flat_model_form := by
  unfold T_6_3_analytic_at_generation_flat_model_form
  intro z
  exact @analyticAt_generationFlatModelForm z

end ProjectiveTwistorEinsteinGerms.Cards
