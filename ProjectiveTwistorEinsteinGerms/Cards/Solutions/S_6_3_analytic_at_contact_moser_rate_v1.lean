module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_contact_moser_rate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter

open scoped Topology Interval BigOperators

local notation "Covector" => (P9Pt →L[ℂ] ℂ)

private theorem analyticAt_spatialCovectorDerivative_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E × P9Pt → Covector) (q₀ : E × P9Pt) (hA : AnalyticAt ℂ A q₀)
    (u v : P9Pt) :
    AnalyticAt ℂ (fun q : E × P9Pt => fderiv ℂ (fun x => A (q.1,x)) q.2 u v) q₀ := by
  let inj := ContinuousLinearMap.inr ℂ E P9Pt
  let eval := (ContinuousLinearMap.apply ℂ ℂ v).comp
    (ContinuousLinearMap.apply ℂ Covector ((0 : E),u))
  have hEval : AnalyticAt ℂ (fun D : (E × P9Pt) →L[ℂ] Covector => eval D) (fderiv ℂ A q₀) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := (E × P9Pt) →L[ℂ] Covector) (F := ℂ) eval _
  have hD : AnalyticAt ℂ (fun q => eval (fderiv ℂ A q)) q₀ :=
    hEval.comp (f := fderiv ℂ A) (x := q₀) hA.fderiv
  apply hD.congr
  filter_upwards [hA.eventually_analyticAt] with q hq
  have hi : HasFDerivAt (fun x : P9Pt => (q.1,x)) inj q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have h := (hq.differentiableAt.hasFDerivAt.comp q.2 hi).fderiv.symm
  have he := congrArg (fun D : P9Pt →L[ℂ] Covector => D u v) h
  simpa only [eval, inj, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply] using he

/-- The scalar readout of the horizontal equation is jointly holomorphic in
the same field parameters, path time, and spatial point at every place where
the transverse pivot is a unit. -/
private theorem analyticAt_contactMoserRate (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : E → P9Pt → Covector) (θ : E → ℂ) (ν : ℂ) (field : E → P9Pt → P9Pt)
    (q₀ : E × P9Pt)
    (hγ : AnalyticAt ℂ (fun q : E × P9Pt => γ q.1 q.2) q₀)
    (hθ : AnalyticAt ℂ θ q₀.1)
    (hY : AnalyticAt ℂ (fun q : E × P9Pt => field q.1 q.2) q₀)
    (unit : generationMoserPathForm (γ q₀.1) (θ q₀.1) q₀.2 (PrescribedMoserField.basis 0) ≠ 0) :
    AnalyticAt ℂ (fun q : E × P9Pt => contactMoserRate (γ q.1) (θ q.1) ν (field q.1) q.2) q₀ := by
  let α := fun q : E × P9Pt => generationMoserPathForm (γ q.1) (θ q.1) q.2
  let e := PrescribedMoserField.basis 0
  have hA : AnalyticAt ℂ α q₀ :=
    ((analyticAt_generationFlatModelForm q₀.2).comp analyticAt_snd).fun_add
      ((hθ.comp analyticAt_fst).fun_smul hγ)
  let β := fun (q : E × P9Pt) v => formDeriv (fun x => α (q.1,x)) q.2 v e
  have hβ (v : P9Pt) : AnalyticAt ℂ (fun q => β q v) q₀ :=
    (analyticAt_spatialCovectorDerivative_apply α q₀ hA v e).fun_sub
      (analyticAt_spatialCovectorDerivative_apply α q₀ hA e v)
  have hExpansion (v : P9Pt) : (∑ j : Fin 5, v j • PrescribedMoserField.basis j) = v := by
    funext j
    simp [PrescribedMoserField.basis, Finset.sum_apply, Pi.single_apply]
  have hSum (q : E × P9Pt) (v : P9Pt) :
      β q v = ∑ j : Fin 5, v j * β q (PrescribedMoserField.basis j) := by
    unfold β formDeriv
    conv_lhs => rw [← hExpansion v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, mul_sub]
  have hForm : AnalyticAt ℂ (fun q : E × P9Pt =>
      formDeriv (generationMoserPathForm (γ q.1) (θ q.1)) q.2 (field q.1 q.2) e) q₀ := by
    have h (j : Fin 5) : AnalyticAt ℂ (fun q : E × P9Pt => field q.1 q.2 j) q₀ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt _).comp hY
    have hsum : AnalyticAt ℂ (fun q : E × P9Pt =>
        ∑ j : Fin 5, field q.1 q.2 j * β q (PrescribedMoserField.basis j)) q₀ := by
      apply Finset.analyticAt_fun_sum
      intro j _
      exact (h j).fun_mul (hβ (PrescribedMoserField.basis j))
    exact hsum.congr (Eventually.of_forall (fun q => (hSum q (field q.1 q.2)).symm))
  have hG : AnalyticAt ℂ (fun q : E × P9Pt => γ q.1 q.2 e) q₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp hγ
  have hDen : AnalyticAt ℂ (fun q : E × P9Pt => α q e) q₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp hA
  exact ((analyticAt_const.fun_mul hG).fun_add hForm).fun_div hDen unit

/-- The card `T_6_3_analytic_at_contact_moser_rate`. -/
theorem S_6_3_analytic_at_contact_moser_rate_v1
    (card_h1 : T_6_3_analytic_at_generation_flat_model_form) :
    T_6_3_analytic_at_contact_moser_rate := by
  unfold T_6_3_analytic_at_contact_moser_rate
  intro E x_2 x_3 γ θ ν field q₀ hγ hθ hY unit
  exact @analyticAt_contactMoserRate card_h1 E x_2 x_3 γ θ ν field q₀ hγ hθ hY unit

end ProjectiveTwistorEinsteinGerms.Cards
