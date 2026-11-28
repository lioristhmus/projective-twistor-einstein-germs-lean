module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_and_jets_moser_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology BigOperators

private theorem scalarSpatialDerivativeJets
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ) (z v : P9Pt)
    (f h : ℂ × P9Pt → ℂ) (af : AnalyticAt ℂ f (0,z)) (ah : AnalyticAt ℂ h (0,z))
    (eqs : ∀ᶠ w in 𝓝 z, jetTrunc N (fun ε => f (ε,w)) = jetTrunc N (fun ε => h (ε,w))) :
    jetTrunc N (fun ε => fderiv ℂ (fun w => f (ε,w)) z v) =
      jetTrunc N (fun ε => fderiv ℂ (fun w => h (ε,w)) z v) := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (af.eventually_analyticAt.and ah.eventually_analyticAt)
  let S := Metric.ball z r
  have hbox (q : ℂ × P9Pt) (hq : q ∈ Metric.ball (0 : ℂ) r ×ˢ S) :
      AnalyticAt ℂ f q ∧ AnalyticAt ℂ h q := by
    apply hball
    rw [Prod.dist_eq,max_lt_iff]
    exact hq
  let a := (commute P9Pt S r f Metric.isOpen_ball hr fun q hq => (hbox q hq).1).2
  let b := (commute P9Pt S r h Metric.isOpen_ball hr fun q hq => (hbox q hq).2).2
  apply (basic N).2.2.2.2.2
  intro n hn
  have same : (fun w => ampTaylorCoeff (fun ε => f (ε,w)) n) =ᶠ[𝓝 z]
      (fun w => ampTaylorCoeff (fun ε => h (ε,w)) n) := by
    filter_upwards [eqs] with w hw
    have hEq := congrArg (fun c => jetCoeff N c n) hw
    rwa [reads,reads,ite_eq_left hn,ite_eq_left hn] at hEq
  have da := a n 1 z (Metric.mem_ball_self hr) (fun _ => v)
  have db := b n 1 z (Metric.mem_ball_self hr) (fun _ => v)
  simp only [iteratedFDeriv_one_apply] at da db
  rw [reads,reads,ite_eq_left hn,ite_eq_left hn,← da,← db,same.fderiv_eq (𝕜 := ℂ)]

private theorem spatialSliceDerivativeAt
    (M : ℂ × P9Pt → P9Pt) (ε : ℂ) (z v : P9Pt) (h : AnalyticAt ℂ M (ε,z)) :
    fderiv ℂ (fun w => M (ε,w)) z v = fderiv ℂ M (ε,z) (0,v) := by
  have hslice := (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z)
  have hd := (h.differentiableAt.hasFDerivAt.comp z hslice).fderiv
  rw [show fderiv ℂ (fun w => M (ε,w)) z = _ from hd]
  rfl

private theorem analyticAndJets_moserVariation (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ) (z v : P9Pt) (M H : ℂ × P9Pt → P9Pt)
    (hM : AnalyticAt ℂ M (0,z)) (hH : AnalyticAt ℂ H (0,z))
    (eqs : ∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => M (ε,w)) = jetTruncVec N (fun ε => H (ε,w))) :
    let dM := fun ε => fderiv ℂ (fun w => M (ε,w)) z v
    let dH := fun ε => fderiv ℂ (fun w => H (ε,w)) z v
    AnalyticAt ℂ dM 0 ∧ AnalyticAt ℂ dH 0 ∧ jetTruncVec N dM = jetTruncVec N dH := by
  dsimp only
  let E := ContinuousLinearMap.apply ℂ P9Pt ((0 : ℂ),v)
  have slice (A : ℂ × P9Pt → P9Pt) (hA : AnalyticAt ℂ A (0,z)) :
      ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ A (ε,z) := by
    have hC : ContinuousAt (fun ε : ℂ => (ε,z)) 0 := continuousAt_id.prodMk continuousAt_const
    exact hC.tendsto.eventually hA.eventually_analyticAt
  have variation (A : ℂ × P9Pt → P9Pt) (hA : AnalyticAt ℂ A (0,z)) :
      AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => A (ε,w)) z v) 0 := by
    have hEval : AnalyticAt ℂ (fun d : (ℂ × P9Pt) →L[ℂ] P9Pt => E d) (fderiv ℂ A (0,z)) :=
      E.analyticAt _
    have ha := analyticAt_amplitude_slice (hEval.comp (f := fderiv ℂ A) (x := (0,z)) hA.fderiv)
    exact ha.congr ((slice A hA).mono fun ε hε => (spatialSliceDerivativeAt A ε z v hε).symm)
  refine ⟨variation M hM,variation H hH,?_⟩
  funext j
  let pr : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have coord (A : ℂ × P9Pt → P9Pt) (hA : AnalyticAt ℂ A (0,z)) :
      jetTrunc N (fun ε => fderiv ℂ (fun w => A (ε,w)) z v j) =
        jetTrunc N (fun ε => fderiv ℂ (fun w => A (ε,w) j) z v) := by
    apply jetTrunc_congr_germ
    filter_upwards [slice A hA] with ε hε
    have hs : AnalyticAt ℂ (fun w => A (ε,w)) z :=
      hε.comp (f := fun w : P9Pt => (ε,w)) (x := z) (analyticAt_const.prod analyticAt_id)
    have hd := (pr.hasFDerivAt.comp z hs.differentiableAt.hasFDerivAt).fderiv
    have h := congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) hd
    exact h.symm
  have aj (A : ℂ × P9Pt → P9Pt) (hA : AnalyticAt ℂ A (0,z)) :
      AnalyticAt ℂ (fun q => A q j) (0,z) :=
    (pr.analyticAt _).comp hA
  have eq := scalarSpatialDerivativeJets commute reads basic N z v (fun q => M q j) (fun q => H q j)
    (aj M hM) (aj H hH) (eqs.mono fun _ e => congrFun e j)
  exact (coord M hM).trans (eq.trans (coord H hH).symm)

/-- The card `T_6_3_analytic_and_jets_moser_variation`. -/
theorem S_6_3_analytic_and_jets_moser_variation_v1
    (h1 : T_6_3_analytic_at_amplitude_slice)
    (h2 : T_6_3_jet_trunc_congr_germ)
    (h3 : T_6_amp_coeff_spatial_deriv)
    (h4 : T_6_jet_coeff_trunc_formula)
    (h5 : T_5_jet_coeff_basic) :
    T_6_3_analytic_and_jets_moser_variation := by
  unfold T_6_3_analytic_and_jets_moser_variation
  intro N z v M H hM hH eqs
  exact @analyticAndJets_moserVariation h1 h2 h3 h4 h5 N z v M H hM hH eqs

end ProjectiveTwistorEinsteinGerms.Cards
