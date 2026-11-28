module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_field_lipschitz_near
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter AnalyticRadialLift

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

/-- A joint analytic field gives a common state Lipschitz bound at nearby
real times. -/
private theorem analyticMoserField_lipschitzNear
    (V : ℂ × P9Pt → P9Pt) (a : ℝ) (z : P9Pt) (hV : AnalyticAt ℂ V ((a : ℂ),z)) :
    ∃ (r : ℝ) (L : NNReal), 0 < r ∧
      ∀ᶠ t : ℝ in 𝓝 a, LipschitzOnWith L (fun x => V ((t : ℂ),x)) (Metric.ball z r) := by
  obtain ⟨L, N, hN, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨r,L,hr,?_⟩
  have hNear : ∀ᶠ t : ℝ in 𝓝 a, (t : ℂ) ∈ Metric.ball (a : ℂ) r :=
    Complex.continuous_ofReal.continuousAt (Metric.ball_mem_nhds _ hr)
  filter_upwards [hNear] with t ht
  have hPair (x : P9Pt) (hx : x ∈ Metric.ball z r) : ((t : ℂ),x) ∈ N := by
    apply hball
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at ht hx ⊢
    exact ⟨ht,hx⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd := hLip.dist_le_mul ((t : ℂ),x) (hPair x hx) ((t : ℂ),y) (hPair y hy)
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hd

/-- The card `T_6_3_analytic_moser_field_lipschitz_near`. -/
theorem S_6_3_analytic_moser_field_lipschitz_near_v1 :
    T_6_3_analytic_moser_field_lipschitz_near := by
  unfold T_6_3_analytic_moser_field_lipschitz_near
  intro V a z hV
  exact @analyticMoserField_lipschitzNear V a z hV

end ProjectiveTwistorEinsteinGerms.Cards
