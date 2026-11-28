module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Set Filter

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

private theorem actualMoserRealFlow_hasDerivAt {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt) (f : MoserPath)
    (hf : MoserPathSolves (actualMoserRescaledField P i g F) q f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (actualMoserRealFlow f)
      (actualGenerationMoserField P i g F (q.1,(t : ℂ),actualMoserRealFlow f t)) t := by
  let clock := fun u : ℝ => (u + 1) / 3
  have hclock : HasDerivAt clock (1 / 3 : ℝ) t :=
    ((hasDerivAt_id t).add_const 1).div_const 3
  have hx : clock t ∈ Ioo (0 : ℝ) 1 := by
    change 0 < (t + 1) / 3 ∧ (t + 1) / 3 < 1
    constructor <;> linarith [ht.1,ht.2]
  have h := (hf.2.2 _ hx).scomp t hclock
  have hθ : 3 * (clock t : ℂ) - 1 = (t : ℂ) := by
    push_cast [clock]
    ring
  let x := actualMoserRealFlow f t
  have he : (1 / 3 : ℝ) • ((3 : ℂ) • actualGenerationMoserField P i g F (q.1,(t : ℂ),x)) =
      actualGenerationMoserField P i g F (q.1,(t : ℂ),x) := by
    ext j
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    norm_num [← mul_assoc]
  change HasDerivAt (actualMoserRealFlow f)
    ((1 / 3 : ℝ) • ((3 : ℂ) • actualGenerationMoserField P i g F
      (q.1,3 * (clock t : ℂ) - 1,x))) t at h
  rwa [hθ,he] at h

/-- The card `T_6_3_actual_moser_real_flow_has_deriv_at`. -/
theorem S_6_3_actual_moser_real_flow_has_deriv_at_v1 :
    T_6_3_actual_moser_real_flow_has_deriv_at := by
  unfold T_6_3_actual_moser_real_flow_has_deriv_at
  intro U x_2 x_3 P i g F q f hf t ht
  exact @actualMoserRealFlow_hasDerivAt U x_2 x_3 P i g F q f hf t ht

end ProjectiveTwistorEinsteinGerms.Cards
