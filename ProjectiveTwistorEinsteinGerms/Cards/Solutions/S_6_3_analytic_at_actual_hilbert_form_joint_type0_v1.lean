module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_form_joint_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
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

private theorem nullDir_analyticAt (c : Bool × Bool) (w : P9Pt) (p : Index) :
    AnalyticAt ℂ (fun v => nullDir c (hitDir v) p) w := by
  unfold nullDir hitDir p1Spinor
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const.fun_mul (modelCoordinate_analyticAt w 4)
  · exact (modelCoordinate_analyticAt w 3).fun_mul analyticAt_const
  · exact (modelCoordinate_analyticAt w 3).fun_mul (modelCoordinate_analyticAt w 4)

/-- The Hilbert form is jointly holomorphic in the original parameters and
the hit coordinates provided the actual metric and radial frame are jointly
holomorphic at the corresponding point. -/
private theorem analyticAt_actualHilbertForm_joint (hitBase_analyticAt : T_6_3_hit_base_analytic_at)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {ι : Type} (e : ι ≃ Bool × Bool) (i : ι)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (v : U × P9Pt)
    (hg : ∀ p q, AnalyticAt ℂ (fun w : U × Point => g w.1 w.2 p q)
      (v.1, hitBase (e i) v.2))
    (hF : ∀ p q, AnalyticAt ℂ (fun w : U × Point => F w.1 w.2 p q)
      (v.1, hitBase (e i) v.2)) :
    AnalyticAt ℂ (fun w : U × P9Pt => hilbertForm (g w.1) (F w.1) e i w.2) v := by
  let base := fun w : U × P9Pt => (w.1, hitBase (e i) w.2)
  have hb : AnalyticAt ℂ base v :=
    analyticAt_fst.prod ((hitBase_analyticAt (e i) v.2).comp analyticAt_snd)
  have hdir (p : Index) :
      AnalyticAt ℂ (fun w : U × P9Pt => canonDir (F w.1) (e i) w.2 p) v := by
    unfold canonDir Matrix.mulVec dotProduct
    apply Finset.analyticAt_fun_sum
    intro q _
    exact ((hF p q).comp (f := base) (x := v) hb).fun_mul
      ((nullDir_analyticAt (e i) v.2 q).comp analyticAt_snd)
  have hcovec (q : Index) :
      AnalyticAt ℂ (fun w : U × P9Pt => hilbertCovec (g w.1) (F w.1) (e i) w.2 q) v := by
    unfold hilbertCovec
    apply Finset.analyticAt_fun_sum
    intro p _
    exact (hdir p).fun_mul ((hg p q).comp (f := base) (x := v) hb)
  unfold hilbertForm
  apply Finset.analyticAt_fun_sum
  intro q _
  exact (hcovec q).fun_smul analyticAt_const

/-- The card `T_6_3_analytic_at_actual_hilbert_form_joint_type0`. -/
theorem S_6_3_analytic_at_actual_hilbert_form_joint_type0_v1
    (h1 : T_6_3_hit_base_analytic_at) :
    T_6_3_analytic_at_actual_hilbert_form_joint_type0 := by
  unfold T_6_3_analytic_at_actual_hilbert_form_joint_type0
  intro U x_2 x_3 ι e i g F v hg hF
  exact @analyticAt_actualHilbertForm_joint h1 U x_2 x_3 ι e i g F v hg hF

end ProjectiveTwistorEinsteinGerms.Cards
