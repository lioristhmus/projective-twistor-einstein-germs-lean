module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_2_formal_metric_polynomial_truncation
public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- Every complex polynomial in the four coordinates is an analytic function whose
Taylor series at the origin is the polynomial itself. -/
theorem S_3_2_formal_metric_polynomial_truncation_v1.poly_taylor
    (p : MvPolynomial Index ℂ) :
    ∃ h : AnalyticAt ℂ (fun x : Index → ℂ => MvPolynomial.eval x p) 0,
      ActualSpinTaylor.taylor (fun x : Index → ℂ => MvPolynomial.eval x p) h =
        (p : MvPowerSeries Index ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hf : (fun x : Index → ℂ => MvPolynomial.eval x (MvPolynomial.C a)) =
        fun _ => a := by
      funext x
      exact MvPolynomial.eval_C a
    rw [hf, MvPolynomial.coe_C]
    exact ⟨analyticAt_const, ActualSpinTaylor.taylor_constant a⟩
  | add p q hp hq =>
    obtain ⟨hp', ep⟩ := hp
    obtain ⟨hq', eq'⟩ := hq
    have hf : (fun x : Index → ℂ => MvPolynomial.eval x (p + q)) =
        (fun x : Index → ℂ => MvPolynomial.eval x p) +
          (fun x : Index → ℂ => MvPolynomial.eval x q) := by
      funext x
      simp only [map_add, Pi.add_apply]
    rw [hf, MvPolynomial.coe_add]
    refine ⟨hp'.add hq', ?_⟩
    rw [ActualSpinTaylor.taylor_add _ _ hp' hq', ep, eq']
  | mul_X p n hp =>
    obtain ⟨hp', ep⟩ := hp
    have hX : AnalyticAt ℂ (fun x : Index → ℂ => x n) 0 :=
      (ContinuousLinearMap.proj n : (Index → ℂ) →L[ℂ] ℂ).analyticAt 0
    have hf : (fun x : Index → ℂ => MvPolynomial.eval x (p * MvPolynomial.X n)) =
        (fun x : Index → ℂ => MvPolynomial.eval x p) * (fun x : Index → ℂ => x n) := by
      funext x
      simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply]
    rw [hf, MvPolynomial.coe_mul, MvPolynomial.coe_X]
    refine ⟨hp'.mul hX, ?_⟩
    rw [ActualSpinTaylor.taylor_mul _ _ hp' hX, ep, ActualRadialNormalBridge.taylor_coordinate n]

theorem S_3_2_formal_metric_polynomial_truncation_v1 :
    T_3_2_formal_metric_polynomial_truncation := by
  unfold T_3_2_formal_metric_polynomial_truncation
  intro g hg N
  let p : Index → Index → MvPolynomial Index ℂ :=
    fun i j => MvPowerSeries.truncTotal (N + 1) (g i j)
  let P : ActualMarkedMetricTaylor.MetricField := fun x i j => MvPolynomial.eval x (p i j)
  have hP : ∀ i j, AnalyticAt ℂ (fun x => P x i j) 0 := fun i j =>
    (S_3_2_formal_metric_polynomial_truncation_v1.poly_taylor (p i j)).1
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro x i j
    simp only [P, p, hg.1 i j]
  · funext i j
    have h0 : MvPowerSeries.constantCoeff (g i j) = metric i j := by
      have h := congrFun (congrFun hg.2 i) j
      rw [ActualMarkedMetricTaylor.metricOver_complex] at h
      exact h
    change MvPolynomial.eval 0 (p i j) = metric i j
    rw [MvPolynomial.eval_zero]
    simp [p, MvPowerSeries.constantCoeff_truncTotal_eq_ite, h0]
  · intro i j d hd
    have he : ActualMarkedMetricTaylor.matrixTaylor P hP i j = (p i j : MvPowerSeries Index ℂ) :=
      (S_3_2_formal_metric_polynomial_truncation_v1.poly_taylor (p i j)).2
    rw [he, MvPolynomial.coeff_coe]
    exact (MvPowerSeries.coeff_truncTotal (g i j) (by omega)).symm

end ProjectiveTwistorEinsteinGerms.Cards
