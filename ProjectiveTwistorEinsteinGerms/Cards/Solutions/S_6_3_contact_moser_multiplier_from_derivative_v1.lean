module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_contact_moser_multiplier_from_derivative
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

/-- The multiplier obtained from the scalar ODE is a unit everywhere, and
it acts on the pullback of the contact form at every real path time. -/
private theorem contactMoserMultiplier_from_derivative {a b : ℝ} (hab : a ≤ b)
    (rate β : ℝ → ℂ)
    (hrate : Continuous rate)
    (hβ : ∀ t ∈ Set.Icc a b, HasDerivAt β (rate t * β t) t) :
    (∀ t, contactMoserMultiplier a rate t ≠ 0) ∧
    ∀ t ∈ Set.Icc a b, β t = contactMoserMultiplier a rate t * β a := by
  let P := contactMoserMultiplier a rate
  have hP0 : P a = 1 := by simp [P, contactMoserMultiplier]
  have hPD (t : ℝ) : HasDerivAt P (rate t * P t) t := by
    have h := ((hrate.integral_hasStrictDerivAt a t).hasDerivAt).cexp
    change HasDerivAt (fun s : ℝ => Complex.exp (∫ u in a..s, rate u))
      (rate t * Complex.exp (∫ u in a..t, rate u)) t
    simpa only [mul_comm] using! h
  let error := fun t => β t - P t * β a
  have hErr (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt error (rate t * error t) t := by
    simpa only [error, mul_sub, mul_assoc] using (hβ t ht).fun_sub ((hPD t).mul_const (β a))
  have hErr0 : error a = 0 := by simp [error, hP0]
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl,hab⟩ hrate.norm.continuousOn
  have hBound (t : ℝ) (ht : t ∈ Set.Ico a b) :
      ‖rate t * error t‖ ≤ ‖rate s‖ * ‖error t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax (Ico_subset_Icc_self ht)) (norm_nonneg _)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hErr t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hErr t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hErr0 hBound
  exact ⟨fun _ => Complex.exp_ne_zero _, fun t ht => sub_eq_zero.mp (hz t ht)⟩

/-- The card `T_6_3_contact_moser_multiplier_from_derivative`. -/
theorem S_6_3_contact_moser_multiplier_from_derivative_v1 :
    T_6_3_contact_moser_multiplier_from_derivative := by
  unfold T_6_3_contact_moser_multiplier_from_derivative
  intro a b hab rate β hrate hβ
  exact @contactMoserMultiplier_from_derivative a b hab rate β hrate hβ

end ProjectiveTwistorEinsteinGerms.Cards
