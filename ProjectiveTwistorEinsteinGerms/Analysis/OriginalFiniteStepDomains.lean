module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointAnalyticFlow
public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinBoundedParameters

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteStepDomains

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open ActualOriginalFormalFlow ActualOriginalTimeCoefficients ActualOriginalHorizontalField
open ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalTensorNormalMajorants OriginalTensorRecordSum OriginalJointRecordSeries
open OriginalRadiusLossBanachFlow OriginalJointInputAnalytic OriginalJointAnalyticFlow
open FullSpinRecordCompatibility
open scoped BigOperators NNReal

/-- Numerical domain data for the ACTUAL original maps. No map,solution or inverse
is supplied as a field. Nonemptiness is proved below from the original theorems. -/
structure StepDomain (B A M R : ℝ) where
  time : ℝ
  radius : ℝ
  K : ℝ
  bound : ℝ
  source_pos : 0 < R
  input_nonneg : 0 ≤ M
  time_pos : 0 < time
  radius_pos : 0 < radius
  radius_lt : radius < R
  K_one : 1 ≤ K
  bound_nonneg : 0 ≤ bound
  spin_budget : K^4*M ≤ bound
  admissible : ∀ g : Spin, EntriesBound g B → Admissible g R radius K
  flow_initial : ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    toFamily radius (jointSum R radius ((X,a),0)) = toFamily R X
  flow_bound : ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    ∀ z : ℂ, ‖z‖ ≤ time → ‖jointSum R radius ((X,a),z)‖ ≤ bound
  flow_summable : ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    ∀ z : ℂ, ‖z‖ ≤ time → Summable (fun v => jointTerm R radius v ((X,a),z))
  flow_analytic : ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    ∀ z : ℂ, ‖z‖ < time → AnalyticAt ℂ (jointSum R radius) ((X,a),z)
  flow_derivative : ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    ∀ (u : ℝ) (hu : 0 < u) (hur : u < radius) (z : ℂ), ‖z‖ < time →
      theta groupedB u ‖jointSum R radius ((X,a),z)‖ < 1 →
      HasDerivAt (fun w => restriction u radius hu radius_pos hur.le
        (jointSum R radius ((X,a),w)))
        (horizontalRecord u radius hu radius_pos hur (jointSum R radius ((X,a),z)) a) z

/-- The common output radius and next input budget precede EVERY actual instruction/input.
The original normal majorant is selected at this very radius,not at an unrelated proxy. -/
theorem nonempty_stepDomain (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    Nonempty (StepDomain B A M R) := by
  obtain ⟨delta,hdelta,hdeltaR,hjoint⟩ := bounded_original_jointSum_analytic A M R hA hM hR
  obtain ⟨rho,hrho,_hrhoR,hnormal⟩ := uniform_original_tensor_normal_majorants A M R hA hM hR
  obtain ⟨P,K,hP,_hPR,hK,hspin⟩ := uniform_admissible_parent B R hB hR
  let reserve : ℝ≥0 := min delta rho
  let s : ℝ≥0 := reserve/4
  let r : ℝ≥0 := min (reserve/4) (⟨P,hP.le⟩ : ℝ≥0)/2
  have hreserve : 0 < reserve := lt_min hdelta hrho
  have hs : 0 < s := div_pos hreserve (by norm_num)
  have hquarter : 0 < reserve/4 := div_pos hreserve (by norm_num)
  have hmin : 0 < min (reserve/4) (⟨P,hP.le⟩ : ℝ≥0) :=
    lt_min hquarter (by exact_mod_cast hP)
  have hr : 0 < r := div_pos hmin (by norm_num)
  have hrQuarter : r ≤ reserve/4 :=
    (div_le_self hmin.le (by norm_num : (1 : ℝ≥0) ≤ 2)).trans (min_le_left _ _)
  have hrP : (r : ℝ) ≤ P := by
    exact_mod_cast (div_le_self hmin.le (by norm_num : (1 : ℝ≥0) ≤ 2)).trans
      (min_le_right (reserve/4) (⟨P,hP.le⟩ : ℝ≥0))
  have hsdelta : s < delta :=
    (div_lt_self hreserve (by norm_num)).trans_le (min_le_left delta rho)
  have hrdelta : r < delta :=
    (hrQuarter.trans_lt (div_lt_self hreserve (by norm_num))).trans_le (min_le_left delta rho)
  have hsr : s+r < rho := by
    calc
      s+r ≤ reserve/4+reserve/4 := add_le_add le_rfl hrQuarter
      _ = reserve/2 := by ring
      _ < reserve := half_lt_self hreserve
      _ ≤ rho := min_le_right delta rho
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrOriginal : (r : ℝ) < R :=
    (show (r : ℝ) < (delta : ℝ) by exact_mod_cast hrdelta).trans_le hdeltaR
  obtain ⟨b,hb,hinput⟩ := hnormal s r hsr
  let C : ℝ := max 0 (∑' v,b v)
  let N : ℝ := max C (K^4*M)
  have hC : 0 ≤ C := le_max_left _ _
  have hN : 0 ≤ N := hC.trans (le_max_left _ _)
  have hadmissible (g : Spin) (hg : EntriesBound g B) : Admissible g R r K :=
    admissible_shrink_target g R P K r (hspin g hg).1 hrR hrP
  have hdata (X : Record R) (a : EuclideanSpace ℂ Index) (hX : ‖X‖ ≤ M) (ha : ‖a‖ ≤ A) :
      toFamily r (jointSum R r ((X,a),0)) = toFamily R X ∧
      (∀ z : ℂ, ‖z‖ ≤ (s : ℝ) → ‖jointSum R r ((X,a),z)‖ ≤ C) ∧
      (∀ z : ℂ, ‖z‖ ≤ (s : ℝ) → Summable (fun v => jointTerm R r v ((X,a),z))) ∧
      ∀ (u : ℝ) (hu : 0 < u) (hur : u < (r : ℝ)) (z : ℂ), ‖z‖ < (s : ℝ) →
        theta groupedB u ‖jointSum R r ((X,a),z)‖ < 1 →
        HasDerivAt (fun w => restriction u r hu hrR hur.le (jointSum R r ((X,a),w)))
          (horizontalRecord u r hu hrR hur (jointSum R r ((X,a),z)) a) z := by
    have hmass : familyNorm R (toFamily R X) ≤ M := by
      rw [← norm_eq_original R hR X]
      exact hX
    obtain ⟨hd,hpoint⟩ := hinput a (toFamily R X) ha (toFamily_summable R hR X) hmass
    have hT := spatial_summability_from_double (tensorCoefficients a (toFamily R X)) s r hsR hrR hd
    have hsum (w : ℂ) (hw : ‖w‖ ≤ (s : ℝ)) : Summable (fun v => jointTerm R r v ((X,a),w)) :=
      joint_terms_summable R s r hsR.le hrR.le ((X,a),w) hw hd
    have he (w : ℂ) (hw : ‖w‖ ≤ (s : ℝ)) : jointSum R r ((X,a),w) =
        recordSolution r hrR (tensorCoefficients a (toFamily R X)) hT w :=
      jointSum_eq_recordSolution R r hrR ((X,a),w) hT (hsum w hw)
    have hbound (w : ℂ) (hw : ‖w‖ ≤ (s : ℝ)) (v : ℕ × ℕ) :
        ‖jointTerm R r v ((X,a),w)‖ ≤ b v := by
      rw [jointTerm_norm R r hrR.le]
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrR] using!
        hpoint w (r : ℂ) hw (by simp) v.1 v.2
    refine ⟨?_,?_,hsum,?_⟩
    · rw [he 0 (by simp),recordSolution_zero,recordCoefficient_toFamily,tensorCoefficients_zero]
    · intro z hz
      exact (jointSum_norm_bound R r ((X,a),z) b hb (hbound z hz)).trans (le_max_right _ _)
    · intro u hu hur z hz htheta
      exact jointSum_radius_loss_hasDerivAt R s r u hsR hrR hu hur X a hd hT z hz htheta
  refine ⟨{
    time := s, radius := r, K := K, bound := N,
    source_pos := hR, input_nonneg := hM, time_pos := hsR, radius_pos := hrR,
    radius_lt := hrOriginal, K_one := hK, bound_nonneg := hN,
    spin_budget := le_max_right _ _, admissible := hadmissible,
    flow_initial := ?_, flow_bound := ?_, flow_summable := ?_,
    flow_analytic := ?_, flow_derivative := ?_ }⟩
  · intro X a hX ha
    exact (hdata X a hX ha).1
  · intro X a hX ha z hz
    exact ((hdata X a hX ha).2.1 z hz).trans (le_max_left _ _)
  · intro X a hX ha
    exact (hdata X a hX ha).2.2.1
  · intro X a hX ha z hz
    exact hjoint r hr hrdelta ((X,a),z) hX ha (hz.trans (by exact_mod_cast hsdelta))
  · intro X a hX ha
    exact (hdata X a hX ha).2.2.2

/-- Literal original bounded Spin map on the same chosen output radius. -/
def spinMap {B A M R : ℝ} (d : StepDomain B A M R)
    (g : Spin) (hg : EntriesBound g B) : Record R →L[ℂ] Record d.radius :=
  transport g R d.radius d.K (d.admissible g hg)

theorem spinMap_norm {B A M R : ℝ} (d : StepDomain B A M R)
    (g : Spin) (hg : EntriesBound g B) (X : Record R) (hX : ‖X‖ ≤ M) :
    ‖spinMap d g hg X‖ ≤ d.bound := by
  calc
    _ ≤ ‖transport g R d.radius d.K (d.admissible g hg)‖*‖X‖ :=
      (transport g R d.radius d.K (d.admissible g hg)).le_opNorm X
    _ ≤ d.K^4*‖X‖ := mul_le_mul_of_nonneg_right
      (transport_norm_bound g R d.radius d.K (d.admissible g hg)) (norm_nonneg X)
    _ ≤ d.K^4*M := mul_le_mul_of_nonneg_left hX
      (pow_nonneg (zero_le_one.trans d.K_one) 4)
    _ ≤ d.bound := d.spin_budget

end ProjectiveTwistorEinsteinGerms.OriginalFiniteStepDomains
