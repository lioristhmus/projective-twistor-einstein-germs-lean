module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteWordAnalyticFamilies

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNormalFiniteDomains

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters FullSpinRecordJointAnalytic
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace FullSpinRecordCompatibility
open ActualOriginalFormalFlow ActualOriginalTimeCoefficients ActualOriginalHorizontalField ActualOriginalFieldUniformTail
open ActualRecordNonlinearMajorantSum OriginalTensorRecordSum OriginalTensorTimeDerivative OriginalJointRecordSeries
open OriginalRadiusLossBanachFlow OriginalFlowRadiusCoherence
open OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordCancellation
open OriginalStrictFiniteDomains OriginalFiniteWordAnalyticFamilies
open scoped BigOperators NNReal Topology

/-- Actual source lift with a smaller time cap and a selected full-Spin certificate.
The output is the same jointSum at the same radius;the original norm contracts. -/
def liftStepDomain {B A M S R : ℝ} (d : StepDomain B A M S) (hR : 0 < R) (hSR : S ≤ R)
    (K : ℝ) (hK : 1 ≤ K) (hspin : ∀ g : Spin, EntriesBound g B → Admissible g R d.radius K)
    (s : ℝ) (hs : 0 < s) (hsd : s ≤ d.time) : StepDomain B A M R := by
  let T : Record R →L[ℂ] Record S := restriction S R d.source_pos hR hSR
  have hinput (X : Record R) (hX : ‖X‖ ≤ M) : ‖T X‖ ≤ M :=
    (restrict_norm_le S R d.source_pos hR hSR X).trans hX
  have he (X : Record R) (a : EuclideanSpace ℂ Index) (z : ℂ) :
      jointSum S d.radius ((T X,a),z) = jointSum R d.radius ((X,a),z) :=
    jointSum_source_restriction S R d.radius d.source_pos hR hSR X a z
  exact {
    time := s
    radius := d.radius
    K := K
    bound := max d.bound (K^4*M)
    source_pos := hR
    input_nonneg := d.input_nonneg
    time_pos := hs
    radius_pos := d.radius_pos
    radius_lt := d.radius_lt.trans_le hSR
    K_one := hK
    bound_nonneg := d.bound_nonneg.trans (le_max_left _ _)
    spin_budget := le_max_right _ _
    admissible := hspin
    flow_initial := by
      intro X a hX ha
      rw [← he X a 0]
      exact (d.flow_initial (T X) a (hinput X hX) ha).trans
        (restriction_toFamily S R d.source_pos hR hSR X)
    flow_bound := by
      intro X a hX ha z hz
      rw [← he X a z]
      exact (d.flow_bound (T X) a (hinput X hX) ha z (hz.trans hsd)).trans (le_max_left _ _)
    flow_summable := by
      intro X a hX ha z hz
      have h := d.flow_summable (T X) a (hinput X hX) ha z (hz.trans hsd)
      have ht : (fun v => jointTerm S d.radius v ((T X,a),z)) =
          (fun v => jointTerm R d.radius v ((X,a),z)) := by
        funext v
        exact jointTerm_source_restriction S R d.radius d.source_pos hR hSR ((X,a),z) v
      rwa [ht] at h
    flow_analytic := by
      intro X a hX ha z hz
      exact source_lift_joint_analytic S R d.radius d.source_pos hR hSR ((X,a),z)
        (d.flow_analytic (T X) a (hinput X hX) ha z (hz.trans_le hsd))
    flow_derivative := by
      intro X a hX ha u hu hur z hz htheta
      have ht : theta groupedB u ‖jointSum S d.radius ((T X,a),z)‖ < 1 := by
        rwa [he X a z]
      have hd := d.flow_derivative (T X) a (hinput X hX) ha u hu hur z (hz.trans_le hsd) ht
      simpa only [T,jointSum_source_restriction] using hd }

/-- A single genuine normal majorant precedes ALL bounded original parameters,
and its summed series is identified with the initialized original coefficient flow. -/
def Normal {B A M R : ℝ} (d : StepDomain B A M R) : Prop :=
  ∃ b : ℕ × ℕ → ℝ, Summable b ∧
    ∀ p : JointParameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ ≤ d.time →
      (∀ v, ‖jointTerm R d.radius v p‖ ≤ b v) ∧
      ∃ hT : ∀ k, SummableFamily d.radius (tensorCoefficients p.1.2 (toFamily R p.1.1) k),
        HasSum (fun v => jointTerm R d.radius v p)
          (recordSolution d.radius d.radius_pos (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT p.2) ∧
        jointSum R d.radius p =
          recordSolution d.radius d.radius_pos (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT p.2

/-- Original-R normal reserve is chosen BEFORE the intermediate source and domain.
This proves normality at exactly the same actual output radius/time and strict K. -/
theorem nonempty_normal_strict_stepDomain (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ d : StepDomain B A M R, d.radius*d.K^2 < R ∧ Normal d := by
  obtain ⟨rho,hrho,_hrhoR,hnormal⟩ := uniform_original_joint_series A M R hA hM hR
  obtain ⟨S,K,hS,hSR,hK,hstrict,hspin⟩ := uniform_strict_spin_parent B R hB hR
  let P : ℝ := min S ((rho : ℝ)/4)
  have hP : 0 < P := lt_min hS (div_pos (by exact_mod_cast hrho) (by norm_num))
  have hPS : P ≤ S := min_le_left _ _
  have hPR : P < R := hPS.trans_lt hSR
  obtain ⟨d⟩ := nonempty_stepDomain B A M P hB hA hM hP
  let s : ℝ≥0 := min (⟨d.time,d.time_pos.le⟩ : ℝ≥0) (rho/4)
  let r : ℝ≥0 := ⟨d.radius,d.radius_pos.le⟩
  have hs : 0 < s := lt_min (by exact_mod_cast d.time_pos) (div_pos hrho (by norm_num))
  have hr : 0 < r := by exact_mod_cast d.radius_pos
  have hsdN : s ≤ (⟨d.time,d.time_pos.le⟩ : ℝ≥0) := min_le_left _ _
  have hsd : (s : ℝ) ≤ d.time := by exact_mod_cast hsdN
  have hsCap : s ≤ rho/4 := min_le_right _ _
  have hrCap : r ≤ rho/4 := by
    exact_mod_cast d.radius_lt.le.trans (min_le_right S ((rho : ℝ)/4))
  have hsr : s+r < rho := by
    calc
      s+r ≤ rho/4+rho/4 := add_le_add hsCap hrCap
      _ = rho/2 := by ring
      _ < rho := half_lt_self hrho
  have had : ∀ g : Spin, EntriesBound g B → Admissible g R d.radius K :=
    fun g hg => admissible_shrink_target g R S K d.radius (hspin g hg).1
      d.radius_pos (d.radius_lt.le.trans hPS)
  let D := liftStepDomain d hR hPR.le K hK had s (by exact_mod_cast hs) hsd
  refine ⟨D,?_,?_⟩
  · change d.radius*K^2 < R
    exact (mul_le_mul_of_nonneg_right (d.radius_lt.le.trans hPS) (sq_nonneg K)).trans_lt hstrict
  · obtain ⟨b,hb,hdata⟩ := hnormal s r hs hr hsr
    refine ⟨b,hb,?_⟩
    intro p hX ha hz
    exact hdata p hX ha hz

def NormalPlan {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → Prop
  | _, _, _, .nil _ _ => True
  | _, _, _, .cons d q => Normal d ∧ NormalPlan q

theorem nonempty_normal_strict_plan (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (n : ℕ)
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ p : Plan B A n R M, Strict p ∧ NormalPlan p := by
  induction n generalizing R M with
  | zero => exact ⟨.nil hR hM,True.intro,True.intro⟩
  | succ n ih =>
    obtain ⟨d,hd,hn⟩ := nonempty_normal_strict_stepDomain B A M R hB hA hM hR
    obtain ⟨q,hq,hnq⟩ := ih d.radius d.bound d.radius_pos d.bound_nonneg
    exact ⟨.cons d q,⟨hd,hq⟩,hn,hnq⟩

theorem nonempty_normal_strict_inversePlan (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ p : InversePlan B A n R M, Strict p.forward ∧ Strict p.backward ∧
      NormalPlan p.forward ∧ NormalPlan p.backward := by
  obtain ⟨p,hp,hnp⟩ := nonempty_normal_strict_plan B A hB hA n R M hR hM
  obtain ⟨q,hq,hnq⟩ := nonempty_normal_strict_plan B A hB hA n (outputRadius p) (outputBound p)
    (outputRadius_pos p) (outputBound_nonneg p)
  exact ⟨⟨p,q⟩,hp,hq,hnp,hnq⟩

def stageBound {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → ℝ
  | _, _, M, .nil _ _ => M
  | _, _, _, .cons d q => max d.bound (stageBound q)

def AllEquationDomains {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → ℝ → Prop
  | _, _, _, .nil _ _, _ => True
  | _, _, _, .cons d q, u => u < d.radius ∧ theta groupedB u d.bound < 1 ∧ AllEquationDomains q u

theorem allEquationDomains_of_cap {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) :
    ∀ u : ℝ, u < outputRadius p → theta groupedB u (stageBound p) < 1 → AllEquationDomains p u := by
  induction p with
  | nil hR hM => intro u hu ht; exact True.intro
  | cons d q ih =>
    intro u hu ht
    exact ⟨hu.trans_le (outputRadius_le q),
      (theta_mono_mass u _ _ (le_max_left d.bound (stageBound q))).trans_lt ht,
      ih u hu ((theta_mono_mass u _ _ (le_max_right d.bound (stageBound q))).trans_lt ht)⟩

/-- One lower equation radius for EVERY stage on BOTH actual routes,selected
numerically before words/inputs;no unproved theta condition is left to the input. -/
theorem common_equation_domains {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) :
    ∃ u : ℝ, 0 < u ∧ u < outputRadius p.forward ∧ u < outputRadius p.backward ∧
      AllEquationDomains p.forward u ∧ AllEquationDomains p.backward u := by
  obtain ⟨u,hu,hum,htheta⟩ := common_output_radius
    (min (outputRadius p.forward) (outputRadius p.backward))
    (max (stageBound p.forward) (stageBound p.backward))
    (lt_min (outputRadius_pos p.forward) (outputRadius_pos p.backward))
  have hup : u < outputRadius p.forward := hum.trans_le (min_le_left _ _)
  have huq : u < outputRadius p.backward := hum.trans_le (min_le_right _ _)
  refine ⟨u,hu,hup,huq,?_,?_⟩
  · exact allEquationDomains_of_cap p.forward u hup
      ((theta_mono_mass u _ _ (le_max_left _ _)).trans_lt htheta)
  · exact allEquationDomains_of_cap p.backward u huq
      ((theta_mono_mass u _ _ (le_max_right _ _)).trans_lt htheta)

/-- The same normal majorant supplies the actual double coefficient summability
at the SAME closed time/radius,and one original coefficient realization for all times. -/
theorem normal_input_time_data {B A M R : ℝ} (d : StepDomain B A M R) (hn : Normal d)
    (X : Record R) (a : EuclideanSpace ℂ Index) (hX : ‖X‖ ≤ M) (ha : ‖a‖ ≤ A) :
    Summable (fun v : ℕ × ℕ => normalized v.2 (tensorCoefficients a (toFamily R X) v.1 v.2)*
      d.time^v.1*d.radius^v.2) ∧
    ∃ hT : ∀ k, SummableFamily d.radius (tensorCoefficients a (toFamily R X) k),
      ∀ z : ℂ, ‖z‖ ≤ d.time →
        HasSum (fun v => jointTerm R d.radius v ((X,a),z))
          (recordSolution d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT z) ∧
        jointSum R d.radius ((X,a),z) =
          recordSolution d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT z := by
  obtain ⟨b,hb,hall⟩ := hn
  have htime : ‖(d.time : ℂ)‖ ≤ d.time := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos d.time_pos,le_refl]
  obtain ⟨hpoint,hT,_hSum,_hEq⟩ := hall ((X,a),(d.time : ℂ)) hX ha htime
  have hnorm : Summable (fun v => ‖jointTerm R d.radius v ((X,a),(d.time : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun v => norm_nonneg _) hpoint hb
  have hd : Summable (fun v : ℕ × ℕ => normalized v.2 (tensorCoefficients a (toFamily R X) v.1 v.2)*
      d.time^v.1*d.radius^v.2) := by
    simpa only [jointTerm_norm R d.radius d.radius_pos.le,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos d.time_pos] using hnorm
  refine ⟨hd,hT,?_⟩
  intro z hz
  obtain ⟨_hpoint,hTz,hSum,hEq⟩ := hall ((X,a),z) hX ha hz
  exact ⟨hSum,hEq⟩

def timeCurve (R t : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) : ℂ → Record t :=
  fun z => jointSum R t ((X,a),z)

theorem norm_lt_of_time_eball (s : ℝ) (hs : 0 < s) (z : ℂ)
    (hz : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal s)) : ‖z‖ < s := by
  rw [mem_eball_zero_iff] at hz
  have hN : ‖z‖₊ < Real.toNNReal s := ENNReal.coe_lt_coe.mp hz
  have hR : (‖z‖₊ : ℝ) < (Real.toNNReal s : ℝ) := by exact_mod_cast hN
  simpa only [coe_nnnorm,Real.coe_toNNReal s hs.le] using hR

/-- Literal original time curve: its derivative has the original differentiated
power series on the WHOLE strict time disk,and the native all-rank HasSum identity. -/
theorem normal_termwise_time_derivative {B A M R : ℝ} (d : StepDomain B A M R) (hn : Normal d)
    (X : Record R) (a : EuclideanSpace ℂ Index) (hX : ‖X‖ ≤ M) (ha : ‖a‖ ≤ A) :
    ∃ hT : ∀ k, SummableFamily d.radius (tensorCoefficients a (toFamily R X) k),
      HasFPowerSeriesOnBall (deriv (timeCurve R d.radius X a))
        (recordDerivativeSeries d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT)
        (0 : ℂ) (ENNReal.ofReal d.time) ∧
      ∀ z : ℂ, ‖z‖ < d.time →
        HasDerivAt (timeCurve R d.radius X a) (deriv (timeCurve R d.radius X a) z) z ∧
        HasSum (fun k => z^k •
          (recordDerivativeSeries d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT).coeff k)
          (deriv (timeCurve R d.radius X a) z) ∧
        ∀ r, HasSum (fun k => z^k • fiberEquiv r
          (horizontalTimeCoefficient a (tensorCoefficients a (toFamily R X)) k r))
          (decodeFiber d.radius r (deriv (timeCurve R d.radius X a) z)) := by
  obtain ⟨hd,hT,hdata⟩ := normal_input_time_data d hn X a hX ha
  let F : ℂ → Record d.radius := timeCurve R d.radius X a
  let G : ℂ → Record d.radius := recordSolution d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT
  have hnear (z : ℂ) (hz : ‖z‖ < d.time) : F =ᶠ[𝓝 z] G := by
    have hU : {w : ℂ | ‖w‖ < d.time} ∈ 𝓝 z :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    exact Filter.eventually_of_mem hU (fun w hw => (hdata w hw.le).2)
  refine ⟨hT,?_,?_⟩
  · have hp := recordDerivative_hasFPowerSeriesOnBall (tensorCoefficients a (toFamily R X))
      d.time d.radius d.time_pos d.radius_pos hd hT
    apply hp.congr
    intro z hz
    exact (hnear z (norm_lt_of_time_eball d.time d.time_pos z hz)).deriv_eq.symm
  · intro z hz
    rw [(hnear z hz).deriv_eq]
    exact ⟨(recordSolution_hasDerivAt _ d.time d.radius d.time_pos d.radius_pos hd hT z hz).congr_of_eventuallyEq (hnear z hz),
      recordSolution_derivative_hasSum _ d.time d.radius d.time_pos d.radius_pos hd hT z hz,
      actual_derivative_native_hasSum a (toFamily R X) d.time d.radius d.time_pos d.radius_pos hd hT z hz⟩

/-- The input-independent stage theta cap removes the conditional smallness
premise from the ACTUAL original lower-radius equation on the same time disk. -/
theorem step_equation_on_common_domain {B A M R : ℝ} (d : StepDomain B A M R)
    (u : ℝ) (hu : 0 < u) (hur : u < d.radius) (htheta : theta groupedB u d.bound < 1)
    (X : Record R) (a : EuclideanSpace ℂ Index) (hX : ‖X‖ ≤ M) (ha : ‖a‖ ≤ A)
    (z : ℂ) (hz : ‖z‖ < d.time) :
    theta groupedB u ‖jointSum R d.radius ((X,a),z)‖ < 1 ∧
      HasDerivAt (fun w => restriction u d.radius hu d.radius_pos hur.le (jointSum R d.radius ((X,a),w)))
        (horizontalRecord u d.radius hu d.radius_pos hur (jointSum R d.radius ((X,a),z)) a) z := by
  have ht := (theta_mono_mass u _ _ (d.flow_bound X a hX ha z hz.le)).trans_lt htheta
  exact ⟨ht,d.flow_derivative X a hX ha u hu hur z hz ht⟩

end ProjectiveTwistorEinsteinGerms.OriginalNormalFiniteDomains
