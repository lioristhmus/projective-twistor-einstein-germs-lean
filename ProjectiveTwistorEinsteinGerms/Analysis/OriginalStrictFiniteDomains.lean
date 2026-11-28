module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteWordCancellation
public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinRecordJointAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFlowRadiusCoherence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalStrictFiniteDomains

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters FullSpinRecordJointAnalytic
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace FullSpinRecordCompatibility
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalRadiusLossBanachFlow OriginalJointRecordSeries OriginalFlowRadiusCoherence
open OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordCancellation

/-- Actual source-radius restriction on the full record/direction/time parameter. -/
def sourceParameterRestriction (S R : ℝ) (hS : 0 < S) (hR : 0 < R) (hSR : S ≤ R) :
    JointParameter R →L[ℂ] JointParameter S :=
  ((restriction S R hS hR hSR).prodMap
    (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ Index))).prodMap (ContinuousLinearMap.id ℂ ℂ)

theorem sourceParameterRestriction_apply (S R : ℝ) (hS : 0 < S) (hR : 0 < R) (hSR : S ≤ R)
    (p : JointParameter R) : sourceParameterRestriction S R hS hR hSR p =
      ((restriction S R hS hR hSR p.1.1,p.1.2),p.2) := rfl

theorem jointTerm_source_restriction (S R t : ℝ) (hS : 0 < S) (hR : 0 < R)
    (hSR : S ≤ R) (p : JointParameter R) (v : ℕ × ℕ) :
    jointTerm S t v (sourceParameterRestriction S R hS hR hSR p) = jointTerm R t v p := by
  simp only [sourceParameterRestriction_apply,jointTerm,restriction_toFamily]

theorem jointSum_source_parameter_restriction (S R t : ℝ) (hS : 0 < S) (hR : 0 < R)
    (hSR : S ≤ R) : (jointSum S t) ∘ sourceParameterRestriction S R hS hR hSR = jointSum R t := by
  funext p
  exact jointSum_source_restriction S R t hS hR hSR p.1.1 p.1.2 p.2

theorem source_lift_joint_analytic (S R t : ℝ) (hS : 0 < S) (hR : 0 < R)
    (hSR : S ≤ R) (p : JointParameter R)
    (hd : AnalyticAt ℂ (jointSum S t) (sourceParameterRestriction S R hS hR hSR p)) :
    AnalyticAt ℂ (jointSum R t) p := by
  have hh := AnalyticAt.comp (f := sourceParameterRestriction S R hS hR hSR)
    (g := jointSum S t) hd ((sourceParameterRestriction S R hS hR hSR).analyticAt p)
  change AnalyticAt ℂ ((jointSum S t) ∘ sourceParameterRestriction S R hS hR hSR) p at hh
  rw [jointSum_source_parameter_restriction] at hh
  exact hh

/-- Strict full-Spin margin and ALL original primitive laws are constructed,
before all inputs. The flow is lifted by the actual contracting source CLM. -/
theorem nonempty_strict_stepDomain (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ d : StepDomain B A M R, d.radius*d.K^2 < R := by
  obtain ⟨S,K,hS,hSR,hK,hstrict,hspin⟩ := uniform_strict_spin_parent B R hB hR
  obtain ⟨d⟩ := nonempty_stepDomain B A M S hB hA hM hS
  let T : Record R →L[ℂ] Record S := restriction S R hS hR hSR.le
  have hT (X : Record R) : ‖T X‖ ≤ ‖X‖ := restrict_norm_le S R hS hR hSR.le X
  have hinput (X : Record R) (hX : ‖X‖ ≤ M) : ‖T X‖ ≤ M := (hT X).trans hX
  have he (X : Record R) (a : EuclideanSpace ℂ Index) (z : ℂ) :
      jointSum S d.radius ((T X,a),z) = jointSum R d.radius ((X,a),z) :=
    jointSum_source_restriction S R d.radius hS hR hSR.le X a z
  let N : ℝ := max d.bound (K^4*M)
  let D : StepDomain B A M R := {
    time := d.time
    radius := d.radius
    K := K
    bound := N
    source_pos := hR
    input_nonneg := hM
    time_pos := d.time_pos
    radius_pos := d.radius_pos
    radius_lt := d.radius_lt.trans hSR
    K_one := hK
    bound_nonneg := d.bound_nonneg.trans (le_max_left _ _)
    spin_budget := le_max_right _ _
    admissible := fun g hg => admissible_shrink_target g R S K d.radius
      (hspin g hg).1 d.radius_pos d.radius_lt.le
    flow_initial := by
      intro X a hX ha
      rw [← he X a 0]
      exact (d.flow_initial (T X) a (hinput X hX) ha).trans
        (restriction_toFamily S R hS hR hSR.le X)
    flow_bound := by
      intro X a hX ha z hz
      rw [← he X a z]
      exact (d.flow_bound (T X) a (hinput X hX) ha z hz).trans (le_max_left _ _)
    flow_summable := by
      intro X a hX ha z hz
      have hs := d.flow_summable (T X) a (hinput X hX) ha z hz
      have ht : (fun v => jointTerm S d.radius v ((T X,a),z)) =
          (fun v => jointTerm R d.radius v ((X,a),z)) := by
        funext v
        exact jointTerm_source_restriction S R d.radius hS hR hSR.le ((X,a),z) v
      rw [ht] at hs
      exact hs
    flow_analytic := by
      intro X a hX ha z hz
      exact source_lift_joint_analytic S R d.radius hS hR hSR.le ((X,a),z)
        (d.flow_analytic (T X) a (hinput X hX) ha z hz)
    flow_derivative := by
      intro X a hX ha u hu hur z hz htheta
      have ht : theta groupedB u ‖jointSum S d.radius ((T X,a),z)‖ < 1 := by
        rwa [he X a z]
      have hd := d.flow_derivative (T X) a (hinput X hX) ha u hu hur z hz ht
      simpa only [T,jointSum_source_restriction] using hd }
  refine ⟨D,?_⟩
  change d.radius*K^2 < R
  exact (mul_le_mul_of_nonneg_right d.radius_lt.le (sq_nonneg K)).trans_lt hstrict

def Strict {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → Prop
  | _, _, _, .nil _ _ => True
  | _, R, _, .cons d q => d.radius*d.K^2 < R ∧ Strict q

/-- Every stage has a strict Spin analytic margin; existence is PROVED for the
same original Plan type and same actual evaluator, including zero A/M. -/
theorem nonempty_strict_plan (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (n : ℕ)
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) : ∃ p : Plan B A n R M, Strict p := by
  induction n generalizing R M with
  | zero => exact ⟨.nil hR hM,True.intro⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := nonempty_strict_stepDomain B A M R hB hA hM hR
    obtain ⟨q,hq⟩ := ih d.radius d.bound d.radius_pos d.bound_nonneg
    exact ⟨.cons d q,hd,hq⟩

/-- BOTH previously proved inverse routes can be chosen strict, before all words.
Their actual cancellation theorem is unchanged and applies to these same Plans. -/
theorem nonempty_strict_inversePlan (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ p : InversePlan B A n R M, Strict p.forward ∧ Strict p.backward := by
  obtain ⟨p,hp⟩ := nonempty_strict_plan B A hB hA n R M hR hM
  obtain ⟨q,hq⟩ := nonempty_strict_plan B A hB hA n (outputRadius p) (outputBound p)
    (outputRadius_pos p) (outputBound_nonneg p)
  exact ⟨⟨p,q⟩,hp,hq⟩

end ProjectiveTwistorEinsteinGerms.OriginalStrictFiniteDomains
