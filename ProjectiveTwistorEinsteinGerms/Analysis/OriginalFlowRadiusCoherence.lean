module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointRecordSeries
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalRadiusLossBanachFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFlowRadiusCoherence

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalFormalFlow OriginalJointRecordSeries OriginalRadiusLossBanachFlow
open scoped BigOperators NNReal

/-- The actual restriction CLM changes only the original real radius/factorial weight. -/
theorem restriction_weighted_single (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u ≤ t)
    (r : ℕ) (Y : Fiber r) :
    restriction u t hu ht hut (lp.single 1 r ((weight t r : ℂ) • Y)) =
      lp.single 1 r ((weight u r : ℂ) • Y) := by
  apply lp.ext
  funext j
  change (weight u j : ℂ) • fiberEquiv j
      ((fiberEquiv j).symm ((weight t j : ℂ)⁻¹ •
        (lp.single 1 r ((weight t r : ℂ) • Y)) j)) =
    (lp.single 1 r ((weight u r : ℂ) • Y)) j
  rw [LinearEquiv.apply_symm_apply]
  by_cases hj : j = r
  · subst j
    rw [lp.single_apply_self,lp.single_apply_self]
    apply congrArg (fun Z : Fiber r => (weight u r : ℂ) • Z)
    rw [smul_smul,inv_mul_cancel₀ (weight_complex_ne_zero t ht r),one_smul]
  · rw [lp.single_apply_ne 1 r ((weight t r : ℂ) • Y) hj,
      lp.single_apply_ne 1 r ((weight u r : ℂ) • Y) hj]
    simp only [smul_zero]

theorem jointTerm_target_restriction (R t u : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hut : u ≤ t) (v : ℕ × ℕ) (p : JointParameter R) :
    restriction u t hu ht hut (jointTerm R t v p) = jointTerm R u v p :=
  restriction_weighted_single u t hu ht hut v.2 _

/-- Source restriction leaves the SAME physical family in every summand.
This total-value equality does not assert new analytic domains. -/
theorem jointSum_source_restriction (S R t : ℝ) (hS : 0 < S) (hR : 0 < R)
    (hSR : S ≤ R) (X : Record R) (a : EuclideanSpace ℂ Index) (z : ℂ) :
    jointSum S t ((restriction S R hS hR hSR X,a),z) = jointSum R t ((X,a),z) := by
  unfold jointSum
  apply tsum_congr
  intro v
  simp only [jointTerm,restriction_toFamily]

/-- Target restriction transports a genuine HasSum;no target-convergence premise is added. -/
theorem joint_hasSum_target_restriction (R t u : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hut : u ≤ t) (p : JointParameter R) (Y : Record t)
    (h : HasSum (fun v => jointTerm R t v p) Y) :
    HasSum (fun v => jointTerm R u v p) (restriction u t hu ht hut Y) := by
  have hc := (restriction u t hu ht hut).hasSum h
  simpa only [jointTerm_target_restriction] using hc

theorem jointSum_target_restriction (R t u : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hut : u ≤ t) (p : JointParameter R) (h : Summable (fun v => jointTerm R t v p)) :
    restriction u t hu ht hut (jointSum R t p) = jointSum R u p :=
  (joint_hasSum_target_restriction R t u ht hu hut p (jointSum R t p) h.hasSum).tsum_eq.symm

/-- The source Summable premise is PROVED on the original common positive normal domain,
chosen BEFORE ALL bounded actual data/directions/times and every smaller positive target. -/
theorem uniform_original_target_radius_coherence (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ radius : ℝ≥0, 0 < radius ∧ (radius : ℝ) ≤ R ∧
      ∀ s t : ℝ≥0, ∀ (_hs : 0 < s) (ht : 0 < t), s+t < radius →
        ∀ (X : Record R) (a : EuclideanSpace ℂ Index) (z : ℂ),
          ‖X‖ ≤ M → ‖a‖ ≤ A → ‖z‖ ≤ (s : ℝ) →
          ∀ (u : ℝ) (hu : 0 < u) (hut : u ≤ (t : ℝ)),
            Summable (fun v => jointTerm R t v ((X,a),z)) ∧
            HasSum (fun v => jointTerm R u v ((X,a),z))
              (restriction u t hu (by exact_mod_cast ht) hut (jointSum R t ((X,a),z))) ∧
            restriction u t hu (by exact_mod_cast ht) hut (jointSum R t ((X,a),z)) =
              jointSum R u ((X,a),z) := by
  obtain ⟨radius,hradius,hradiusR,hall⟩ := uniform_original_joint_series A M R hA hM hR
  refine ⟨radius,hradius,hradiusR,?_⟩
  intro s t hs ht hst X a z hX ha hz u hu hut
  obtain ⟨b,_hb,hinput⟩ := hall s t hs ht hst
  obtain ⟨_hbound,_hT,hSum,_hEq⟩ := hinput ((X,a),z) hX ha hz
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have h := hSum.summable
  exact ⟨h,joint_hasSum_target_restriction R t u htR hu hut _ _ h.hasSum,
    jointSum_target_restriction R t u htR hu hut _ h⟩

end ProjectiveTwistorEinsteinGerms.OriginalFlowRadiusCoherence
