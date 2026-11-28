module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformAnalyticFlowData

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFlowInvolution

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalHorizontalField
open ActualRecordNonlinearMajorantSum ActualOriginalFieldUniformTail
open OriginalGroupedInvolution OriginalRecordInvolution OriginalFormalInvolution
open OriginalJointRecordSeries OriginalUniformAnalyticFlowData OriginalRadiusLossBanachFlow
open scoped BigOperators ComplexConjugate

theorem fiberKappa_zero (j : ℕ) : fiberKappa j 0 = 0 := by
  apply norm_eq_zero.mp
  rw [fiberKappa_norm,norm_zero]

theorem fiberKappa_fiberEquiv (j : ℕ) (X : GroupedInput j) :
    fiberKappa j (fiberEquiv j X) = fiberEquiv j (groupedKappa j X) := by
  simp only [fiberKappa,LinearEquiv.symm_apply_apply]

theorem cRecord_single (R : ℝ) (r : ℕ) (Y : Fiber r) :
    cRecord R (lp.single 1 r Y) = lp.single 1 r (fiberKappa r Y) := by
  apply lp.ext
  funext j
  rw [cRecord_apply]
  by_cases hj : j = r
  · subst j
    rw [lp.single_apply_self,lp.single_apply_self]
  · rw [lp.single_apply_ne 1 r Y hj,lp.single_apply_ne 1 r (fiberKappa r Y) hj]
    exact fiberKappa_zero j

/-- The same norm-preserving real continuous linear involution,with its actual inverse. -/
def cRecordCLE (R : ℝ) : Record R ≃L[ℝ] Record R where
  toFun := cRecord R
  invFun := cRecord R
  left_inv := cRecord_involutive R
  right_inv := cRecord_involutive R
  map_add' := cRecord_add R
  map_smul' c X := (cRecordLinear R).map_smul c X
  continuous_toFun := (cRecordCLM R).continuous
  continuous_invFun := (cRecordCLM R).continuous

theorem cRecordCLE_apply (R : ℝ) (X : Record R) : cRecordCLE R X = cRecord R X := rfl

/-- As a genuine continuous linear equivalence,it commutes with total tsum.
Convergence/actual analytic solution domains are supplied separately below. -/
theorem cRecord_tsum {ι : Type*} (R : ℝ) (f : ι → Record R) :
    cRecord R (∑' i,f i) = ∑' i,cRecord R (f i) :=
  (cRecordCLE R).map_tsum

def parameterKappa (R : ℝ) (p : JointParameter R) : JointParameter R :=
  ((cRecord R p.1.1,cDirection p.1.2),conj p.2)

/-- The SAME original time/rank term,with the SAME real radius/factorial weight. -/
theorem jointTerm_kappa (R t : ℝ) (u : ℕ × ℕ) (p : JointParameter R) :
    cRecord t (jointTerm R t u p) = jointTerm R t u (parameterKappa R p) := by
  simp only [jointTerm,parameterKappa,cRecord_single,fiberKappa_smul,
    Complex.conj_ofReal,map_pow,fiberKappa_fiberEquiv,toFamily_cRecord,
    tensorCoefficients_kappa,familyKappa]

theorem joint_hasSum_kappa (R t : ℝ) (p : JointParameter R) (Y : Record t)
    (h : HasSum (fun u => jointTerm R t u p) Y) :
    HasSum (fun u => jointTerm R t u (parameterKappa R p)) (cRecord t Y) := by
  have hc := (cRecordCLM t).hasSum h
  simpa only [cRecordCLM_apply,jointTerm_kappa] using hc

theorem joint_summable_kappa (R t : ℝ) (p : JointParameter R) :
    Summable (fun u => jointTerm R t u (parameterKappa R p)) ↔
      Summable (fun u => jointTerm R t u p) := by
  simpa only [cRecordCLE_apply,jointTerm_kappa] using
    ((cRecordCLE t).summable (f := fun u => jointTerm R t u p))

/-- The actual proof-independent jointSum itself,not a newly selected solution. -/
theorem jointSum_kappa (R t : ℝ) (p : JointParameter R) :
    cRecord t (jointSum R t p) = jointSum R t (parameterKappa R p) := by
  simp only [jointSum,cRecord_tsum,jointTerm_kappa]

theorem jointSum_fixed (R t : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (z : ℂ)
    (hX : cRecord R X = X) (ha : cDirection a = a) (hz : conj z = z) :
    cRecord t (jointSum R t ((X,a),z)) = jointSum R t ((X,a),z) := by
  have h := jointSum_kappa R t ((X,a),z)
  simpa only [parameterKappa,hX,ha,hz] using h

/-- SAME uniform actual initialized analytic flow,with original norm bound,
original lower-radius derivative/theta domain,and conjugate-time/fixed-real-data laws.
All numerical choices precede ALL bounded inputs,including zero A and M. -/
theorem uniform_original_flow_data_kappa (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t C : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧ 0 ≤ C ∧
      ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
        toFamily t (jointSum R t ((X,a),0)) = toFamily R X ∧
        (∀ z : ℂ, ‖z‖ ≤ s → ‖jointSum R t ((X,a),z)‖ ≤ C) ∧
        (∀ z : ℂ, ‖z‖ < s → AnalyticAt ℂ (jointSum R t) ((X,a),z)) ∧
        (∀ (u : ℝ) (hu : 0 < u) (hut : u < t) (z : ℂ), ‖z‖ < s →
          theta groupedB u ‖jointSum R t ((X,a),z)‖ < 1 →
          HasDerivAt (fun w => restriction u t hu ht hut.le (jointSum R t ((X,a),w)))
            (horizontalRecord u t hu ht hut (jointSum R t ((X,a),z)) a) z) ∧
        (∀ z : ℂ, cRecord t (jointSum R t ((X,a),z)) =
          jointSum R t ((cRecord R X,cDirection a),conj z)) ∧
        (∀ z : ℂ, cRecord R X = X → cDirection a = a → conj z = z →
          cRecord t (jointSum R t ((X,a),z)) = jointSum R t ((X,a),z)) := by
  obtain ⟨s,t,C,hs,ht,htR,hC,hdata⟩ := uniform_original_flow_data A M R hA hM hR
  refine ⟨s,t,C,hs,ht,htR,hC,?_⟩
  intro X a hX ha
  obtain ⟨h0,hbound,hanalytic,hderiv⟩ := hdata X a hX ha
  refine ⟨h0,hbound,hanalytic,hderiv,?_,?_⟩
  · intro z
    exact jointSum_kappa R t ((X,a),z)
  · intro z hrealX hrealA hrealZ
    exact jointSum_fixed R t X a z hrealX hrealA hrealZ

end ProjectiveTwistorEinsteinGerms.OriginalFlowInvolution
