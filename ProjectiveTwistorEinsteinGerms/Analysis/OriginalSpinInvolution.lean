module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalRecordInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinLeadingRecordCovariance
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinLorentz

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinInvolution

open FixedTangent PlaneWaves Spinor SpinConnectionAlgebra FullSpinGroup FullSpinLorentz
open FullTensorHermitianNorm FiniteSpinCovariantAction FiniteSpinOriginalHilbert
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction
open FullSpinRecordCompatibility OriginalGroupedInvolution OriginalRecordInvolution
open ActualOriginalLeadingFamily OriginalSpinLeadingRecordCovariance
open scoped BigOperators ComplexConjugate

def conjugateSpinMatrix (A : SpinMatrix) : SpinMatrix := fun a b => conj (A a b)

theorem fullTensor_mixedKappa (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin m → SpinIndex) (t : Fin n → SpinIndex) :
    fullTensor m n (mixedKappa n m U) (s,t) = conj (fullTensor n m U (t,s)) :=
  mixedKappa_component n m U _ _

/-- Every original mixed tensor and every ordered component,including both zero valences. -/
theorem mixedKappa_matrixPullback (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    mixedKappa n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) =
      mixedPullback (Matrix.toLin' (conjugateSpinMatrix B))
        (Matrix.toLin' (conjugateSpinMatrix A)) m n (mixedKappa n m U) := by
  apply fullTensor_injective m n
  ext q
  rcases q with ⟨s,t⟩
  rw [fullTensor_mixedKappa,fullTensor_matrixPullback_components,
    fullTensor_matrixPullback_components]
  simp_rw [fullTensor_mixedKappa,conjugateSpinMatrix]
  simp only [map_sum,map_mul,map_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  apply Finset.sum_congr rfl
  intro w _hw
  ring

theorem conjugateFactor_matrix (A : Factor) :
    (conjugateFactor A : SpinMatrix) = conjugateSpinMatrix (A : SpinMatrix) := by
  ext a b
  rfl

theorem conjugateFactor_inv (A : Factor) :
    conjugateFactor (A⁻¹) = (conjugateFactor A)⁻¹ := by
  apply mul_left_cancel (a := conjugateFactor A)
  rw [← conjugateFactor_mul,mul_inv_cancel,conjugateFactor_one,mul_inv_cancel]

/-- Conjugate both matrices and exchange the two original spin factors. -/
def barSwap (g : Spin) : Spin := (conjugateFactor g.2,conjugateFactor g.1)

theorem barSwap_inv (g : Spin) : barSwap (g⁻¹) = (barSwap g)⁻¹ := by
  apply Prod.ext
  · exact conjugateFactor_inv g.2
  · exact conjugateFactor_inv g.1

theorem barSwap_mul (g h : Spin) : barSwap (g*h) = barSwap g * barSwap h := by
  apply Prod.ext
  · exact conjugateFactor_mul g.2 h.2
  · exact conjugateFactor_mul g.1 h.1

theorem barSwap_involutive (g : Spin) : barSwap (barSwap g) = g := by
  apply Prod.ext
  · exact conjugateFactor_conjugateFactor g.1
  · exact conjugateFactor_conjugateFactor g.2

theorem barSwap_lorentz (A : Factor) : barSwap (lorentz A) = lorentz A := by
  change (conjugateFactor (conjugateFactor A),conjugateFactor A) = _
  rw [conjugateFactor_conjugateFactor]
  rfl

theorem mixedKappa_changedFrame (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m) :
    mixedKappa n m (changedFrame g n m U) =
      changedFrame (barSwap g) m n (mixedKappa n m U) := by
  simpa only [changedFrame,barSwap,spinorAction,
    Matrix.SpecialLinearGroup.toLin'_to_linearMap,conjugateFactor_matrix] using
      mixedKappa_matrixPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) n m U

/-- SAME active inverse-argument pullback;no sign,inverse or central quotient is added. -/
theorem mixedKappa_active (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m) :
    mixedKappa n m (active g n m U) = active (barSwap g) m n (mixedKappa n m U) := by
  simpa only [active,barSwap_inv] using mixedKappa_changedFrame g⁻¹ n m U

theorem groupedAction_kappa (g : Spin) (r : ℕ) (X : GroupedInput r) :
    groupedKappa r (groupedAction g r X) =
      groupedAction (barSwap g) r (groupedKappa r X) := by
  apply Prod.ext
  · apply Prod.ext
    · exact mixedKappa_active g r (r+4) X.1.2
    · exact mixedKappa_active g (r+4) r X.1.1
  · rfl

theorem familyAction_kappa (g : Spin) (F : Family) :
    (fun r => groupedKappa r (familyAction g F r)) =
      familyAction (barSwap g) (fun r => groupedKappa r (F r)) := by
  funext r
  exact groupedAction_kappa g r (F r)

/-- Both numerical Admissible certificates are explicit;the output radius is unchanged. -/
theorem transport_kappa (g : Spin) (R t K J : ℝ)
    (h : Admissible g R t K) (hb : Admissible (barSwap g) R t J) (X : Record R) :
    cRecord t (transport g R t K h X) =
      transport (barSwap g) R t J hb (cRecord R X) := by
  apply record_toFamily_injective t h.2.1
  simp only [toFamily_cRecord,transport_toFamily]
  exact familyAction_kappa g (toFamily R X)

theorem transport_lorentz_kappa (A : Factor) (R t K : ℝ)
    (h : Admissible (lorentz A) R t K) (X : Record R) :
    cRecord t (transport (lorentz A) R t K h X) =
      transport (lorentz A) R t K h (cRecord R X) := by
  have hb : Admissible (barSwap (lorentz A)) R t K := by
    rw [barSwap_lorentz]
    exact h
  simpa only [barSwap_lorentz] using transport_kappa (lorentz A) R t K K h hb X

/-- Same original radius-loss transport preserves the whole real Record subspace. -/
theorem transport_lorentz_real (A : Factor) (R t K : ℝ)
    (h : Admissible (lorentz A) R t K) (X : Record R) (hX : cRecord R X = X) :
    cRecord t (transport (lorentz A) R t K h X) = transport (lorentz A) R t K h X := by
  rw [transport_lorentz_kappa,hX]

theorem directionAction_kappa (g : Spin) (a : EuclideanSpace ℂ Index) :
    cDirection (directionAction g a) = directionAction (barSwap g) (cDirection a) := by
  ext h
  exact congrArg (fun v : Point => v h) (sigma_vectorAction g (tangentPoint a))

theorem directionAction_lorentz_kappa (A : Factor) (a : EuclideanSpace ℂ Index) :
    cDirection (directionAction (lorentz A) a) = directionAction (lorentz A) (cDirection a) := by
  simpa only [barSwap_lorentz] using directionAction_kappa (lorentz A) a

theorem directionAction_lorentz_real (A : Factor) (a : EuclideanSpace ℂ Index)
    (ha : cDirection a = a) :
    cDirection (directionAction (lorentz A) a) = directionAction (lorentz A) a := by
  rw [directionAction_lorentz_kappa,ha]

end ProjectiveTwistorEinsteinGerms.OriginalSpinInvolution
