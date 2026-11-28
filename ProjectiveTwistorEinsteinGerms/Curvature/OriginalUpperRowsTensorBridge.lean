module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureRows
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalSpencerDoubleReadout
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerSpectralComponents
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerAdjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUpperRowsTensorBridge

open FixedTangent Spinor FiniteCurvature Equiv NestedFreeProjection
open ActualPrefixFreeProjection ActualQUpperPolynomial ActualHorizontalQUpperProjection
open TwoSpinExchangeCompression TwoSpinProjectionAlgebra ActualSpencerSpectralComponents
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open FullTensorHermitianNorm ActualSpencerFullTensor ActualSpencerCompression ActualSpencerAdjoint
open scoped BigOperators

/-- The fresh derivative slot and every old Weyl/derivative slot are
retained. Only their finite labels are changed. -/
def bigEquiv (r : ℕ) : Option (Fin (r + 4)) ≃ HighestSpinor.Slots (r + 1) :=
  (optionCongr (HighestSpinor.numbering r).symm).trans (slotConsEquiv r)

theorem bigEquiv_some (r : ℕ) (k : Fin (r + 4)) :
    bigEquiv r (some k) = slotConsEquiv r (some ((HighestSpinor.numbering r).symm k)) := rfl

theorem bigEquiv_symm_fresh (r : ℕ) : (bigEquiv r).symm (.inl 0) = none := by
  change (bigEquiv r).symm (bigEquiv r none) = none
  exact (bigEquiv r).symm_apply_apply none

theorem bigEquiv_symm_old (r : ℕ) (z : HighestSpinor.Slots r) :
    (bigEquiv r).symm (slotConsEquiv r (some z)) = some (HighestSpinor.numbering r z) := by
  apply (bigEquiv r).injective
  rw [Equiv.apply_symm_apply, bigEquiv_some, Equiv.symm_apply_apply]

theorem count_transport (r : ℕ) (u : Option (Fin (r + 4)) → SpinIndex) :
    HighestSpinor.count (fun z => (u ∘ (bigEquiv r).symm) (slotConsEquiv r (some z))) =
      onesCount (u ∘ some) := by
  unfold HighestSpinor.count
  apply congrArg onesCount
  funext k
  simp only [Function.comp_apply, bigEquiv_symm_old, Equiv.apply_symm_apply]

theorem small_symm_fresh (r : ℕ) : (derivativeConsEquiv r).symm (0 : Fin (r + 1)) = none := rfl

theorem small_count_transport (r : ℕ) (p : Option (Fin r) → SpinIndex) :
    onesCount (Fin.tail (p ∘ (derivativeConsEquiv r).symm)) = onesCount (p ∘ some) := by
  apply congrArg onesCount
  funext i
  rfl

theorem transport_assembly_plus (r : ℕ) (P : QRow r → ℂ) :
    transport (bigEquiv r) (derivativeConsEquiv r) (assemblyLinear false r P) =
      originalArray (r + 4) r (plusRows r P) := by
  funext u p
  change P ((u ((bigEquiv r).symm (.inl 0)), p ((derivativeConsEquiv r).symm 0)),
      ((0 : Fin 2), (HighestSpinor.count (fun z =>
        (u ∘ (bigEquiv r).symm) (slotConsEquiv r (some z))),
        onesCount (Fin.tail (p ∘ (derivativeConsEquiv r).symm))))) =
    mixedComponent ℂ (r + 4) r (onesCount (u ∘ some)) (onesCount (p ∘ some))
      ((mixedRecordLinearEquiv ℂ (r + 4) r).symm (fun k => P ((u none, p none), ((0 : Fin 2), k))))
  rw [mixedComponent_inverse, bigEquiv_symm_fresh, small_symm_fresh, count_transport, small_count_transport]

theorem transport_assembly_minus (r : ℕ) (P : QRow r → ℂ) :
    transport (bigEquiv r) (derivativeConsEquiv r) (assemblyLinear true r P) =
      fun u p => originalArray r (r + 4) (minusRows r P) p u := by
  funext u p
  change P ((p ((derivativeConsEquiv r).symm 0), u ((bigEquiv r).symm (.inl 0))),
      ((1 : Fin 2), (HighestSpinor.count (fun z =>
        (u ∘ (bigEquiv r).symm) (slotConsEquiv r (some z))),
        onesCount (Fin.tail (p ∘ (derivativeConsEquiv r).symm))))) =
    mixedComponent ℂ r (r + 4) (onesCount (p ∘ some)) (onesCount (u ∘ some))
      ((mixedRecordLinearEquiv ℂ r (r + 4)).symm
        (fun k => P ((p none, u none), ((1 : Fin 2), (k.2, k.1)))))
  rw [mixedComponent_inverse, bigEquiv_symm_fresh, small_symm_fresh, count_transport, small_count_transport]

theorem average_flip {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ)
    (u : κ → SpinIndex) (p : ι → SpinIndex) :
    average (fun v w => T w v) u p = average T p u := by
  classical
  unfold average
  rw [mul_comm (Fintype.card (Perm κ) : ℂ) (Fintype.card (Perm ι) : ℂ)]
  congr 1
  exact Finset.sum_comm

theorem mean_zero_of_record_zero {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.record (average T) = 0) : average T = 0 := by
  rw [average_eq_original r T] at h ⊢
  funext u p
  have he := (HighestSpinor.average_compatible T).component_eq_record u p
  rw [h] at he
  exact he

theorem upperRows_zero_plus_mean (r : ℕ) (P : QRow r → ℂ) (h : upperRows r P = 0) :
    average (assemblyLinear false r P) = 0 := by
  apply mean_zero_of_record_zero
  funext k
  have hk := congrFun h ((0 : Fin 2), k)
  change HighestSpinor.record (average (assemblyLinear false r P)) k = 0 at hk
  exact hk

theorem upperRows_zero_minus_mean (r : ℕ) (P : QRow r → ℂ) (h : upperRows r P = 0) :
    average (assemblyLinear true r P) = 0 := by
  apply mean_zero_of_record_zero
  funext k
  have hk := congrFun h ((1 : Fin 2), k)
  change HighestSpinor.record (average (assemblyLinear true r P)) k = 0 at hk
  exact hk

theorem upperRows_zero_plus_average (r : ℕ) (P : QRow r → ℂ) (h : upperRows r P = 0) :
    average (originalArray (r + 4) r (plusRows r P)) = 0 := by
  rw [← transport_assembly_plus, average_transport, upperRows_zero_plus_mean r P h]
  rfl

theorem upperRows_zero_minus_average (r : ℕ) (P : QRow r → ℂ) (h : upperRows r P = 0) :
    average (originalArray r (r + 4) (minusRows r P)) = 0 := by
  have he : average (fun u p => originalArray r (r + 4) (minusRows r P) p u) = 0 := by
    rw [← transport_assembly_minus, average_transport, upperRows_zero_minus_mean r P h]
    rfl
  funext u p
  have hv := congrFun (congrFun he p) u
  rw [average_flip] at hv
  exact hv

theorem fully_upper_eq_average {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ) :
    TwoSpinProjectionAlgebra.component true true T = average T := by
  funext u p
  exact (OuterSpinSymmetrization.nested_average_eq T u p).symm

theorem upperRows_zero_plus_projector (r : ℕ) (P : QRow r → ℂ) (h : upperRows r P = 0) :
    projectComponent (r + 4) r true true (plusRows r P) = 0 := by
  apply originalArray_injective (r + 4) r
  rw [originalArray_projectComponent, fully_upper_eq_average, upperRows_zero_plus_average r P h,
    originalArray_zero]

theorem upperRows_zero_minus_projector (r : ℕ) (P : QRow r → ℂ) (h : upperRows r P = 0) :
    projectComponent r (r + 4) true true (minusRows r P) = 0 := by
  apply originalArray_injective r (r + 4)
  rw [originalArray_projectComponent, fully_upper_eq_average, upperRows_zero_minus_average r P h,
    originalArray_zero]

def derivativeRows (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (q : QRow r) : ℂ :=
  recordEvaluation U Λ (D (QRecord q.1 r q.2))

theorem derivativeRows_upper_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) : upperRows r (derivativeRows U Λ r D) = 0 := by
  funext k
  have h := congrArg (recordEvaluation U Λ) (DQ_upper_polynomial_zero r k D)
  rw [map_zero] at h
  unfold upperPolynomial at h
  rw [evaluate_polynomialLift] at h
  exact h

theorem actual_Q_plus_projector_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    projectComponent (r + 4) r true true (fun h => Qplus U Λ h r) = 0 :=
  upperRows_zero_plus_projector r (fun q => recordEvaluation U Λ (QRecord q.1 r q.2))
    (upperRows_Qvalues_zero U Λ r)

theorem actual_Q_minus_projector_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    projectComponent r (r + 4) true true (fun h => Qminus U Λ h r) = 0 :=
  upperRows_zero_minus_projector r (fun q => recordEvaluation U Λ (QRecord q.1 r q.2))
    (upperRows_Qvalues_zero U Λ r)

theorem actual_DQ_plus_projector_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) :
    projectComponent (r + 4) r true true (plusRows r (derivativeRows U Λ r D)) = 0 :=
  upperRows_zero_plus_projector r _ (derivativeRows_upper_zero U Λ r D)

theorem actual_DQ_minus_projector_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) :
    projectComponent r (r + 4) true true (minusRows r (derivativeRows U Λ r D)) = 0 :=
  upperRows_zero_minus_projector r _ (derivativeRows_upper_zero U Λ r D)

theorem actual_DQ_plus_adjoint_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Index → Derivation ℂ RecordPolynomial RecordPolynomial) :
    JAdjointInput (r + 4) r (doubleReadout (r + 4) r
      (fun a => plusRows r (derivativeRows U Λ r (D a)))) = 0 :=
  JAdjoint_double_zero _ _ _ (fun a => upperRows_zero_plus_average r _
    (derivativeRows_upper_zero U Λ r (D a)))

theorem actual_DQ_minus_adjoint_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Index → Derivation ℂ RecordPolynomial RecordPolynomial) :
    JAdjointInput r (r + 4) (doubleReadout r (r + 4)
      (fun a => minusRows r (derivativeRows U Λ r (D a)))) = 0 :=
  JAdjoint_double_zero _ _ _ (fun a => upperRows_zero_minus_average r _
    (derivativeRows_upper_zero U Λ r (D a)))

theorem actual_HQ_plus_adjoint_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    JAdjointInput (r + 4) r (doubleReadout (r + 4) r
      (fun a => plusRows r (derivativeRows U Λ r (OriginalRecordHorizontal.HRecord a)))) = 0 :=
  actual_DQ_plus_adjoint_zero U Λ r OriginalRecordHorizontal.HRecord

theorem actual_HQ_minus_adjoint_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    JAdjointInput r (r + 4) (doubleReadout r (r + 4)
      (fun a => minusRows r (derivativeRows U Λ r (OriginalRecordHorizontal.HRecord a)))) = 0 :=
  actual_DQ_minus_adjoint_zero U Λ r OriginalRecordHorizontal.HRecord

end ProjectiveTwistorEinsteinGerms.OriginalUpperRowsTensorBridge
end
