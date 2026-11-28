module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualHorizontalQUpperProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualQUpperPolynomial

open FixedTangent Spinor FiniteCurvature OriginalRecordPolynomialIdentities
open OriginalHorizontalHighestInsertion ActualPrefixFreeProjection ActualHorizontalQUpperProjection
open scoped BigOperators

abbrev QRow (r : ℕ) := Index × ProjectionRow r

def assemblyLinear (negative : Bool) (r : ℕ) :
    (QRow r → ℂ) →ₗ[ℂ] HighestSpinor.Array (r + 1) where
  toFun P u p := P
    ((if negative then (p 0, u (.inl 0)) else (u (.inl 0), p 0)),
      ((if negative then (1 : Fin 2) else 0),
        (HighestSpinor.count (fun z => u (slotConsEquiv r (some z))),
          onesCount (Fin.tail p))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def recordAtLinear (r : ℕ) (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    HighestSpinor.Array r →ₗ[ℂ] ℂ where
  toFun T := HighestSpinor.record T k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The computed ORIGINAL fully upper projection on the original Q row
coordinates. Every factorial average is inherited from the source. -/
def upperRows (r : ℕ) : (QRow r → ℂ) →ₗ[ℂ] (ProjectionRow (r + 1) → ℂ) :=
  LinearMap.pi fun q => (recordAtLinear (r + 1) q.2).comp
    (NestedFreeProjection.averageLinear.comp (assemblyLinear (q.1 != 0) r))

theorem assembly_plus_Qvalues (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    assemblyLinear false r (fun t => recordEvaluation U Λ (QRecord t.1 r t.2)) =
      plusQArray U Λ r := by
  funext u p
  unfold assemblyLinear plusQArray HighestSpinor.ofInput Qplus
  rw [mixedComponent_inverse]
  rfl

theorem assembly_minus_Qvalues (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    assemblyLinear true r (fun t => recordEvaluation U Λ (QRecord t.1 r t.2)) =
      minusQArray U Λ r := by
  funext u p
  unfold assemblyLinear minusQArray HighestSpinor.ofNegative HighestSpinor.ofInput
  rw [mixedComponent_comm]
  unfold Qminus
  rw [mixedComponent_inverse]
  rfl

private theorem mean_zero_of_plus {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.plusProjection T = 0) : HighestSpinor.average T = 0 := by
  have he := congrArg HighestSpinor.ofInput h
  rw [HighestSpinor.ofInput_plusProjection] at he
  have hz : HighestSpinor.ofInput (0 : FreePlus ℂ r) = 0 := by
    funext u p
    exact map_zero (mixedComponent ℂ (r + 4) r (HighestSpinor.count u) (onesCount p))
  exact he.trans hz

private theorem mean_zero_of_minus {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.minusProjection T = 0) : HighestSpinor.average T = 0 := by
  have he := congrArg HighestSpinor.ofNegative h
  have hid : HighestSpinor.ofNegative (HighestSpinor.minusProjection T) = HighestSpinor.average T := by
    change HighestSpinor.ofInput ((TensorProduct.comm ℂ (symmetricForms ℂ r)
      (symmetricForms ℂ (r + 4))) ((TensorProduct.comm ℂ (symmetricForms ℂ r)
        (symmetricForms ℂ (r + 4))).symm (HighestSpinor.plusProjection T))) = _
    rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection]
  rw [hid] at he
  have hz : HighestSpinor.ofNegative (0 : FreeMinus ℂ r) = 0 := by
    funext u p
    change mixedComponent ℂ (r + 4) r (HighestSpinor.count u) (onesCount p)
      ((TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))) 0) = 0
    rw [map_zero, map_zero]
  exact he.trans hz

theorem upperRows_Qvalues_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    upperRows r (fun t => recordEvaluation U Λ (QRecord t.1 r t.2)) = 0 := by
  funext q
  rcases q with ⟨t, k⟩
  fin_cases t
  · change HighestSpinor.record
      (NestedFreeProjection.average
        (assemblyLinear false r (fun t => recordEvaluation U Λ (QRecord t.1 r t.2)))) k = 0
    rw [assembly_plus_Qvalues, NestedFreeProjection.average_eq_original (r + 1),
      mean_zero_of_plus _ (Qplus_upper_zero U Λ r)]
    rfl
  · change HighestSpinor.record
      (NestedFreeProjection.average
        (assemblyLinear true r (fun t => recordEvaluation U Λ (QRecord t.1 r t.2)))) k = 0
    rw [assembly_minus_Qvalues, NestedFreeProjection.average_eq_original (r + 1),
      mean_zero_of_minus _ (Qminus_upper_zero U Λ r)]
    rfl

/-- Extend a constant complex matrix coefficientwise to the original record
polynomial algebra. No record variable is conjugated or specialized. -/
def polynomialLift {ι κ : Type*} [Fintype ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → RecordPolynomial) (k : κ) : RecordPolynomial := by
  classical
  exact ∑ i : ι, P i * MvPolynomial.C (L (Pi.single i (1 : ℂ)) k)

theorem evaluate_polynomialLift {ι κ : Type*} [Fintype ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → RecordPolynomial) (k : κ)
    (U : FreeLists ℂ) (Λ : ℂ) :
    recordEvaluation U Λ (polynomialLift L P k) =
      L (fun i => recordEvaluation U Λ (P i)) k := by
  classical
  have hv : (fun i => recordEvaluation U Λ (P i)) =
      ∑ i : ι, recordEvaluation U Λ (P i) • Pi.single i (1 : ℂ) := by
    funext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i : ι, recordEvaluation U Λ (P i) * L (Pi.single i (1 : ℂ)) k := by
      simp [polynomialLift, recordEvaluation]
    _ = L (∑ i : ι, recordEvaluation U Λ (P i) • Pi.single i (1 : ℂ)) k := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by rw [← hv]

theorem derivation_polynomialLift {ι κ : Type*} [Fintype ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → RecordPolynomial) (k : κ)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) :
    D (polynomialLift L P k) = polynomialLift L (fun i => D (P i)) k := by
  simp only [polynomialLift, map_sum, Derivation.leibniz, MvPolynomial.derivation_C,
    smul_eq_mul, mul_zero, zero_add, mul_comm]

def upperPolynomial (r : ℕ) (P : QRow r → RecordPolynomial) : ProjectionRow (r + 1) → RecordPolynomial :=
  polynomialLift (upperRows r) P

theorem Q_upper_polynomial_zero (r : ℕ) (k : ProjectionRow (r + 1)) :
    upperPolynomial r (fun t => QRecord t.1 r t.2) k = 0 := by
  apply recordEvaluation_ext
  intro U Λ
  rw [map_zero]
  unfold upperPolynomial
  rw [evaluate_polynomialLift]
  exact congrFun (upperRows_Qvalues_zero U Λ r) k

/-- Differentiating the same constant zero-upper-projection identity is
legitimate for every original complex derivation, hence for every actual H. -/
theorem DQ_upper_polynomial_zero (r : ℕ) (k : ProjectionRow (r + 1))
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) :
    upperPolynomial r (fun t => D (QRecord t.1 r t.2)) k = 0 := by
  calc
    _ = D (upperPolynomial r (fun t => QRecord t.1 r t.2) k) :=
      (derivation_polynomialLift (upperRows r) (fun t => QRecord t.1 r t.2) k D).symm
    _ = 0 := by rw [Q_upper_polynomial_zero, map_zero]

end ProjectiveTwistorEinsteinGerms.ActualQUpperPolynomial
end
