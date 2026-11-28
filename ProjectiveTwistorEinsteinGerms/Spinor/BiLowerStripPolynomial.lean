module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorHomogeneous

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiLowerStripPolynomial

open FixedTangent Spinor MvPolynomial NormalizedLowerProduct
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous
open scoped BigOperators

def derivativeLeft (a : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly :=
  liftCoefficients (pderiv a).toLinearMap

theorem derivativeLeft_coeff (a : SpinIndex) (P : BiPoly) (d : SpinIndex →₀ ℕ) :
    (derivativeLeft a P).coeff d = pderiv a (P.coeff d) := rfl

def upperLeft (n : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) : BiPoly :=
  leftNormalized (n + 1) [a] (∑ c : SpinIndex, C (X c) * T c)

def upperRight (m : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) : BiPoly :=
  rightNormalized (m + 1) [a] (∑ c : SpinIndex, X c * T c)

/-- ORIGINAL raw lower signs in the unprimed factor. -/
def lowerLeft (P : BiPoly) (a : SpinIndex) : BiPoly :=
  if a = 0 then -(C (X 1) * P) else C (X 0) * P

/-- ORIGINAL raw lower signs in the independent primed factor. -/
def lowerRight (P : BiPoly) (a : SpinIndex) : BiPoly :=
  if a = 0 then -(X 1 * P) else X 0 * P

def stripLeft (n : ℕ) (T : SpinIndex → BiPoly) : BiPoly :=
  (((n + 1 : ℕ) : ℂ))⁻¹ • (derivativeLeft 0 (T 1) - derivativeLeft 1 (T 0))

def stripRight (m : ℕ) (T : SpinIndex → BiPoly) : BiPoly :=
  (((m + 1 : ℕ) : ℂ))⁻¹ • (pderiv 0 (T 1) - pderiv 1 (T 0))

theorem normalized_single (n : ℕ) (a : SpinIndex) (P : NormalizedFreeIndexPolynomial.Poly) :
    normalized (n + 1) [a] P = NormalizedFreeIndexPolynomial.upper n P a := by
  simp [normalized, wordDerivative, NormalizedFreeIndexPolynomial.upper]

theorem leftNormalized_single (n : ℕ) (a : SpinIndex) (P : BiPoly) :
    leftNormalized (n + 1) [a] P = (((n + 1 : ℕ) : ℂ))⁻¹ • derivativeLeft a P := by
  apply MvPolynomial.ext
  intro d
  simp only [leftNormalized_coeff, normalized_single, NormalizedFreeIndexPolynomial.upper,
    coeff_smul, derivativeLeft_coeff]

theorem rightNormalized_single (m : ℕ) (a : SpinIndex) (P : BiPoly) :
    rightNormalized (m + 1) [a] P = (((m + 1 : ℕ) : ℂ))⁻¹ • pderiv a P := by
  simp [rightNormalized, rightWordDerivative]

theorem upperLeft_coeff (n : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) (d : SpinIndex →₀ ℕ) :
    (upperLeft n T a).coeff d = NormalizedFreeIndexPolynomial.upper n
      (NormalizedFreeIndexPolynomial.contract (fun c => (T c).coeff d)) a := by
  simp only [upperLeft, leftNormalized_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_C_mul, normalized_single,
    Fin.sum_univ_two, NormalizedFreeIndexPolynomial.contract]

theorem coefficientSlice_upperRight (m : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex)
    (d : SpinIndex →₀ ℕ) :
    coefficientSlice d (upperRight m T a) = NormalizedFreeIndexPolynomial.upper m
      (NormalizedFreeIndexPolynomial.contract (fun c => coefficientSlice d (T c))) a := by
  simp only [upperRight, coefficientSlice_rightNormalized, normalized_single, (coefficientSlice d).map_add,
    coefficientSlice_X_mul, Fin.sum_univ_two, NormalizedFreeIndexPolynomial.contract]

theorem lowerLeft_coeff (P : BiPoly) (a : SpinIndex) (d : SpinIndex →₀ ℕ) :
    (lowerLeft P a).coeff d = NormalizedFreeIndexPolynomial.lower (P.coeff d) a := by
  fin_cases a
  · change (-(C (X 1) * P)).coeff d = -(X 1 * P.coeff d)
    have h (Q : BiPoly) : (-Q).coeff d = -(Q.coeff d) := by
      simpa only [MvPolynomial.lcoeff_apply] using
        (MvPolynomial.lcoeff NormalizedFreeIndexPolynomial.Poly d).map_neg Q
    rw [h, coeff_C_mul]
  · change (C (X 0) * P).coeff d = X 0 * P.coeff d
    rw [coeff_C_mul]

theorem coefficientSlice_lowerRight (P : BiPoly) (a : SpinIndex) (d : SpinIndex →₀ ℕ) :
    coefficientSlice d (lowerRight P a) =
      NormalizedFreeIndexPolynomial.lower (coefficientSlice d P) a := by
  fin_cases a
  · change coefficientSlice d (-(X 1 * P)) = -(X 1 * coefficientSlice d P)
    rw [(coefficientSlice d).map_neg, coefficientSlice_X_mul]
  · change coefficientSlice d (X 0 * P) = X 0 * coefficientSlice d P
    exact coefficientSlice_X_mul d 0 P

theorem stripLeft_coeff (n : ℕ) (T : SpinIndex → BiPoly) (d : SpinIndex →₀ ℕ) :
    (stripLeft n T).coeff d = NormalizedFreeIndexPolynomial.strip n (fun c => (T c).coeff d) := by
  simp only [stripLeft, coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    derivativeLeft_coeff, NormalizedFreeIndexPolynomial.strip]

theorem coefficientSlice_stripRight (m : ℕ) (T : SpinIndex → BiPoly) (d : SpinIndex →₀ ℕ) :
    coefficientSlice d (stripRight m T) =
      NormalizedFreeIndexPolynomial.strip m (fun c => coefficientSlice d (T c)) := by
  simp only [stripRight, (coefficientSlice d).map_smul, (coefficientSlice d).map_sub, coefficientSlice_pderiv,
    NormalizedFreeIndexPolynomial.strip]

/-- Exact source lower complement in the first factor, before any mass estimate. -/
theorem left_lower_complement (n : ℕ) (T : SpinIndex → BiPoly)
    (h : ∀ a d, ((T a).coeff d).IsHomogeneous n) (a : SpinIndex) :
    T a - upperLeft n T a = lowerLeft (stripLeft n T) a := by
  apply MvPolynomial.ext
  intro d
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    upperLeft_coeff, lowerLeft_coeff, stripLeft_coeff]
  have he := congrFun (NormalizedFreeIndexPolynomial.strip_decomposition n
    (fun c => (T c).coeff d) (fun c => h c d)) a
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

/-- Exact source lower complement in the second factor, by independent
coefficient extraction; no spin factors are identified. -/
theorem right_lower_complement (m : ℕ) (T : SpinIndex → BiPoly)
    (h : ∀ a d, (coefficientSlice d (T a)).IsHomogeneous m) (a : SpinIndex) :
    T a - upperRight m T a = lowerRight (stripRight m T) a := by
  apply BiTensorHomogeneous.coefficientSlice_ext
  intro d
  rw [(coefficientSlice d).map_sub, coefficientSlice_upperRight,
    coefficientSlice_lowerRight, coefficientSlice_stripRight]
  have he := congrFun (NormalizedFreeIndexPolynomial.strip_decomposition m
    (fun c => coefficientSlice d (T c)) (fun c => h c d)) a
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

end ProjectiveTwistorEinsteinGerms.BiLowerStripPolynomial
end
