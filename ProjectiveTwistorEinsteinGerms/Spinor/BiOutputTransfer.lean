module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiPrimedOpening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiOutputTransfer

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation BiOpeningAlgebra
open BiSpinSwap BiPrimedOpening ActualSecondOpening

theorem contractLeft_lowerLeft (T : SpinIndex → BiPoly) (a : SpinIndex) :
    contractLeft (fun c => lowerLeft (T c) a) = lowerLeft (contractLeft T) a := by
  by_cases ha : a = 0 <;> simp [contractLeft, lowerLeft, ha] <;> ring

theorem contractLeft_lowerRight (T : SpinIndex → BiPoly) (a : SpinIndex) :
    contractLeft (fun c => lowerRight (T c) a) = lowerRight (contractLeft T) a := by
  by_cases ha : a = 0 <;> simp [contractLeft, lowerRight, ha] <;> ring

theorem contractRight_lowerLeft (T : SpinIndex → BiPoly) (a : SpinIndex) :
    contractRight (fun c => lowerLeft (T c) a) = lowerLeft (contractRight T) a := by
  by_cases ha : a = 0 <;> simp [contractRight, lowerLeft, ha] <;> ring

theorem contractRight_lowerRight (T : SpinIndex → BiPoly) (a : SpinIndex) :
    contractRight (fun c => lowerRight (T c) a) = lowerRight (contractRight T) a := by
  by_cases ha : a = 0 <;> simp [contractRight, lowerRight, ha] <;> ring

/-- The ORIGINAL lower stripping, acting in the unprimed variable layer. -/
def stripLeft (N : ℕ) : (SpinIndex → BiPoly) →ₗ[ℂ] BiPoly :=
  (((N + 1 : ℕ) : ℂ))⁻¹ •
    ((derivativeLeft 0).comp (LinearMap.proj (1 : SpinIndex)) -
      (derivativeLeft 1).comp (LinearMap.proj (0 : SpinIndex)))

/-- The ORIGINAL lower stripping in the independent primed variables. -/
def stripRight (N : ℕ) : (SpinIndex → BiPoly) →ₗ[ℂ] BiPoly :=
  (((N + 1 : ℕ) : ℂ))⁻¹ •
    (((pderiv (R := NormalizedFreeIndexPolynomial.Poly) (0 : SpinIndex)).toLinearMap.restrictScalars ℂ).comp
        (LinearMap.proj (1 : SpinIndex)) -
      ((pderiv (R := NormalizedFreeIndexPolynomial.Poly) (1 : SpinIndex)).toLinearMap.restrictScalars ℂ).comp
        (LinearMap.proj (0 : SpinIndex)))

theorem stripLeft_apply (N : ℕ) (T : SpinIndex → BiPoly) :
    stripLeft N T = (((N + 1 : ℕ) : ℂ))⁻¹ • (derivativeLeft 0 (T 1) - derivativeLeft 1 (T 0)) := rfl

theorem stripRight_apply (N : ℕ) (T : SpinIndex → BiPoly) :
    stripRight N T = (((N + 1 : ℕ) : ℂ))⁻¹ • (pderiv 0 (T 1) - pderiv 1 (T 0)) := rfl

theorem stripLeft_coeff (N : ℕ) (T : SpinIndex → BiPoly) (d : SpinIndex →₀ ℕ) :
    (stripLeft N T).coeff d = strip N (fun c => (T c).coeff d) := by
  simp only [stripLeft_apply, coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    derivativeLeft_coeff, strip]

theorem derivativeLeft_commute (a b : SpinIndex) (P : BiPoly) :
    derivativeLeft a (derivativeLeft b P) = derivativeLeft b (derivativeLeft a P) := by
  apply MvPolynomial.ext
  intro d
  simp only [derivativeLeft_coeff]
  exact pderiv_comm a b (P.coeff d)

theorem leftNormalized_single (N : ℕ) (a : SpinIndex) (P : BiPoly) :
    leftNormalized (N + 1) [a] P = (((N + 1 : ℕ) : ℂ))⁻¹ • derivativeLeft a P := by
  apply MvPolynomial.ext
  intro d
  simp only [leftNormalized_coeff, TensorLowerNorm.normalized_single, upper, coeff_smul,
    derivativeLeft_coeff]

theorem stripLeft_upper (N : ℕ) (P : BiPoly) :
    stripLeft N (fun a => leftNormalized (N + 1) [a] P) = 0 := by
  rw [stripLeft_apply, leftNormalized_single, leftNormalized_single, map_smul, map_smul,
    derivativeLeft_commute (0 : SpinIndex) 1, sub_self, smul_zero]

/-- Source J* tau on an old upper block: literal u^c partial_a D_c / N. -/
def transferLeft (N : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) : BiPoly :=
  ((N : ℂ))⁻¹ • contractLeft (fun c => derivativeLeft a (T c))

def transferRight (N : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) : BiPoly :=
  ((N : ℂ))⁻¹ • contractRight (fun c => pderiv a (T c))

/-- The mixed second derivatives cancel before taking any coefficient mass. -/
theorem stripLeft_transfer (N : ℕ) (T : SpinIndex → BiPoly) (hN : 0 < N) :
    stripLeft N (transferLeft N T) = -((N : ℂ))⁻¹ • stripLeft N T := by
  have h : transferLeft N T =
      ((((N + 1 : ℕ) : ℂ)) / (N : ℂ)) • (fun a => leftNormalized (N + 1) [a] (contractLeft T)) -
        ((N : ℂ))⁻¹ • T := by
    funext a
    exact normalized_opened_derivative_pos N T hN a
  rw [h, map_sub, map_smul, map_smul, stripLeft_upper, smul_zero, zero_sub, neg_smul]

theorem flip_stripLeft (N : ℕ) (T : SpinIndex → BiPoly) :
    BiSpinSwap.flip (stripLeft N T) = stripRight N (fun a => BiSpinSwap.flip (T a)) := by
  simp only [stripLeft_apply, stripRight_apply, map_smul, map_sub, flip_derivativeLeft]

theorem flip_transferLeft (N : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) :
    BiSpinSwap.flip (transferLeft N T a) = transferRight N (fun c => BiSpinSwap.flip (T c)) a := by
  simp only [transferLeft, transferRight, map_smul, flip_contractLeft, flip_derivativeLeft]

theorem stripRight_transfer (N : ℕ) (T : SpinIndex → BiPoly) (hN : 0 < N) :
    stripRight N (transferRight N T) = -((N : ℂ))⁻¹ • stripRight N T := by
  have h := stripLeft_transfer N (fun c => BiSpinSwap.flip (T c)) hN
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_stripLeft, flip_transferLeft, map_smul, flip_involutive] using hf

end ProjectiveTwistorEinsteinGerms.BiOutputTransfer
end
