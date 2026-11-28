module

public import ProjectiveTwistorEinsteinGerms.Spinor.CrossEdgeSubstitution
public import ProjectiveTwistorEinsteinGerms.Spinor.UnhitLowerSubstitution

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.IncidentLowerKernel

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous BiOpeningAlgebra BiSpinSwap
open BiOutputTransfer SelectedBlockEmbedding CrossEdgeSubstitution
open scoped BigOperators

private theorem lower_coeff (H : BiPoly) (c : SpinIndex) (d : SpinIndex →₀ ℕ) :
    (lowerLeft H c).coeff d = NormalizedFreeIndexPolynomial.lower (H.coeff d) c := by
  fin_cases c
  · change (-(C (X 1) * H)).coeff d = -(X 1 * H.coeff d)
    have h (J : BiPoly) : (-J).coeff d = -(J.coeff d) := by
      simpa only [MvPolynomial.lcoeff_apply] using
        (MvPolynomial.lcoeff NormalizedFreeIndexPolynomial.Poly d).map_neg J
    rw [h, coeff_C_mul]
  · change (C (X 0) * H).coeff d = X 0 * H.coeff d
    rw [coeff_C_mul]

/-- Original normalized single-slot raw-lower formula, including the
unavailable unhit term at k=0. No homogeneity premise is added to the input. -/
theorem left_single_lower (k M : ℕ) (U : MixedInput ℂ k M) (a c : SpinIndex) :
    leftNormalized (k + 1) [a] (lowerLeft (jointDiagonal k M U) c) =
      ((k : ℂ) / ((k + 1 : ℕ) : ℂ)) •
          lowerLeft (leftNormalized k [a] (jointDiagonal k M U)) c +
        ((k + 1 : ℕ) : ℂ)⁻¹ • (epsilonLower a c • jointDiagonal k M U) := by
  apply MvPolynomial.ext
  intro d
  simp only [leftNormalized_coeff, lower_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul]
  cases k with
  | zero =>
      have h := normalized_lower_saturated 0 [a] ((jointDiagonal 0 M U).coeff d) c
        (BiTensorHomogeneous.joint_coeff_homogeneous 0 M U d) (by rfl)
      simpa [normalizedOpening, erasurePairs, normalized, wordDerivative] using h
  | succ k =>
      have h := normalized_lower_interior (k + 1) [a] ((jointDiagonal (k + 1) M U).coeff d) c
        (by simp)
      simpa [normalizedOpening, erasurePairs, normalized, wordDerivative] using h

theorem right_single_lower (N k : ℕ) (U : MixedInput ℂ N k) (a c : SpinIndex) :
    rightNormalized (k + 1) [a] (lowerRight (jointDiagonal N k U) c) =
      ((k : ℂ) / ((k + 1 : ℕ) : ℂ)) •
          lowerRight (rightNormalized k [a] (jointDiagonal N k U)) c +
        ((k + 1 : ℕ) : ℂ)⁻¹ • (epsilonLower a c • jointDiagonal N k U) := by
  have h := left_single_lower k N (TensorRightLowerNorm.swap N k U) a c
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_leftNormalized, flip_lowerLeft, flip_involutive, map_add, map_smul] using hf

/-- The actual paired epsilon wire, with the external index FIRST.
Its released partner-head contribution has coefficient +1. -/
theorem epsilon_left_split (F H : SpinIndex → BiPoly) (G : BiPoly) (r s : ℂ) (c : SpinIndex) :
    (∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y •
      (F x * (r • lowerLeft (H y) c + s • (epsilonLower y c • G)))) =
      r • lowerLeft (∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y • (F x * H y)) c +
        s • (F c * G) := by
  fin_cases c <;>
    norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower, lowerLeft, Algebra.smul_def] <;> ring

theorem epsilon_right_split (F H : SpinIndex → BiPoly) (G : BiPoly) (r s : ℂ) (c : SpinIndex) :
    (∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y •
      (F x * (r • lowerRight (H y) c + s • (epsilonLower y c • G)))) =
      r • lowerRight (∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y • (F x * H y)) c +
        s • (F c * G) := by
  fin_cases c <;>
    norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower, lowerRight, Algebra.smul_def] <;> ring

theorem left_kernel_raw {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (k M : ℕ) (U : MixedInput ℂ k M) (c : SpinIndex) :
    leftKernel s t F i (k + 1) (lowerLeft (jointDiagonal k M U) c) =
      ((k : ℂ) / ((k + 1 : ℕ) : ℂ)) • lowerLeft (leftKernel s t F i k (jointDiagonal k M U)) c +
        ((k + 1 : ℕ) : ℂ)⁻¹ • (externalLeft s t F i c * jointDiagonal k M U) := by
  rw [leftKernel_apply, leftKernel_apply]
  simp_rw [left_single_lower]
  exact epsilon_left_split _ _ _ _ _ c

theorem right_kernel_raw {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (N k : ℕ) (U : MixedInput ℂ N k) (c : SpinIndex) :
    rightKernel s t F i (k + 1) (lowerRight (jointDiagonal N k U) c) =
      ((k : ℂ) / ((k + 1 : ℕ) : ℂ)) • lowerRight (rightKernel s t F i k (jointDiagonal N k U)) c +
        ((k + 1 : ℕ) : ℂ)⁻¹ • (externalRight s t F i c * jointDiagonal N k U) := by
  rw [rightKernel_apply, rightKernel_apply]
  simp_rw [right_single_lower]
  exact epsilon_right_split _ _ _ _ _ c

theorem left_family {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (k M : ℕ) (U : MixedInput ℂ k M) :
    (fun c => leftKernel s t F i (k + 1) (lowerLeft (jointDiagonal k M U) c)) =
      ((k : ℂ) / ((k + 1 : ℕ) : ℂ)) •
          (fun c => lowerLeft (leftKernel s t F i k (jointDiagonal k M U)) c) +
        ((k + 1 : ℕ) : ℂ)⁻¹ • (fun c => externalLeft s t F i c * jointDiagonal k M U) := by
  funext c
  exact left_kernel_raw s t F i k M U c

theorem right_family {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (N k : ℕ) (U : MixedInput ℂ N k) :
    (fun c => rightKernel s t F i (k + 1) (lowerRight (jointDiagonal N k U) c)) =
      ((k : ℂ) / ((k + 1 : ℕ) : ℂ)) •
          (fun c => lowerRight (rightKernel s t F i k (jointDiagonal N k U)) c) +
        ((k + 1 : ℕ) : ℂ)⁻¹ • (fun c => externalRight s t F i c * jointDiagonal N k U) := by
  funext c
  exact right_kernel_raw s t F i N k U c

end ProjectiveTwistorEinsteinGerms.IncidentLowerKernel
end
