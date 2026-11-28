module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualFirstOpening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSecondOpening

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation FiniteTensorProduct
open NormalizedContractionDiagram ActualContractionTensor ContractionOpeningFormula
open BiOpeningAlgebra ActualFirstOpening ContractionOutputDegree
open scoped BigOperators

/-- Literal unprimed partial differentiation of the SAME joint polynomial. -/
def derivativeLeft (a : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly :=
  liftCoefficients (pderiv (R := ℂ) a).toLinearMap

theorem derivativeLeft_coeff (a : SpinIndex) (P : BiPoly) (d : SpinIndex →₀ ℕ) :
    (derivativeLeft a P).coeff d = pderiv a (P.coeff d) := rfl

theorem contractLeft_coeff (T : SpinIndex → BiPoly) (d : SpinIndex →₀ ℕ) :
    (contractLeft T).coeff d = contract (fun c => (T c).coeff d) := by
  simp [contractLeft, contract]

theorem normalized_opened_derivative_joint (m : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) :
    (((m + 1 : ℕ) : ℂ))⁻¹ • contractLeft (fun c => derivativeLeft a (T c)) =
      ((((m + 2 : ℕ) : ℂ)) / (((m + 1 : ℕ) : ℂ))) •
        leftNormalized (m + 2) [a] (contractLeft T) - (((m + 1 : ℕ) : ℂ))⁻¹ • T a := by
  apply MvPolynomial.ext
  intro d
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_smul,
    contractLeft_coeff, derivativeLeft_coeff, leftNormalized_coeff]
  rw [TensorLowerNorm.normalized_single]
  exact normalized_opened_derivative m (fun c => (T c).coeff d) a

theorem normalized_opened_derivative_pos (N : ℕ) (T : SpinIndex → BiPoly)
    (hN : 0 < N) (a : SpinIndex) :
    ((N : ℂ))⁻¹ • contractLeft (fun c => derivativeLeft a (T c)) =
      ((((N + 1 : ℕ) : ℂ)) / (N : ℂ)) • leftNormalized (N + 1) [a] (contractLeft T) -
        ((N : ℂ))⁻¹ • T a := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simpa only [hm, Nat.succ_eq_add_one, Nat.add_assoc] using normalized_opened_derivative_joint m T a

theorem source_actual_rank {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) (hD : Admissible D p) :
    rankSum (residual D p) (List.finRange a) = (∑ i : Fin a, p i) - 2 * e := by
  rw [actual_output_rank]
  exact outputDegree_eq_total_sub D p hD

/-- SECOND opening on the ORIGINAL actual joint outputs. N is the actual
number of free output slots, proved equal to sum p_i-2e; the source N>=1
condition is retained. The upper operator is the original normalized
single derivative, with denominator N+1 and no component rescaling. -/
theorem actual_second_opening {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ n (q v)) (hp : p v = n + 1) (hD : Admissible D p) (hE : Admissible E q)
    (hN : 0 < rankSum (residual D p) (List.finRange a)) (a0 : SpinIndex) :
    let N := rankSum (residual D p) (List.finRange a)
    let M := rankSum (residual E q) (List.finRange a)
    ((N : ℂ))⁻¹ • contractLeft (fun c => derivativeLeft a0
      (jointDiagonal N M (diagram D E p q (lowerReplacement p q U v n hp W c)))) =
      ((((N + 1 : ℕ) : ℂ)) / (N : ℂ)) • leftNormalized (N + 1) [a0]
        ((((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts D v).map
          (fun t => portSign t • openedAtVertex D E p q U v n W t)).sum) -
        ((N : ℂ))⁻¹ • jointDiagonal N M (diagram D E p q (lowerReplacement p q U v n hp W a0)) := by
  dsimp only
  have h := normalized_opened_derivative_pos
    (rankSum (residual D p) (List.finRange a))
    (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacement p q U v n hp W c)))
    hN a0
  rw [actual_first_opening D E p q U v n W hp hD hE] at h
  exact h

end ProjectiveTwistorEinsteinGerms.ActualSecondOpening
end
