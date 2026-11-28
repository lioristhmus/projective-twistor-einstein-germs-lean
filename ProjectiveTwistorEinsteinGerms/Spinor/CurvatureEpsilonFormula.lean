module

public import ProjectiveTwistorEinsteinGerms.Spinor.FreeInputs
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CurvatureEpsilonFormula

open FixedTangent PlaneWaves Spinor OrderZeroCurvature SpinConnectionAlgebra
open scoped BigOperators

/-- Raise the original last curvature index, without a transpose or sign change. -/
def matrix (T : Tensor) (a b : Index) : Matrix Index Index ℂ :=
  fun e c => ∑ d : Index, metricInverse e d * T a b c d

theorem matrix_add (T S : Tensor) (a b : Index) :
    matrix (T + S) a b = matrix T a b + matrix S a b := by
  funext e c
  simp [matrix, mul_add, Finset.sum_add_distrib]

theorem alpha_add (N M : Matrix Index Index ℂ) : alpha (N + M) = alpha N + alpha M := by
  funext i j
  simp [alpha, Finset.sum_add_distrib, mul_add]

theorem beta_add (N M : Matrix Index Index ℂ) : beta (N + M) = beta N + beta M := by
  funext i j
  simp [beta, Finset.sum_add_distrib, mul_add]

def plusWeyl (ψ : SymmetricFour ℂ) (a b : Index) : SpinMatrix := fun i j =>
  epsilonLower a.2 b.2 * ∑ d : SpinIndex, epsilonUpper i d * component ψ a.1 b.1 j d

def minusWeyl (χ : SymmetricFour ℂ) (a b : Index) : SpinMatrix := fun i j =>
  epsilonLower a.1 b.1 * ∑ d : SpinIndex, epsilonUpper i d * component χ a.2 b.2 j d

/-- The opposite Weyl input cancels by symmetric/alternating contraction.
The surviving coefficient is one, with the original epsilon orientation. -/
theorem alpha_weyl (ψ χ : SymmetricFour ℂ) (a b : Index) (i j : SpinIndex) :
    alpha (matrix (weyl ψ χ) a b) i j = plusWeyl ψ a b i j := by
  simp only [alpha, matrix, weyl, plusWeyl, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> norm_num [metricInverse, epsilonUpper, epsilonLower] <;>
    simp only [component_swap23 χ a.2 b.2 (0 : SpinIndex) (1 : SpinIndex)] <;>
    split_ifs <;> ring

theorem beta_weyl (ψ χ : SymmetricFour ℂ) (a b : Index) (i j : SpinIndex) :
    beta (matrix (weyl ψ χ) a b) i j = minusWeyl χ a b i j := by
  simp only [beta, matrix, weyl, minusWeyl, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> norm_num [metricInverse, epsilonUpper, epsilonLower] <;>
    simp only [component_swap23 ψ a.1 b.1 (0 : SpinIndex) (1 : SpinIndex)] <;> ring

def plusScalar (a b : Index) : SpinMatrix := fun i j =>
  (1 / 6 : ℂ) * ((if i = a.1 then 1 else 0) * metric b (j, a.2) -
    (if i = b.1 then 1 else 0) * metric a (j, b.2))

def minusScalar (a b : Index) : SpinMatrix := fun i j =>
  (1 / 6 : ℂ) * ((if i = a.2 then 1 else 0) * metric b (a.1, j) -
    (if i = b.2 then 1 else 0) * metric a (b.1, j))

theorem alpha_scalar (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    alpha (matrix (scalarPart Λ) a b) i j = Λ * plusScalar a b i j := by
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [alpha, matrix, scalarPart, plusScalar, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, metric, epsilonUpper, epsilonLower] <;> ring

theorem beta_scalar (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    beta (matrix (scalarPart Λ) a b) i j = Λ * minusScalar a b i j := by
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [beta, matrix, scalarPart, minusScalar, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, metric, epsilonUpper, epsilonLower] <;> ring

theorem alpha_einstein (ψ χ : SymmetricFour ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    alpha (matrix (einstein ψ χ Λ) a b) i j = plusWeyl ψ a b i j + Λ * plusScalar a b i j := by
  change alpha (matrix (weyl ψ χ + scalarPart Λ) a b) i j = _
  rw [matrix_add, alpha_add]
  change alpha (matrix (weyl ψ χ) a b) i j + alpha (matrix (scalarPart Λ) a b) i j = _
  rw [alpha_weyl, alpha_scalar]

theorem beta_einstein (ψ χ : SymmetricFour ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    beta (matrix (einstein ψ χ Λ) a b) i j = minusWeyl χ a b i j + Λ * minusScalar a b i j := by
  change beta (matrix (weyl ψ χ + scalarPart Λ) a b) i j = _
  rw [matrix_add, beta_add]
  change beta (matrix (weyl ψ χ) a b) i j + beta (matrix (scalarPart Λ) a b) i j = _
  rw [beta_weyl, beta_scalar]

end ProjectiveTwistorEinsteinGerms.CurvatureEpsilonFormula
end
