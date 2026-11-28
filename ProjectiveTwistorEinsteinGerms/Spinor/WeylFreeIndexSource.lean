module

public import ProjectiveTwistorEinsteinGerms.Spinor.QuadraticAlternatingAction
public import ProjectiveTwistorEinsteinGerms.Spinor.CurvatureEpsilonFormula
public import ProjectiveTwistorEinsteinGerms.Spinor.BiLowerStripPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeylFreeIndexSource

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open QuadraticAlternatingAction TwoSpinPolynomialAction BiTensorDiagonal BiTensorDifferentiation
open BiLowerStripPolynomial
open scoped BigOperators

/-- Exactly the free-index polynomial sum in the original J-star tau. -/
def prefixTau (F : Index → Index → BiPoly) (a : Index) : BiPoly :=
  ∑ b : SpinIndex, ∑ c : SpinIndex, C (X b) * X c * F (b, c) a

def weylSection (ψ : SymmetricFour ℂ) (a c : SpinIndex) : Poly :=
  quadratic (fun i j => component ψ a c i j)

def weylSectionRight (χ : SymmetricFour ℂ) (a c : SpinIndex) : BiPoly :=
  ∑ i : SpinIndex, ∑ j : SpinIndex, C (C (component χ a c i j)) * X i * X j

def plusResidual (ψ : SymmetricFour ℂ) (P : BiPoly) (a : SpinIndex) : BiPoly :=
  -(∑ c : SpinIndex, ∑ d : SpinIndex,
    epsilonUpper c d • (C (weylSection ψ a c) * leftPartial d P))

def minusResidual (χ : SymmetricFour ℂ) (P : BiPoly) (a : SpinIndex) : BiPoly :=
  -(∑ c : SpinIndex, ∑ d : SpinIndex,
    epsilonUpper c d • (weylSectionRight χ a c * pderiv d P))

theorem plusWeyl_raised (ψ : SymmetricFour ℂ) (a b : Index) :
    CurvatureEpsilonFormula.plusWeyl ψ a b =
      raised (fun j d => epsilonLower a.2 b.2 * component ψ a.1 b.1 j d) := by
  funext i j
  simp [CurvatureEpsilonFormula.plusWeyl, raised, Fin.sum_univ_two]
  ring

theorem minusWeyl_raised (χ : SymmetricFour ℂ) (a b : Index) :
    CurvatureEpsilonFormula.minusWeyl χ a b =
      raised (fun j d => epsilonLower a.1 b.1 * component χ a.2 b.2 j d) := by
  funext i j
  simp [CurvatureEpsilonFormula.minusWeyl, raised, Fin.sum_univ_two]
  ring

/-- The selected first index is restored by the original J-star sum;
the other-spin epsilon is the ORIGINAL raw lower, with its original sign. -/
theorem prefixTau_plusWeyl (ψ : SymmetricFour ℂ) (P : BiPoly) (a : Index) :
    prefixTau (fun b a => leftPolynomialAction (CurvatureEpsilonFormula.plusWeyl ψ b a) P) a =
      lowerRight (plusResidual ψ P a.1) a.2 := by
  rcases a with ⟨a, a'⟩
  simp_rw [prefixTau, plusWeyl_raised, left_action_raised]
  fin_cases a <;> fin_cases a' <;>
    simp [plusResidual, weylSection, quadratic, linear, lowerRight,
      Fin.sum_univ_two, epsilonUpper, epsilonLower,
      component_eq_record, countIndex] <;> ring

theorem prefixTau_minusWeyl (χ : SymmetricFour ℂ) (P : BiPoly) (a : Index) :
    prefixTau (fun b a => rightPolynomialAction (CurvatureEpsilonFormula.minusWeyl χ b a) P) a =
      lowerLeft (minusResidual χ P a.2) a.1 := by
  rcases a with ⟨a, a'⟩
  simp_rw [prefixTau, minusWeyl_raised, right_action_raised]
  fin_cases a <;> fin_cases a' <;>
    simp [minusResidual, weylSectionRight, linear, lowerLeft,
      Fin.sum_univ_two, epsilonUpper, epsilonLower,
      component_eq_record, countIndex] <;> ring

theorem contract_lowerRight (P : BiPoly) :
    (∑ a : SpinIndex, X a * lowerRight P a) = 0 := by
  simp [Fin.sum_univ_two, lowerRight]
  ring

theorem contract_lowerLeft (P : BiPoly) :
    (∑ a : SpinIndex, C (X a) * lowerLeft P a) = 0 := by
  simp [Fin.sum_univ_two, lowerLeft]
  ring

theorem upperRight_prefixTau_plus (ψ : SymmetricFour ℂ) (P : BiPoly) (m : ℕ) (a b : SpinIndex) :
    upperRight m (fun c => prefixTau
      (fun d e => leftPolynomialAction (CurvatureEpsilonFormula.plusWeyl ψ d e) P) (a, c)) b = 0 := by
  simp only [prefixTau_plusWeyl, upperRight, contract_lowerRight, rightNormalized,
    rightWordDerivative, map_zero, smul_zero]

theorem upperLeft_prefixTau_minus (χ : SymmetricFour ℂ) (P : BiPoly) (n : ℕ) (a b : SpinIndex) :
    upperLeft n (fun c => prefixTau
      (fun d e => rightPolynomialAction (CurvatureEpsilonFormula.minusWeyl χ d e) P) (c, b)) a = 0 := by
  simp only [prefixTau_minusWeyl, upperLeft, contract_lowerLeft, map_zero]

def weylCubic (ψ : SymmetricFour ℂ) (c : SpinIndex) : Poly :=
  ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ j : SpinIndex,
    C (component ψ c a b j) * X a * X b * X j

def weylCubicRight (χ : SymmetricFour ℂ) (c : SpinIndex) : BiPoly :=
  ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ j : SpinIndex,
    C (C (component χ c a b j)) * X a * X b * X j

/-- Restore the second selected curvature index as an actual free slot. -/
theorem contract_plusResidual (ψ : SymmetricFour ℂ) (P : BiPoly) :
    (∑ a : SpinIndex, C (X a) * plusResidual ψ P a) =
      -(∑ c : SpinIndex, ∑ d : SpinIndex,
        epsilonUpper c d • (C (weylCubic ψ c) * leftPartial d P)) := by
  simp [plusResidual, weylSection, quadratic, weylCubic, Fin.sum_univ_two,
    epsilonUpper, epsilonLower, component_eq_record, countIndex]
  ring

theorem contract_minusResidual (χ : SymmetricFour ℂ) (P : BiPoly) :
    (∑ a : SpinIndex, X a * minusResidual χ P a) =
      -(∑ c : SpinIndex, ∑ d : SpinIndex,
        epsilonUpper c d • (weylCubicRight χ c * pderiv d P)) := by
  simp [minusResidual, weylSectionRight, weylCubicRight, Fin.sum_univ_two,
    epsilonUpper, epsilonLower, component_eq_record, countIndex]
  ring

/-- The curvature derivative terms cancel by original Weyl symmetry.
Only two target derivatives remain; the two epsilon edges keep their order. -/
theorem stripLeft_plusResidual (ψ : SymmetricFour ℂ) (P : BiPoly) (n : ℕ) :
    stripLeft n (plusResidual ψ P) =
      -(((n + 1 : ℕ) : ℂ))⁻¹ •
        (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
          (epsilonUpper a b * epsilonUpper c d) •
            (C (weylSection ψ a c) * leftPartial b (leftPartial d P))) := by
  apply MvPolynomial.ext
  intro e
  simp only [stripLeft, coeff_smul, coeff_sub, derivativeLeft_coeff, plusResidual,
    coeff_neg, coeff_sum, coeff_C_mul, leftPartial_coeff]
  simp [weylSection, quadratic, Fin.sum_univ_two, epsilonUpper, epsilonLower,
    component_eq_record, countIndex, ← C_mul']
  ring

theorem stripRight_minusResidual (χ : SymmetricFour ℂ) (P : BiPoly) (m : ℕ) :
    stripRight m (minusResidual χ P) =
      -(((m + 1 : ℕ) : ℂ))⁻¹ •
        (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
          (epsilonUpper a b * epsilonUpper c d) •
            (weylSectionRight χ a c * pderiv b (pderiv d P))) := by
  simp [stripRight, minusResidual, weylSectionRight, Fin.sum_univ_two,
    epsilonUpper, epsilonLower, complex_smul, component_eq_record, countIndex]
  ring

end ProjectiveTwistorEinsteinGerms.WeylFreeIndexSource
end
