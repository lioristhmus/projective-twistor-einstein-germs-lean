module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureSpinSplit
public import ProjectiveTwistorEinsteinGerms.Spinor.CurvatureEpsilonFormula

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCurvatureEpsilonBridge

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontalBracket OriginalRecordRankZeroCurvature
open SpinConnectionAlgebra OriginalCurvatureSpinSplit

theorem zero_weyl_original (U : FreeLists ℂ) (Λ : ℂ) (v : Fin 0 → Index)
    (a b c d : Index) :
    ofInputs (U 0).1 (U 0).2 v a b c d =
      weyl (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) a b c d := by
  calc
    _ = recordEvaluation U Λ (zeroWeylJet v a b c d) :=
      (congrArg (fun J : Jet 0 => J v a b c d) (evaluate_zeroWeylJet U Λ)).symm
    _ = _ := evaluate_zeroWeylJet_spinor U Λ v a b c d

theorem evaluatedMatrix_einstein (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) :
    evaluatedMatrix U Λ a b = CurvatureEpsilonFormula.matrix
      (einstein (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) Λ) a b := by
  funext e c
  rw [evaluatedMatrix_actual]
  unfold raiseTensor CurvatureEpsilonFormula.matrix
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (fun z : ℂ => metricInverse e d * z)
  rw [candidateJet_zero]
  change ofInputs (U 0).1 (U 0).2 (Fin.elim0 : Fin 0 → Index) a b c d + scalarPart Λ a b c d = _
  rw [zero_weyl_original U Λ]
  rfl

theorem alpha_original (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    alpha (evaluatedMatrix U Λ a b) i j =
      CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ (U 0).1) a b i j +
        Λ * CurvatureEpsilonFormula.plusScalar a b i j := by
  rw [evaluatedMatrix_einstein]
  exact CurvatureEpsilonFormula.alpha_einstein _ _ _ _ _ _ _

theorem beta_original (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    beta (evaluatedMatrix U Λ a b) i j =
      CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ (U 0).2) a b i j +
        Λ * CurvatureEpsilonFormula.minusScalar a b i j := by
  rw [evaluatedMatrix_einstein]
  exact CurvatureEpsilonFormula.beta_einstein _ _ _ _ _ _ _

theorem plusSpin_original (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    recordEvaluation U Λ (plusSpin a b i j) =
      CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ (U 0).1) a b i j +
        Λ * CurvatureEpsilonFormula.plusScalar a b i j := by
  rw [evaluate_plusSpin]
  exact alpha_original U Λ a b i j

theorem minusSpin_original (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    recordEvaluation U Λ (minusSpin a b i j) =
      CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ (U 0).2) a b i j +
        Λ * CurvatureEpsilonFormula.minusScalar a b i j := by
  rw [evaluate_minusSpin]
  exact beta_original U Λ a b i j

end ProjectiveTwistorEinsteinGerms.OriginalCurvatureEpsilonBridge
end
