module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow0 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 0 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 0 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow1 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 1 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 1 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow2 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 2 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 2 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow3 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 3 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 3 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow4 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 4 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 4 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow5 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 5 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 5 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow6 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 6 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 6 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow7 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 7 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 7 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow8 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 8 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 8 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.nineCertificateRow9 (j : Fin 10) :
    (nineDirectionSystem nineFlatCovectors * nineGridDecoder) 9 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 9 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases j <;> norm_num [ nineDirectionSystem, nineFlatCovectors, nineDirectionGrid, nineGridDecoder, nineQuadRow, Matrix.one_apply]

theorem S_5_2_nine_grid_right_inverse_v1.main : nineDirectionSystem nineFlatCovectors * nineGridDecoder = 1 := by
  funext i j
  fin_cases i
  · exact nineCertificateRow0 j
  · exact nineCertificateRow1 j
  · exact nineCertificateRow2 j
  · exact nineCertificateRow3 j
  · exact nineCertificateRow4 j
  · exact nineCertificateRow5 j
  · exact nineCertificateRow6 j
  · exact nineCertificateRow7 j
  · exact nineCertificateRow8 j
  · exact nineCertificateRow9 j

theorem S_5_2_nine_grid_right_inverse_v1 : T_5_2_nine_grid_right_inverse := by
  unfold T_5_2_nine_grid_right_inverse
  exact S_5_2_nine_grid_right_inverse_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
