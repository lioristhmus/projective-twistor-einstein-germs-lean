module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_frame_form

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_frame_matrix_v1.entry (M : Matrix (Fin 6) (Fin 6) ℂ) (l l' : Fin 6) :
    M l l' = bundleForm M (Pi.single l 1) (Pi.single l' 1) := by
  rw [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

theorem S_4_2_tractor_frame_matrix_v1.congr (A H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) :
    bundleForm (A.transpose * H * A) u v = bundleForm H (A.mulVec u) (A.mulVec v) := by
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_tractor_frame_matrix_v1 (hL : T_4_2_tractor_linear)
    (hC : T_4_2_tractor_const_data) (hF : T_4_tractor_frame_form) :
    T_4_2_tractor_frame_matrix := by
  unfold T_4_2_tractor_frame_matrix
  intro m F hFm
  obtain ⟨-, hB, hM, -⟩ := hL
  obtain ⟨-, -, -, -, hdet, -⟩ := hC
  have hF' := hF
  unfold T_4_tractor_frame_form at hF'
  have heq : (trFrameMat F).transpose * trFormMatAt m * trFrameMat F = trFormMatAt metric := by
    refine Matrix.ext fun l l' => ?_
    rw [S_4_2_tractor_frame_matrix_v1.entry
        ((trFrameMat F).transpose * trFormMatAt m * trFrameMat F) l l',
      S_4_2_tractor_frame_matrix_v1.entry (trFormMatAt metric) l l',
      S_4_2_tractor_frame_matrix_v1.congr, hB, hB, hM, hM]
    exact (hF' m F hFm _ _).symm
  refine ⟨heq, fun h0 => ?_⟩
  have hmet : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse metric_mul_self
  have hz : (trFormMatAt metric).det = 0 := by
    rw [← heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
    ring
  exact hdet metric hmet hz

end ProjectiveTwistorEinsteinGerms.Cards
