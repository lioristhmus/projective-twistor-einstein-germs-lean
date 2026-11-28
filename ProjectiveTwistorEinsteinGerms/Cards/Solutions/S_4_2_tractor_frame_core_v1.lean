module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_frame_core_v1.entry (M : Matrix (Fin 6) (Fin 6) ℂ) (l l' : Fin 6) :
    M l l' = bundleForm M (Pi.single l 1) (Pi.single l' 1) := by
  rw [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

theorem S_4_2_tractor_frame_core_v1.congr (A H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) :
    bundleForm (A.transpose * H * A) u v = bundleForm H (A.mulVec u) (A.mulVec v) := by
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_tractor_frame_core_v1.metric_congr (m F : Matrix Index Index ℂ) (a b : Point) :
    metricPair (F.transpose * m * F) a b = metricPair m (F.mulVec a) (F.mulVec b) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_tractor_frame_core_v1.sum_col (A : Matrix (Fin 6) (Fin 6) ℂ) (c : Fin 6 → ℂ) :
    ∑ l : Fin 6, c l • A.mulVec (Pi.single l 1) = A.mulVec c := by
  funext i
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem S_4_2_tractor_frame_core_v1.theta_smul (a : ℂ) (v : Point) :
    trTheta (a • v) = a • trTheta v := by
  funext l
  simp only [trTheta, trVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem S_4_2_tractor_frame_core_v1 (hL : T_4_2_tractor_linear) (hC : T_4_2_tractor_const_data)
    (hFM : T_4_2_tractor_frame_matrix) (hPar : T_4_2_tractor_transport_parallel)
    (hNull : T_4_2_tractor_transport_null) (hN : T_4_2_null_readout) :
    T_4_2_tractor_frame_core := by
  unfold T_4_2_tractor_frame_core
  intro Λ g F γ P ρ₀ R K T Tm hD hP hTm x d c z w s τ hx hz1 hz2 hy hhit
  obtain ⟨-, -, hRρ, -, hball, hframe, hflow, hdir, hρ, -⟩ := hD
  obtain ⟨hτ, hpos, hvel⟩ := hhit
  obtain ⟨-, -, hM, -⟩ := hL
  obtain ⟨-, -, hfr, -, hdetH, -⟩ := hC
  have hτT : ‖τ‖ < T := lt_of_lt_of_le hτ hTm
  have hk : ‖(F x).mulVec (nullDir d z)‖ < K := hdir d x z hx hz1 hz2
  have hFx : (F x).transpose * g x * F x = metric :=
    (hframe.2 x (mem_ball_zero_iff.mpr hx)).2.1
  have hFy : (F (hitBase c w)).transpose * g (hitBase c w) * F (hitBase c w) = metric :=
    (hframe.2 _ (mem_ball_zero_iff.mpr hy)).2.1
  have hnull : metricPair (g x) ((F x).mulVec (nullDir d z)) ((F x).mulVec (nullDir d z)) = 0 := by
    rw [← S_4_2_tractor_frame_core_v1.metric_congr, hFx]
    exact hN.1 d z
  have hPar' := hPar
  unfold T_4_2_tractor_transport_parallel at hPar'
  obtain ⟨hpres, -⟩ := hPar' Λ g γ P ρ₀ R K T hball hflow hP hρ x _ hx hk
  have hNull' := hNull
  unfold T_4_2_tractor_transport_null at hNull'
  obtain ⟨hI, -, hX⟩ := hNull' Λ g γ P ρ₀ R K T hball hflow hP hρ x _ hx hk hnull τ hτT
  obtain ⟨hMH, hMdet⟩ := hFM _ _ hFy
  have hMu : IsUnit (trFrameMat (F (hitBase c w))).det := isUnit_iff_ne_zero.mpr hMdet
  have hinv : ∀ v : Fin 6 → ℂ, (trFrameMat (F (hitBase c w)))⁻¹.mulVec
      ((trFrameMat (F (hitBase c w))).mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec]
  have hinv2 : ∀ v : Fin 6 → ℂ, (trFrameMat (F (hitBase c w))).mulVec
      ((trFrameMat (F (hitBase c w)))⁻¹.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
  have hE : ∀ l : Fin 6, tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) l =
      ((trFrameMat (F (hitBase c w)))⁻¹ * P x ((F x).mulVec (nullDir d z)) τ).mulVec
        (Pi.single l 1) := fun l => by
    rw [tractorFrameVec, Matrix.mulVec_mulVec]
  have hsum : ∀ cc : Fin 6 → ℂ,
      ∑ l : Fin 6, cc l • tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) l =
        (trFrameMat (F (hitBase c w)))⁻¹.mulVec
          ((P x ((F x).mulVec (nullDir d z)) τ).mulVec cc) := fun cc => by
    simp only [hE]
    rw [S_4_2_tractor_frame_core_v1.sum_col, ← Matrix.mulVec_mulVec]
  have hMI : (trFrameMat (F (hitBase c w))).mulVec (trI Λ) = trI Λ := by
    rw [hM, trI, hfr, Matrix.mulVec_zero]
  have hMX : (trFrameMat (F (hitBase c w))).mulVec trX = trX := by
    rw [hM, trX, hfr, Matrix.mulVec_zero]
  have hMθ : (trFrameMat (F (hitBase c w))).mulVec (trTheta (nullDir c (hitDir w))) =
      trTheta (canonDir F c w) := by
    rw [hM, trTheta, hfr]
    rfl
  have hPx : (P x ((F x).mulVec (nullDir d z)) τ).det ≠ 0 := by
    intro h0
    have hpres' := hpres τ hτT
    have hz : (trFormMatAt (g x)).det = 0 := by
      rw [← hpres', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
      ring
    exact hdetH _ (hball x (lt_trans hx hRρ)).2.2 hz
  have hMinv : ((trFrameMat (F (hitBase c w)))⁻¹).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse (Matrix.mul_nonsing_inv _ hMu)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcol : tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) =
        ((trFrameMat (F (hitBase c w)))⁻¹ * P x ((F x).mulVec (nullDir d z)) τ).col :=
      funext fun l => by rw [hE, Matrix.mulVec_single_one]
    rw [hcol]
    refine Matrix.linearIndependent_cols_of_det_ne_zero ?_
    rw [Matrix.det_mul]
    exact mul_ne_zero hMinv hPx
  · intro l l'
    have hpres' := hpres τ hτT
    rw [hpos] at hpres'
    rw [tractorFrameVec, tractorFrameVec, ← hMH, S_4_2_tractor_frame_core_v1.congr, hinv2, hinv2,
      ← S_4_2_tractor_frame_core_v1.congr, hpres', ← S_4_2_tractor_frame_core_v1.entry]
  · rw [hsum, hI]
    nth_rewrite 1 [← hMI]
    exact hinv _
  · have hMX' : (trFrameMat (F (hitBase c w)))⁻¹.mulVec trX = trX := by
      nth_rewrite 1 [← hMX]
      exact hinv _
    have hMθ' : (trFrameMat (F (hitBase c w)))⁻¹.mulVec (trTheta (canonDir F c w)) =
        trTheta (nullDir c (hitDir w)) := by
      rw [← hMθ]
      exact hinv _
    rw [hsum, hX, hvel, S_4_2_tractor_frame_core_v1.theta_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hMX', hMθ', smul_smul, sub_eq_add_neg, ← neg_smul]

end ProjectiveTwistorEinsteinGerms.Cards
