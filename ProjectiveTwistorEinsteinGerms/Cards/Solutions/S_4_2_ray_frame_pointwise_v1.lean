module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_pointwise
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The normalized coordinate has norm `≤ 1`. -/
theorem S_4_2_ray_frame_pointwise_v1.normal_le (a : Bool) (ζ : ℂ) :
    ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- `H(M u, M v) = (Mᵀ H M)(u, v)`. -/
theorem S_4_2_ray_frame_pointwise_v1.form_mulVec (H M : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) :
    bundleForm H (M.mulVec u) (M.mulVec v) = bundleForm (M.transpose * H * M) u v := by
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u M.transpose,
    Matrix.vecMul_transpose]

/-- `Σ_k a_k (M V_k) = M (Σ_k a_k V_k)`. -/
theorem S_4_2_ray_frame_pointwise_v1.sum_mulVec (M : Matrix (Fin 6) (Fin 6) ℂ)
    (a : Fin 6 → ℂ) (V : Fin 6 → Fin 6 → ℂ) :
    ∑ k, a k • M.mulVec (V k) = M.mulVec (∑ k, a k • V k) := by
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

/-- The frame in the sky chart `c₀` is the one of `T_4_2_tractor_frame_core` (the sky branch is a
hit with `‖ζ₀‖ ≤ 1`); the transition `G` to the chart `i` preserves the constant form, `I` and the
affine line, and is invertible. -/
theorem S_4_2_ray_frame_pointwise_v1 (hFC : T_4_2_tractor_frame_core)
    (hTB : T_4_2_tractor_bundle_core) (hCD : T_4_2_tractor_const_data)
    (hBr : T_4_2_sky_branch) : T_4_2_ray_frame_pointwise := by
  unfold T_4_2_ray_frame_pointwise
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx a b z i hi
  obtain ⟨-, hQF, hIs, hAff, -, -, -⟩ :=
    hTB Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ
  have h1 : ‖(skyCoord a b z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_ray_frame_pointwise_v1.normal_le a z.1) (by norm_num)
  have h2 : ‖(skyCoord a b z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_ray_frame_pointwise_v1.normal_le b z.2) (by norm_num)
  obtain ⟨hw, -, hhit⟩ :=
    ((hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm).1 x (skyChart a b z) (skyCoord a b z)
      hx h1 h2).1
  have hxR : ‖x‖ < R := by linarith
  obtain ⟨hLI, hgram, hIsum, hXsum⟩ := hFC Λ g F γ P ρ₀ R K T Tm hD hP hTm x (skyChart a b z)
    (skyChart a b z) (skyCoord a b z)
    (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1
    (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1
    (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.2 hxR (by linarith)
    (by linarith) (lt_of_lt_of_le hw.1 hrR) hhit
  have hdetη : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  have hdetH : (trFormMatAt metric).det ≠ 0 := hCD.2.2.2.2.1 metric hdetη
  have hGHG : (tractorTransition F γ P Tm e φ (e.symm (skyChart a b z)) i
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1).transpose *
      trFormMatAt metric * tractorTransition F γ P Tm e φ (e.symm (skyChart a b z)) i
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 = trFormMatAt metric :=
    hQF.2.2 _ _ _ hi
  have hdetG : (tractorTransition F γ P Tm e φ (e.symm (skyChart a b z)) i
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hGHG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at h
    simp only [zero_mul, mul_zero] at h
    exact hdetH h.symm
  have hφU := (hφ _ _ _ hi).1
  refine ⟨?_, ?_, ?_, fun k l => ?_⟩
  · have hker : LinearMap.ker (Matrix.mulVecLin (tractorTransition F γ P Tm e φ
        (e.symm (skyChart a b z)) i (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1))
        = ⊥ :=
      Matrix.ker_mulVecLin_eq_bot_iff.mpr fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hdetG hv
    exact hLI.map' _ hker
  · simp only [skyFrame]
    rw [S_4_2_ray_frame_pointwise_v1.sum_mulVec, hIsum]
    exact hIs.2 _ _ _ hi hi.1 hφU
  · obtain ⟨a', c', -, hGT, hGY⟩ := hAff.2.2 (e.symm (skyChart a b z)) i
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 hi
    refine ⟨a' + (-((skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.2 *
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1)) * c', ?_⟩
    have hc : atlasCoord φ (skyFamily F γ Tm r e x a b z) i = φ (e.symm (skyChart a b z)) i
        (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 := rfl
    simp only [skyFrame]
    rw [hc, S_4_2_ray_frame_pointwise_v1.sum_mulVec, hXsum, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    have hT : trTheta (nullDir (skyChart a b z)
        (hitDir (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1)) =
        tractorT e (e.symm (skyChart a b z))
          (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 := by
      simp only [tractorT, Equiv.apply_symm_apply]
    rw [hT, hGT]
    have hY : trX = tractorY (e.symm (skyChart a b z))
        (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 := rfl
    rw [hY, hGY, smul_smul, add_smul, add_assoc]
  · simp only [skyFrame]
    rw [S_4_2_ray_frame_pointwise_v1.form_mulVec]
    show trFormMatAt (g x) k l = bundleForm ((tractorTransition F γ P Tm e φ
      (e.symm (skyChart a b z)) i (skyBranch F γ Tm r x (skyChart a b z)
        (skyCoord a b z)).1).transpose * trFormMatAt metric * tractorTransition F γ P Tm e φ
      (e.symm (skyChart a b z)) i (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1)
      _ _
    rw [hGHG]
    exact (hgram k l).symm

end ProjectiveTwistorEinsteinGerms.Cards
