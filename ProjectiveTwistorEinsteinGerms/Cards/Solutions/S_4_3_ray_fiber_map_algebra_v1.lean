module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_fiber_map_algebra

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_ray_fiber_map_algebra_v1 : T_4_3_ray_fiber_map_algebra := by
  constructor
  · intro A H H' I Y T I' Y' T' h
    obtain ⟨hH,hdet,hI,⟨s,hs,hT⟩,⟨t,hY⟩⟩ := h
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hleft (v : Fin 6 → ℂ) : (A⁻¹).mulVec (A.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hu,Matrix.one_mulVec]
    have hT' : (A⁻¹).mulVec T' = s⁻¹ • T := by
      have hh := hleft T
      rw [hT,Matrix.mulVec_smul] at hh
      rw [← hh,smul_smul,inv_mul_cancel₀ hs,one_smul]
    refine ⟨?_,isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det hu),?_,⟨s⁻¹,inv_ne_zero hs,hT'⟩,?_⟩
    · calc
        (A⁻¹).transpose * H * A⁻¹ =
            (A⁻¹).transpose * (A.transpose * H' * A) * A⁻¹ := by rw [hH]
        _ = (A * A⁻¹).transpose * H' * (A * A⁻¹) := by
          rw [Matrix.transpose_mul]
          simp only [mul_assoc]
        _ = H' := by rw [Matrix.mul_nonsing_inv A hu,Matrix.transpose_one,one_mul,mul_one]
    · rw [← hI,hleft]
    · have hh := hleft Y
      rw [hY,Matrix.mulVec_add,Matrix.mulVec_smul,hT',smul_smul] at hh
      refine ⟨-(t * s⁻¹),?_⟩
      rw [← hh,add_assoc,← add_smul,add_neg_cancel,zero_smul,add_zero]
  · intro A B H H' H'' I Y T I' Y' T' I'' Y'' T'' hA hB
    obtain ⟨hAH,hAd,hAI,⟨s,hs,hAT⟩,⟨t,hAY⟩⟩ := hA
    obtain ⟨hBH,hBd,hBI,⟨s',hs',hBT⟩,⟨t',hBY⟩⟩ := hB
    refine ⟨?_,?_,?_,⟨s * s',mul_ne_zero hs hs',?_⟩,⟨t' + t * s',?_⟩⟩
    · calc
        (B * A).transpose * H'' * (B * A) = A.transpose * (B.transpose * H'' * B) * A := by
          rw [Matrix.transpose_mul]
          simp only [mul_assoc]
        _ = H := by rw [hBH,hAH]
    · rw [Matrix.det_mul]
      exact mul_ne_zero hBd hAd
    · rw [← Matrix.mulVec_mulVec,hAI,hBI]
    · rw [← Matrix.mulVec_mulVec,hAT,Matrix.mulVec_smul,hBT,smul_smul]
    · rw [← Matrix.mulVec_mulVec,hAY,Matrix.mulVec_add,Matrix.mulVec_smul,hBY,hBT,smul_smul,
        add_assoc,← add_smul]

end ProjectiveTwistorEinsteinGerms.Cards
