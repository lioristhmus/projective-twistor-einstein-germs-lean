module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_moving_sky_projective_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_projective_frame
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_4_3_moving_sky_projective_frame_v1 (hA : T_4_3_sky_projective_frame) :
    T_4_3_moving_sky_projective_frame := by
  intro ι O φ α c Q g F r x hs hF hx hs' hd
  obtain ⟨A,hAp⟩ := hA ι O φ α c Q x (g x) hs hs' hd
  have hxR : x ∈ Metric.ball (0 : MPt) r := by
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  obtain ⟨_,hpair,_⟩ := hF.2 x hxR
  have hn : (F x).det ≠ 0 := by
    intro h
    have hdet := congrArg Matrix.det hpair
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,zero_mul,zero_mul] at hdet
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hdet.symm
  have hU : IsUnit (F x).det := isUnit_iff_ne_zero.mpr hn
  let L : MPt ≃ₗ[ℂ] MPt :=
    Matrix.toLin'OfInv (Matrix.mul_nonsing_inv (F x) hU) (Matrix.nonsing_inv_mul (F x) hU)
  let B := A.symm.trans L
  refine ⟨B,?_⟩
  intro a b z i hi v d w hpol hvel
  obtain ⟨s,hs₀,hAr⟩ := hAp a b z i hi v hpol
  obtain ⟨t,ht,hv⟩ := hvel
  have hL : L v = t • nullDir d w := by
    rw [hv,map_smul]
    change t • L (L.symm (nullDir d w)) = t • nullDir d w
    rw [L.apply_symm_apply]
  have hvB := congrArg (fun u => L (A.symm u)) hAr
  change L (A.symm (A v)) = B (s • nullDir (a,b) z) at hvB
  rw [A.symm_apply_apply] at hvB
  refine ⟨s⁻¹*t,mul_ne_zero (inv_ne_zero hs₀) ht,?_⟩
  calc
    B (nullDir (a,b) z) = s⁻¹ • L v := by
      rw [hvB,map_smul,smul_smul,inv_mul_cancel₀ hs₀,one_smul]
    _ = _ := by rw [hL,smul_smul]

end ProjectiveTwistorEinsteinGerms.Cards
