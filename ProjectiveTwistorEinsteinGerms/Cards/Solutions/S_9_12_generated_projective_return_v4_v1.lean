module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_projective_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_same_refinement_registration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_common_ray_return_at_one_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_same_packet_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_iff_via
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


set_option maxHeartbeats 4200000
set_option maxRecDepth 4000

theorem S_9_12_generated_projective_return_v4_v1
    (entry : T_9_12_generated_projective_entry_v1)
    (recover : T_9_10_relative_family_records_sheaf_counit_v1_projective_v1)
    (move : T_9_12_same_refinement_registration_v1)
    (ret : T_9_12_common_ray_return_at_one_v1)
    (packet : T_9_12_generated_same_packet_quantization_v1)
    (recog : T_5_7_affine_recognition_v1)
    (via : T_2_4_fixed_mark_isometric_iff_via)
    (records : T_4_1_record_fixed_mark_invariant) :
    T_9_12_generated_projective_return_v4 := by
  intro P hP src pick hunit hcounit hret
  unfold HasGeneratedProjectiveReturnV4
  intro _pick k a ha u v B D Ω F N M X φ α c aff I E Sp Φ Ψ H b lift G Assoc
  obtain ⟨hempty,A,d,r,V,L,C,Y,n,ref,U,K,Z,frame,Op,he,hAll⟩ := entry hP src a ha u v
  refine ⟨hempty,A,d,r,V,L,C,Y,n,ref,U,K,Z,frame,Op,?_,hAll⟩
  obtain ⟨_,_,hAN,hd,_,_,_,_,hC,_,hZ,_,_,_,hop⟩ := hAll
  obtain ⟨_,_,_,_,_,hW,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hSpec := tracedRootedSourceOverlapSpec src a ha u v
  have hAmp := (packet a u v B D ha hNorm.1 hTc hSpec).1
  intro V' E' U' C' _ _ _ _ r₀ Δ hΔ
  obtain ⟨W,Tin,htin,htr,hw,ha₀,hΔ₀,hω,hM,hfour,m,α₀,fin,R,hpt,hcore,hK,hparam,hsk,hsep⟩ :=
    he r₀ Δ hΔ
  let _ : Fintype α₀ := fin
  refine ⟨W,Tin,htin,htr,hw,ha₀,hΔ₀,hω,hM,hfour,m,α₀,fin,R,hpt,hcore,hK,hparam,hsk,hsep,?_⟩
  let G₀ := W ×ˢ ball (0 : ℂ) Tin
  let a₀ : GenerationInput k := {a with base := W}
  let O := fun p t => Op (p,t)
  let Λ := fun t : F => t.2 * a.label t.1
  let Cf := fun t : F => opToCalibratedAffine (Op t)
  obtain ⟨P₀,_,_,hsub,_,J,ρ,metric,Cbd,R₀,hJ,hMJ,hcompact,hρ,hprod,hmetric,_,hΛ,
    hrec,hCbd,hR₀,hbound,_,_,_,hcover⟩ :=
    (recover P pick hunit hcounit hret).1 a₀ Tin 1 Δ (fun p t => t * a.label p) O _ R
  have hJG : J ⊆ G₀ := by
    intro s hs
    have hx := hsub (hprod (show (s,(0 : MPt)) ∈ J ×ˢ ball (0 : MPt) ρ from
      ⟨hs,mem_ball_self hρ⟩))
    rw [hsk] at hx
    exact hx.1
  refine ⟨J,ρ,metric,Cbd,R₀,hJ,hMJ,hJG,hcompact,hρ,hmetric,hΛ,hCbd,hR₀,hbound,?_,?_,?_⟩
  · intro s hs
    have hA := hω (hJG hs)
    have hN := hAN hA
    obtain ⟨_,_,_,_,_,_,_,_,_,_,g,hg,hR,hgE⟩ := hC s hA
    obtain ⟨_,_,hcal,_,_,_,_,hα,_,_,hτ,_,_,hhol,_,hcoord,_⟩ := hZ s hA
    obtain ⟨_,_,heq,_⟩ := hop s hA
    obtain ⟨hgZ,hray⟩ := move (C s) (Z s) ref d hd hcal.1.1 hα hτ hhol hcoord g hg
    have hgO : CalibratedAffineRecovers (Cf s) g := by
      change CalibratedAffineRecovers (opToCalibratedAffine (Op s)) _
      rw [heq]
      exact hgZ
    have htp : s.2 ∈ closedBall (0 : ℂ) B.Tc := hAmp (s.2,s.1) ⟨hN.2,hN.1⟩
    obtain ⟨hmark,hplus,hminus⟩ := hray hW hNorm.1 s.1 (hSpec.2.2.1 hN.1) s.2 htp hR hgE
    obtain ⟨_,hf,hfE,hu⟩ := hrec s hs
    have he := hu g hgO
    have hO : IsCalibratedAffineObject (Λ s) (Cf s) := by
      unfold Cf
      rw [heq]
      exact hcal
    have hId := (recog.2.2.1 _ _ _ _ _ hO hO _ _ hf hgO).1 _
      (recog.2.1.1 _ _ _ hO)
    have hpair := records _ _ _ hfE hgE ((via _ _).mpr ⟨_,hId⟩)
    exact ⟨hf,hfE,g,hgO,hR,he,hmark,hpair.1.trans hplus,hpair.2.trans hminus⟩
  · intro p hp t
    have hA := hω (hJG hp)
    have hN := hAN hA
    have hp' : p ∈ pick.domain a ha u v := hN.1
    refine ⟨hp',?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,g,hg,hR,_⟩ := hC t hA
    obtain ⟨_,_,hcal,_,_,_,_,hα,_,_,hτ,_,_,hhol,_,hcoord,_⟩ := hZ t hA
    obtain ⟨_,_,heq,_,_,_,_,_,_,_,_,_,_,_,_,_,had,_⟩ := hop t hA
    have hgZ := (move (C t) (Z t) ref d hd hcal.1.1 hα hτ hhol hcoord g hg).1
    have hgO : CalibratedAffineRecovers (Cf t) g := by
      unfold Cf
      rw [heq]
      exact hgZ
    obtain ⟨_,hf,_,hu⟩ := hrec t hp
    have hO : IsIndependentOperatorObjectV2 (a.label p) (Op t) := by
      change IsIndependentOperatorObjectV2 (1 * a.label p) (Op t) at had
      rwa [one_mul] at had
    have hh := ret src a ha u v (hunit a ha) p hp' (Op t) _ g hO hf (hu g hgO) hR
    simpa only [t,one_mul] using hh
  intro s hs
  obtain ⟨h₀,h₁,h₂,Kep,h₃,h₄,h₅,h₆,h₇,_⟩ := hcover s hs
  exact ⟨h₀,h₁,h₂,Kep,h₃,h₄,h₅,h₆,h₇⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
