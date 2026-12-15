module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_analytic_representative_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_covered_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

private theorem atOriginV4 {ι : Type} {L : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 L O) : H3OriginAlgebraV4 L O := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,_⟩ := h
  obtain ⟨W,hW,_,hw,_⟩ := n
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,hw 0 (mem_of_mem_nhds hW),
    Filter.mem_of_superset hW fun x hx => (hw x hx).2.1⟩

private theorem originOfSingleV4 {ι : Type} {O : IndependentOperatorTuple ι}
    (ha : IsH3PointAlgebroidV4 0 O) (hm : OpIsLocallyStandardModuleAtV2 O 0)
    (Lam : ℂ) (lift : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ)
    (hc : IsCalibratedAffineObject Lam (opToCalibratedAffine { O with tau := lift })) :
    H3OriginAlgebraV4 Lam { O with tau := lift } := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,_,W,hW,_,hw,_⟩ := ha
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,hc,hm,
    Filter.mem_of_superset hW fun x hx => hw x hx⟩

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 4000 in
theorem S_h_3_origin_analytic_representative_v4_v1
    (cover : T_h_3_origin_covered_comparison_v4)
    (atlas : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (sky : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (recognize : T_5_7_affine_recognition_v1)
    (equiv : T_5_7_calibrated_affine_equivalence_v1)
    (records : T_2_4_generated_ray_at_one_bridge_v1)
    (recov : T_9_10_relative_family_records_sheaf_counit_v1_projective_v1)
    (uniq : T_4_1_marked_isometry_uniqueness) : T_h_3_origin_analytic_representative_v4 := by
  intro P src hP pick hunit hCounit hr H ι O₀ ha0 hm Lam lift O1 C hc
  have hO1 : H3OriginAlgebraV4 Lam O1 := originOfSingleV4 ha0 hm Lam lift hc
  obtain ⟨g₀,_,_,_,_,_,_,_,_,hC,_,hE,_⟩ := equiv.1.2.1 Lam ι C hc
  obtain ⟨δ,ρ,hi,_⟩ := hP.2.2.2.1 Lam g₀ hE
  let a := singleGenerationInput Lam (germInput Lam g₀ δ ρ)
  let ha := sameRootedSingleInput Lam (germInput Lam g₀ δ ρ) hi
  have h0 : (0 : GenerationParam 0) ∈ a.retained := Set.mem_singleton _
  obtain ⟨hplus,hminus⟩ := records.2 Lam g₀ hE δ ρ hi
  obtain ⟨u,v,hp,_⟩ := (recov P pick hunit hCounit hr).2.2.1 Lam (germInput Lam g₀ δ ρ) hi
  obtain ⟨empty,_,_,_,_,_,_,_,N,_,_,_,_,_,Op,hD,_⟩ := H a ha u v
  obtain ⟨Δ,hΔ⟩ := empty 2 (by norm_num)
  obtain ⟨W,Tin,htin,_,_,ha₀,hΔ₀,_,hM,_,m,γ,fin,G,_,_,_,_,_,hsep,J,r,metric,_,_,
    hJ,hMJ,hJG,_,hρ,hmetric,_,_,_,_,hfib,hone,hall⟩ := hD 2 Δ hΔ
  let _ : Fintype γ := fin
  let e := fun z : ℂ => ((0 : GenerationParam 0),z)
  have hMJ' : closedBall (0 : ℂ) 1 ⊆ e ⁻¹' J := fun _ hz => hMJ ⟨h0,hz⟩
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hw0 := (hM (show e 1 ∈ a.retained ×ˢ closedBall (0 : ℂ) 1 from ⟨h0,h1⟩)).1
  obtain ⟨_,hreturn,_,hup,hmn⟩ := hone 0 (hMJ' h1)
  refine ⟨g₀,δ,ρ,hC,hE,ha,u,v,hp,W,Tin,N,m,γ,fin,Δ,(fun p z => Op (p,z)),
    htin,hw0,ha₀,hΔ₀,G,hsep,e ⁻¹' J,r,(fun z x => metric (e z,x)),
    hJ.preimage (continuous_const.prodMk continuous_id),hMJ',fun _ hz => (hJG hz).2,hρ,?_,?_,?_,?_⟩
  · intro i j x hx
    have hemi : AnalyticAt ℂ (fun y : ℂ × MPt => (e y.1,y.2)) x :=
      ((analyticAt_const (v := (0 : GenerationParam 0))).prod analyticAt_fst).prod analyticAt_snd
    have hg := (hmetric i j (e x.1,x.2) ⟨hx.1,hx.2⟩).comp (f := fun y : ℂ × MPt => (e y.1,y.2)) hemi
    exact hg
  · intro z hz
    let g : MetricField := fun x => metric (e z,x)
    obtain ⟨ht,hO,_⟩ := hall (e z) ⟨h0,hz⟩
    obtain ⟨hg,hgE,_,_,_,_,_,hu,hv⟩ := hfib (e z) (hMJ' hz)
    change germPlusRecord (z * Lam) g = fun l => z • generationPlus (germInput Lam g₀ δ ρ) l at hu
    change germMinusRecord (z * Lam) g = fun l => z • generationMinus (germInput Lam g₀ δ ρ) l at hv
    rw [hplus] at hu
    rw [hminus] at hv
    exact ⟨ht,hO,hg,hgE,hu,hv⟩
  · exact hreturn
  · let O2 := Op (e 1)
    let D := opToCalibratedAffine O2
    let g₁ : MetricField := fun x => metric (e 1,x)
    obtain ⟨_,hO,_,R,hR,_⟩ := hall (e 1) ⟨h0,h1⟩
    change IsIndependentOperatorObjectV2 (1 * Lam) O2 at hO
    rw [one_mul] at hO
    obtain ⟨hDg,he,_,_,_,_,_,_,_⟩ := hfib (e 1) (hMJ' h1)
    change IsMarkedEinsteinGerm (1 * Lam) g₁ at he
    rw [one_mul] at he
    change germPlusRecord (1 * Lam) g₁ = generationPlus (germInput Lam g₀ δ ρ) at hup
    change germMinusRecord (1 * Lam) g₁ = generationMinus (germInput Lam g₀ δ ρ) at hmn
    rw [one_mul,hplus] at hup
    rw [one_mul,hminus] at hmn
    obtain ⟨F,hF⟩ := uniq Lam g₀ g₁ hE he hup.symm hmn.symm
    have hD₀ : IsCalibratedAffineObject Lam D := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨h,hh,_⟩ := (recognize.2.2.1 Lam ι (Fin N) C D hc hD₀ g₀ g₁ hC hDg).2.1 F hF
    obtain ⟨g,hg,hInv,gInv,_⟩ := recognize.2.1.2.2 Lam ι (Fin N) C D hc hD₀ h hh
    obtain ⟨Ct,hiT,_,_,hFlat,_,_,_,hSmall⟩ :=
      atlas (id : Fin N → Fin N) (fun _ => (0 : MPt)) R.atlas rfl hO (sky.1 O2 hO).self_of_nhds
        R.standard R.rootAnalytic R.canonical R.canonicalBase
        (fun i q _ => R.cover (O2.modPatch i).1 (O2.modPatch i).2 (q 0,q 1))
    have hT : h4RootSliceStandardAtV1 Ct := fun p => hSmall p.1 p.2 0
    have hMarkT : Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 := by
      rw [hFlat 0]
      exact R.reference
    refine ⟨h,g,R,hR,hh,hg,hInv,gInv,Ct,hT,hFlat,hiT,hMarkT,?_⟩
    intro α _ rs Cs hCs hr0 hMark
    exact cover Lam ι (Fin N) α (Fin N × γ) O1 O2 1 (fun _ => 1) id id h g hO1
      (atOriginV4 hO) zero_lt_one rfl rfl rfl (hasFDerivAt_id (𝕜 := ℂ) (0 : Point))
      hh hg hInv gInv Cs Ct hCs hT hr0 (fun j _ hq => ⟨⟨j,rfl⟩,hq⟩) hMark hMarkT

end ProjectiveTwistorEinsteinGerms.Cards
end
