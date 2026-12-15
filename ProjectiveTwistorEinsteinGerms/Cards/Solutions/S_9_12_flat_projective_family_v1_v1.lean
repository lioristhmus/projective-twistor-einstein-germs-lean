module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_flat_projective_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_trans

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

theorem S_9_12_flat_projective_family_v1_v1
    (recov : T_9_10_relative_family_records_sheaf_counit_v1_projective_v1)
    (uniq : T_4_1_marked_isometry_uniqueness)
    (trans : T_2_4_fixed_mark_isometric_trans) : T_9_12_flat_projective_family_v1 := by
  intro P src pick hunit hc hr H
  obtain ⟨δ,ρ,hi,hzero,u,v,hp,_,_,g₀,hg₀,hE,_,hm,hp₀,hflat,_⟩ :=
    (recov P pick hunit hc hr).2.2.2.2
  let a := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ)
  let ha := sameRootedSingleInput 0 (germInput 0 flatMetricField δ ρ) hi
  have h0 : (0 : GenerationParam 0) ∈ a.retained := Set.mem_singleton _
  obtain ⟨_,_,_,_,_,_,_,hW⟩ := hunit a ha
  obtain ⟨_,_,_,_,_,_,_,_,hw⟩ := hW u
  obtain ⟨_,_,_,_,_,_,_,_,hpt⟩ := hw v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hread⟩ := hpt 0 hp
  obtain ⟨hplus,hminus,_⟩ := hread g₀ hg₀
  change germPlusRecord 0 g₀ = _ at hplus
  change germMinusRecord 0 g₀ = _ at hminus
  obtain ⟨empty,_,_,_,_,_,_,_,n,_,_,_,_,_,Op,hD,_⟩ := H a ha u v
  obtain ⟨Δ,hΔ⟩ := empty 2 (by norm_num)
  obtain ⟨W,Tin,htin,_,_,ha₀,hΔ₀,_,hM,_,m,α,fin,G,_,_,_,_,_,hsep,J,r,metric,_,_,
    hJ,hMJ,hJG,_,hρ,hmetric,_,_,_,_,hfib,hone,hall⟩ := hD 2 Δ hΔ
  let _ : Fintype α := fin
  let e := fun z : ℂ => ((0 : GenerationParam 0),z)
  have hMJ' : closedBall (0 : ℂ) 1 ⊆ e ⁻¹' J := fun _ hz => hMJ ⟨h0,hz⟩
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hw0 := (hM (show e 1 ∈ a.retained ×ˢ closedBall (0 : ℂ) 1 from ⟨h0,h1⟩)).1
  refine ⟨δ,ρ,hzero,ha,u,v,hp,W,Tin,n,m,α,fin,Δ,(fun p z => Op (p,z)),
    htin,hw0,ha₀,hΔ₀,G,hsep,e ⁻¹' J,r,(fun z x => metric (e z,x)),
    hJ.preimage (continuous_const.prodMk continuous_id),hMJ',fun _ hz => (hJG hz).2,hρ,?_,?_,?_⟩
  · intro i j x hx
    have hemi : AnalyticAt ℂ (fun y : ℂ × MPt => (e y.1,y.2)) x :=
      ((analyticAt_const (v := (0 : GenerationParam 0))).prod analyticAt_fst).prod analyticAt_snd
    have hg := (hmetric i j (e x.1,x.2) ⟨hx.1,hx.2⟩).comp (f := fun y : ℂ × MPt => (e y.1,y.2)) hemi
    exact hg
  · intro z hz
    let g : MetricField := fun x => metric (e z,x)
    obtain ⟨ht,hO,_⟩ := hall (e z) ⟨h0,hz⟩
    obtain ⟨hg,hgE,_,_,_,_,_,hu,hv⟩ := hfib (e z) (hMJ' hz)
    change IsIndependentOperatorObjectV2 (z * 0) _ at hO
    change IsMarkedEinsteinGerm (z * 0) g at hgE
    change germPlusRecord (z * 0) g = fun l => z • generationPlus (a.input 0) l at hu
    change germMinusRecord (z * 0) g = fun l => z • generationMinus (a.input 0) l at hv
    rw [mul_zero] at hO hgE hu hv
    refine ⟨ht,hO,hg,hgE,trans.1 g g₀ _ (uniq 0 g g₀ hgE hE ?_ ?_) hflat⟩
    · funext l
      rw [hu]
      change z • generationPlus (a.input 0) l = germPlusRecord 0 g₀ l
      rw [← hplus,hp₀ l,smul_zero]
    · funext l
      rw [hv]
      change z • generationMinus (a.input 0) l = germMinusRecord 0 g₀ l
      rw [← hminus,hm l,smul_zero]
  · obtain ⟨_,hb,_⟩ := hone 0 (hMJ' h1)
    exact hb

end ProjectiveTwistorEinsteinGerms.Cards
end
