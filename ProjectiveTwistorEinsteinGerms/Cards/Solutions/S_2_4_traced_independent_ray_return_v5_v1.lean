module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_traced_independent_ray_return_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_independent_ray_family_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_traced_normalized_ray_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_rooted_comparison_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

private theorem v5return_prop61AnalyticWitness
    (hProp61 : T_6_1_cartan_family_uniform_geometry_v1)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (Tb Tin : ℝ) (hTb : 1 < Tb) (hTbTin : Tb < Tin) (ha : IsGenerationInput a) :
    ∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, W, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _,
    _, _, _, _,
    hWTb, hWTin, hW, hWt, _, _, hGeo, hPar, _⟩ :=
    hProp61 Tb Tin hTb hTbTin P k a ha
  exact ⟨W, hTb, hTbTin, hWTb, hWTin, hW, hWt, hGeo, hPar⟩

/-- Keep the input obtained from physical reconstruction. At each request
the traced selection fixes one normalization. The two actual recovered
records then give the comparison on a finite cover of the retained set. -/
theorem S_2_4_traced_independent_ray_return_v5_v1
    (hReturn : T_2_4_independent_ray_family_return_v4)
    (hProp61 : T_6_1_cartan_family_uniform_geometry_v1)
    (hNorm : T_6_2_traced_normalized_ray_family_v5)
    (hAtOne : T_2_4_generated_ray_at_one_bridge_v1)
    (hCompact : T_8_1_rooted_comparison_parents_v5) :
    T_2_4_traced_independent_ray_return_v5 := by
  intro P src k ι _ Ω L S hS K hK hne hsub
  obtain ⟨a,g,r,C,R,ha,hbound,heK,heL,hcl,hcomp,hr,hC,hR,hg,hmetric,hrec,hjoint,hphysical⟩ :=
    hReturn S hS K hK hne hsub
  refine ⟨a,g,r,C,R,ha,hbound,heK,heL,hcl,hcomp,hr,hC,hR,hg,hmetric,hrec,hjoint,hphysical,?_,?_⟩
  · obtain ⟨W,hw⟩ := v5return_prop61AnalyticWitness hProp61 P a 3 4
      (by norm_num) (by norm_num) ha
    exact ⟨⟨2,3,4,by norm_num,by norm_num,by norm_num,W,hw⟩⟩
  intro req B T
  have hspec : SameRootedClockSkyAnalyticSpec (tracedRootedSourceRun src a ha).2 req B :=
    tracedRootedSourceNormalizationSpec src a ha req
  obtain ⟨_,_,_,_,_,hw,_,_,hu,_,_,_⟩ := hspec
  have hB : IsLaunchAnalyticNormalization P a req.W B := hu.1
  have hret : K ⊆ B.nearby := heK ▸ hB.1.2.1
  have hnb : B.nearby ⊆ a.base := hB.1.2.2
  have hbase : a.base ⊆ Ω := subset_closure.trans hcl
  have hlabel : AnalyticOnNhd ℂ a.label a.base := by
    rw [heL]; exact fun p hp => hS.2.1 _ (hbase hp)
  obtain ⟨ht,hform⟩ := hNorm (B := B) ha.1 hlabel req.witness hB
    (tracedRootedSourceClock src a ha req)
  rw [heL] at ht
  have hT : IsIndependentRayFamilyV4 B.nearby L T := ht
  have hmatch : ∀ q ∈ B.nearby, IsGeneratedRayAtOne a req.W B q ∧
      ∃ g', RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) g' ∧
        germPlusRecord (L q) (g q) = germPlusRecord (L q) g' ∧
        germMinusRecord (L q) (g q) = germMinusRecord (L q) g' := by
    intro q hq
    have h := hAtOne.1 P k a req.W B ha hw hB q hq
    obtain ⟨_,hgs,_,hp,hm,_⟩ := hrec q (hnb hq)
    obtain ⟨g',hgt,_,_,_,_,_,_,_,hp',hm',_⟩ := h.2.2.2
    rw [heL] at hp' hm'
    exact ⟨h,g',hgs,hgt,hp.symm.trans hp'.symm,hm.symm.trans hm'.symm⟩
  refine ⟨hret,hnb,hT,hform,hmatch,?_⟩
  intro hα
  have hΩ := hnb.trans hbase
  have hS' : IsIndependentRayFamilyV4 B.nearby L S :=
    ⟨hT.1,hT.2.1,fun p hp => hS.2.2.1 p (hΩ hp),fun p hp => hS.2.2.2 p (hΩ hp)⟩
  have hc := hCompact S T hS' hT hα hform (by
    intro q hq
    obtain ⟨g',h⟩ := (hmatch q hq).2
    exact Or.inr ⟨g q,g',h⟩)
  intro patch Z hZ
  exact hc K Z hK hret hZ

end ProjectiveTwistorEinsteinGerms.Cards
