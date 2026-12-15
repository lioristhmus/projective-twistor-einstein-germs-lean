module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_classifier_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_single_sky_module_extension_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_support_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_shared_normalized_three_edges_v2_point_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology

theorem S_h_3_single_sky_module_extension_v4_v1
    (hC : T_h_3_relative_classifier_v4)
    (hR : T_h_3_relative_support_v4)
    (hE : T_h_3_fixed_shared_normalized_three_edges_v2_point_v4) :
    T_h_3_single_sky_module_extension_v4 := by
  intro B ι _ _ _ s A hA
  obtain ⟨Q,hg⟩ := hR B ι s
  change HasH3RelativeGeometryV4 s Q at hg
  refine ⟨Q,hg,?_,?_⟩
  · intro R _ _ ρ F
    have geo := hg.2.2.1
    refine hC s Q hg.1 geo.self_of_nhds.2.1 (geo.mono fun _ h => h.2.1.1) ?_
      hg.2.2.2.1 ρ F
    intro a b z i hi
    rw [← hg.1] at hi
    exact (geo.self_of_nhds.2.2.2 a b z i hi).1
  intro τ b hτ hb
  let O := A.along (fun x => Q (0,x)) τ b
  change H3RootDataV4 O → _
  intro hr
  have hQ : Q (0,0) = s.central.sky := hg.1
  have he : h4ReindexPointV1 O (fun _ => 0) = A.central := by
    simp only [O,h4ReindexPointV1,H3InitialSimpleV4.along,H3InitialSimpleV4.central,
      Function.comp_def,hQ,hτ,hb]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,hM,_⟩ := hA
  have hm : OpIsLocallyStandardModuleAtV2 O 0 := by
    change OpIsLocallyStandardModuleAtV2 (h4ReindexPointV1 O (fun _ => 0)) 0
    rw [he]
    exact hM
  refine ⟨he,hm,?_⟩
  have ho : IsH3PointAlgebroidV4 0 O := by
    refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,h12,hg.2.1.self_of_nhds,hr⟩
    exact ⟨Set.univ, Filter.univ_mem, isOpen_univ, fun x _ a c z => h9 (Q (0,x) a c z)⟩
  refine ⟨ho,?_⟩
  obtain ⟨W,hW,_,h⟩ := hE O ho
  exact h 0 (mem_of_mem_nhds hW) hm

end ProjectiveTwistorEinsteinGerms.Cards
end
