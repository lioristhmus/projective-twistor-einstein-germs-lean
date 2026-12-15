module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_initial_at_every_parameter_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_relative_homogeneous_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_shared_normalized_three_edges_v2_point_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter Topology

theorem S_h_3_prescribed_initial_at_every_parameter_v6_v1
    (coord : T_h_3_prescribed_relative_homogeneous_origin_v6)
    (transp : T_h_3_fixed_shared_normalized_three_edges_v2_point_v4) :
    T_h_3_prescribed_initial_at_every_parameter_v6 := by
  intro B ι _ _ _ s Q hg Ω L S A τ c lift hop hz hΩ hS hA hshift J O hc
  constructor
  · intro b hb
    obtain ⟨h₀,hτ,hc₀⟩ := hA b hb
    have hQ := (hS b hb).2.2.2.2.2
    have he : h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central := by
      simp only [J,h4ReindexPointV1,H3InitialSimpleV4.along,H3InitialSimpleV4.central,
        Function.comp_def,hQ,hτ,hc₀]
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,hM,_⟩ := h₀
    have hm : OpIsLocallyStandardModuleAtV2 (O b) 0 := by
      change OpIsLocallyStandardModuleAtV2 (h4ReindexPointV1 (J b) (fun _ => 0)) 0
      rw [he]
      exact hM
    have horig : H3OriginAlgebraV4 (L b) (O b) := by
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,h12,hc b hb,hm,?_⟩
      · exact ⟨univ, univ_mem, isOpen_univ, fun x _ a d z => h9 (Q (b,x) a d z)⟩
      · exact Eventually.of_forall fun _ _ _ _ => Iff.rfl
    refine ⟨he,hm,horig,?_⟩
    intro hr
    have halg : IsH3PointAlgebroidV4 (L b) (O b) := by
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,h12,(hc b hb).1,hr⟩
      exact ⟨univ, univ_mem, isOpen_univ, fun x _ a d z => h9 (Q (b,x) a d z)⟩
    obtain ⟨W,hW,_,h⟩ := transp (O b) halg
    exact ⟨halg,h 0 (mem_of_mem_nhds hW) hm⟩
  · refine coord s Q hg Ω L O hop hz hΩ ?_ hc hshift
    intro b hb
    obtain ⟨a,c,d,e,f,_⟩ := hS b hb
    exact ⟨a,c,d,e,f,rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
