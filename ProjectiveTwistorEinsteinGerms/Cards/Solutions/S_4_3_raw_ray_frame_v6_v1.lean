module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_frame_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_evaluation_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_affine_section_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_connection_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_metric_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_marked_einstein

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1800000 in
theorem S_4_3_raw_ray_frame_v6_v1
    (hev : T_4_3_raw_ray_evaluation_v6)
    (haff : T_4_3_raw_affine_section_v6)
    (hconn : T_4_3_raw_ray_connection_v6)
    (hdata : T_4_3_frame_pointwise_data)
    (hpar : T_4_3_frame_parallel_all)
    (huniq : T_4_3_frame_metric_unique)
    (hein : T_4_3_frame_marked_einstein)
    : T_4_3_raw_ray_frame_v6 := by
  intro ι Λ S hS fr
  obtain ⟨E,u,H,hE⟩ := hev Λ S hS
  have ev := hE.mono fun _ hx =>
    And.intro hx.1 fun a b z i h => And.intro (hx.2 a b z i h).1 (hx.2 a b z i h).2.1
  obtain ⟨ξ,hξ0,hξ⟩ := haff Λ S hS E ev
  obtain ⟨A,hA⟩ := hconn Λ S hS E ev
  have frame : ∀ᶠ x in 𝓝 (0 : MPt), fr E A u ξ H x := by
    filter_upwards [hE,hξ,hA] with x he hx hd
    refine ⟨he.1,hx.1,hd.1,?_⟩
    intro a b z i hi
    obtain ⟨hl,hk,hu,hg⟩ := he.2 a b z i hi
    exact ⟨hl,hk,hu,(hx.2 _).mp rfl a b z i hi,hg,hd.2.1 a b z i hi⟩
  refine ⟨E,A,u,ξ,H,frame,hξ0,?_,?_,?_⟩
  · have d := hdata Λ ι _ _ _ _ _ _ _ _ _ _ _ hS E A u ξ H frame
    have p := hpar Λ ι _ _ _ _ _ _ _ _ _ _ _ hS E A u ξ H frame
    filter_upwards [d,p,hξ,hA] with x dx px hx hd
    obtain ⟨hs,hn,hu,hv,h1,h2,hm,hdif⟩ := dx
    refine ⟨hs,hn,hu,hv,h1,h2,hm,hdif,px,?_⟩
    intro A' u' ξ' H' f
    exact ⟨hd.2.2 _ fun a b z i hi => (f.2.2.2 a b z i hi).2.2.2.2.2,
      (hx.2 _).mpr fun a b z i hi => (f.2.2.2 a b z i hi).2.2.2.1⟩
  · intro E' A' u' ξ' H' ok
    exact huniq Λ ι _ _ _ _ _ _ _ _ _ _ _ hS E E' A A' u ξ u' ξ' H H' frame ok
  · intro reg h0
    exact hein Λ ι _ _ _ _ _ _ _ _ _ _ _ hS E A u ξ H (frame.and reg) h0

end ProjectiveTwistorEinsteinGerms.Cards

end
