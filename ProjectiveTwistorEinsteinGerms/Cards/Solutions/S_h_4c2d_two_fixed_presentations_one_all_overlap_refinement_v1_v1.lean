module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_same_two_presentations_buffered_pair_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_tagged_overlaps_in_one_whole_star_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

theorem S_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1_v1
    (hSmall : T_h_4c2d_same_two_presentations_buffered_pair_cover_v1)
    (hTagged : T_h_4c2d_actual_tagged_overlaps_in_one_whole_star_v1) :
    T_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1 := by
  classical
  intro X A B _ _ _ _ _ K S T r parent hK hS hT hKS hKT hParent
  obtain ⟨S', T', _, _, hEq, hCap, _⟩ := hSmall K S T hK hS hT hKS hKT
  let U : A × B → Set X := fun a => S' a.1 ∩ T' a.2
  have hCover : K ⊆ ⋃ a, U a := by
    intro z hz
    have hh : z ∈ K ∩ (⋃ a, U a) := by
      rw [show K ∩ (⋃ a, U a) = K from hEq]
      exact hz
    exact hh.2
  have hU (a : A × B) : IsOpen (U a) ∧ U a ⊆ closure (U a) ∧ IsClosed (closure (U a)) :=
    ⟨(hCap a).1, subset_closure, isClosed_closure⟩
  have hCapSub (a : A × B) : closure (U a) ⊆ S a.1 ∩ T a.2 := (hCap a).2.2
  have hNew (z : K) (i : Fin r → A × B) (hi : ∀ k, z.val ∈ closure (U (i k))) :
      IsOpen (parent z i) ∧ z.val ∈ parent z i :=
    hParent z i (fun k => hCapSub (i k) (hi k))
  obtain ⟨n,W,c, hc, hVo, hBoth⟩ := hTagged K U (fun i => closure (U i)) r parent hK hU hCover hNew
  let V : Fin n × (A × B) → Set X := fun a => W a.1 ∩ U a.2
  refine ⟨n,V,c,hc,?_,?_⟩
  · intro a
    have hSub : closure (V a) ⊆ closure (U a.2) := closure_mono (fun _ hz => hz.2)
    exact ⟨hVo a, hSub.trans (hCapSub a.2)⟩
  · intro a t y hy ht
    obtain ⟨ha, hb, hd⟩ := hBoth a t y hy ht
    exact ⟨fun k => hCapSub (t k).2 (ha k), hb, hd⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
