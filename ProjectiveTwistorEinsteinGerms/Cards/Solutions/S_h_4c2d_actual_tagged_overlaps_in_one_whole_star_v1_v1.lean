module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_tagged_overlaps_in_one_whole_star_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_whole_closed_star_for_every_incident_label_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

theorem S_h_4c2d_actual_tagged_overlaps_in_one_whole_star_v1_v1
    (hWhole : T_h_4c2d_whole_closed_star_for_every_incident_label_v1) :
    T_h_4c2d_actual_tagged_overlaps_in_one_whole_star_v1 := by
  classical
  intro X I _ _ _ _ K U core r parent hK hU hCover hParent
  let B : (Fin r → I) → Set X := fun i => ⋂ k, core (i k)
  have hClosed (i : Fin r → I) : IsClosed (B i) :=
    isClosed_iInter (fun k => (hU (i k)).2.2)
  have hAt (x : K) (i : Fin r → I) (hx : x.val ∈ B i) :
      IsOpen (parent x i) ∧ x.val ∈ parent x i :=
    hParent x i (mem_iInter.mp hx)
  obtain ⟨n, W, center, hW, hOpen, hStar⟩ := hWhole K B parent hK hClosed hAt
  let V : Fin n × I → Set X := fun a => W a.1 ∩ U a.2
  refine ⟨n, W, center, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hW hz)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hz)
    exact mem_iUnion.mpr ⟨(b,i), hb, hi⟩
  · intro a
    exact (hOpen a.1).inter (hU a.2).1
  · intro a t y hy ht
    change y ∈ V a at hy
    change ∀ k, y ∈ V (t k) at ht
    let tags : Fin r → I := fun k => (t k).2
    have hTile (b : Fin n × I) (hb : y ∈ V b) :
        closure (V b) ⊆ h4ClosedStar W a.1 := by
      have hSub : closure (V b) ⊆ closure (W b.1) :=
        closure_mono (fun _ hx => hx.1)
      have hInter : (closure (W a.1) ∩ closure (W b.1)).Nonempty :=
        ⟨y, subset_closure hy.1, subset_closure hb.1⟩
      intro z hz
      apply mem_iUnion.mpr
      refine ⟨b.1, ?_⟩
      simpa only [ite_eq_left hInter] using hSub hz
    have hB : y ∈ B tags :=
      mem_iInter.mpr (fun k => (hU (tags k)).2.1 (ht k).2)
    obtain ⟨hc, hp⟩ :=
      hStar a.1 tags ⟨y, hTile a hy (subset_closure hy), hB⟩
    exact ⟨mem_iInter.mp hc, (hTile a hy).trans hp, fun k => (hTile (t k) (ht k)).trans hp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
