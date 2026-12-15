module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_contact_scalars
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_contact_change_target_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_contact_multiplier_holomorphic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

theorem S_4_3_ray_contact_scalars_v1 (hchange : T_4_3_contact_change_target_chart)
    (hscale : T_4_3_contact_multiplier_holomorphic) : T_4_3_ray_contact_scalars := by
  intro ι κ U O φ α c U' O' φ' α' c' V f ha hc ha' hc' hV hmap H i j D h
  have reg (y : Fin 5 → ℂ) (hy : y ∈ D) :
      IsAtlasHolAt O' φ' (fun x => f (i,x)) y j := by
    obtain ⟨k,hn,hd⟩ := hmap.2 (i,y) hy.1
    obtain ⟨t,ht,hm⟩ := H i y k hy.1 hn.self_of_nhds
    let h₀ := fun x => atlasCoord φ' (f (i,x)) k
    have he : ∀ᶠ x in 𝓝 y, AtlasSame O' φ' (f (i,x)) (k,h₀ x) :=
      hn.mono fun _ hx => ⟨hx,rfl⟩
    exact (hchange κ U' O' φ' α' c' ha' hc' (fun x => f (i,x)) h₀ y k (α i y) t
      hd he ht hm j hy.2).1
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have nearby : ∀ᶠ z in 𝓝 y, z ∈ V i := (hV i).1.mem_nhds hy.1
    exact nearby.and (reg y hy).1
  refine ⟨ho,hscale D h (α i) (α' j) ho (fun y hy => (reg y hy).2.differentiableWithinAt) ?_⟩
  intro y hy
  have hu := (hV i).2 hy.1
  have hu' := (ha'.2.1 j (f (i,y)).1).2 (ha'.2.2.2.2.1 (f (i,y)).1 j hy.2)
  exact ⟨(hc.2.1 i).differentiableAt ((ha.1 i).mem_nhds hu),
    (hc'.2.1 j).differentiableAt ((ha'.1 j).mem_nhds hu'),hc.2.2.1 i y hu,H i y j hy.1 hy.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
