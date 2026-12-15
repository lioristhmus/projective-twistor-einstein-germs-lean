module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_image_domains

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

theorem S_4_3_plaque_image_domains_v1 : T_4_3_plaque_image_domains := by
  intro D f k hD H
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hl,hd,hr⟩ := H x hx
    have hpre : ∀ᶠ z in 𝓝 (f x), k z ∈ D :=
      hd.continuousAt.tendsto.eventually (hD.mem_nhds (by rwa [hl]))
    filter_upwards [hpre,hr] with y hy he
    exact ⟨k y,hy,he⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (H x hx).2.1.differentiableWithinAt
  · rintro _ ⟨x,hx,rfl⟩
    rw [(H x hx).1]
    exact ⟨hx,rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
