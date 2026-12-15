module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_local_representative

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology TensorProduct

set_option maxHeartbeats 40000 in
theorem S_d_1_artin_analytic_local_representative_v1 :
    T_d_1_artin_analytic_local_representative := by
  intro X E ι A _ _ _ _ _ H x p
  let Representable (a : H.ArtinStalk A x) : Prop :=
    ∃ (U : Set X) (_ : IsOpen U) (hxU : x ∈ U) (v : H.ArtinRepresentatives A U),
      H.artinRepresentativeGerm A ⟨x, hxU⟩ v = a
  have hrep : Representable p := by
    refine p.inductionOn (fun a q => ?_) (fun a b ha hb => ?_)
    · obtain ⟨f, hf, rfl⟩ := H.germ_exists_rep q
      obtain ⟨U, hU, hUopen, hxU⟩ := eventually_nhds_iff.mp (H.analyticAt_eventually hf)
      let fU : H.Representatives U := ⟨f, hU⟩
      refine ⟨U, hUopen, hxU, a ⊗ₜ[ℂ] fU, ?_⟩
      rw [D1AnalyticAtlas.artinRepresentativeGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl
    · obtain ⟨U, hU, hxU, u, hu⟩ := ha
      obtain ⟨V, hV, hxV, v, hv⟩ := hb
      refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
        H.artinRepresentativeRestrict A Set.inter_subset_left u +
        H.artinRepresentativeRestrict A Set.inter_subset_right v, ?_⟩
      rw [map_add, H.artinRepresentativeGerm_restrict, H.artinRepresentativeGerm_restrict, hu, hv]
  obtain ⟨U, hU, hxU, v, hv⟩ := hrep
  exact ⟨U, hU, hxU, H.artinSectionOfRepresentative A hU v, hv⟩

end ProjectiveTwistorEinsteinGerms.Cards
