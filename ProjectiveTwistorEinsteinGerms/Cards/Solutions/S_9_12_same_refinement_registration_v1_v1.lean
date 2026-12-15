module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_same_refinement_registration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_induced_isometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_iff_via
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


theorem S_9_12_same_refinement_registration_v1_v1
    (ray : T_4_3_ray_comparison_induced_isometry)
    (via : T_2_4_fixed_mark_isometric_iff_via)
    (records : T_4_1_record_fixed_mark_invariant) :
    T_9_12_same_refinement_registration_v1 := by
  intro ι κ X H ref d hd ha hα hτ hhol hcoord g hg
  constructor
  · refine ⟨hg.1,?_⟩
    filter_upwards [hg.2,ball_mem_nhds (0 : MPt) hd] with x hx hxd
    refine ⟨hx.1,hx.2.1,?_⟩
    intro a b z i hi v w hv u
    let f := fun y : MPt × (ℂ × ℂ) => atlasCoord H.phi (H.Q y.1 a b y.2) i
    let f' := fun y : MPt × (ℂ × ℂ) => atlasCoord X.phi (X.Q y.1 a b y.2) (ref i)
    have he : f =ᶠ[𝓝 (x,z)] f' := by
      obtain ⟨j,hj,hjD⟩ := hhol a b (x,z) ⟨hxd,trivial⟩
      have htr : atlasCoord H.phi (H.Q x a b z) j ∈ H.O j i := by
        have hj₀ : AtlasInChart H.O (H.Q x a b z) j := hj.self_of_nhds
        exact (ha.2.2.2.2.2.2.1 j _ i _ (ha.2.2.2.2.1 _ j hj₀)
          (by rw [ha.2.2.2.2.2.1 _ j _ hj₀]; exact hi)).1
      filter_upwards [hj,hjD.continuousAt.preimage_mem_nhds
        ((ha.2.1 j i).1.mem_nhds htr),continuousAt_fst.preimage_mem_nhds
          (isOpen_ball.mem_nhds hxd)] with y h' h'' hy
      exact (hcoord _ hy _ _ _ _ (ha.2.2.2.2.2.2.1 _ _ _ _ h' h'').1).2
    have htz : ContinuousAt (fun y : MPt => (y,z)) x := continuousAt_id.prodMk continuousAt_const
    have he' : (fun y => atlasCoord H.phi (H.Q y a b z) i) =ᶠ[𝓝 x]
        fun y => atlasCoord X.phi (X.Q y a b z) (ref i) :=
      htz.eventually he
    change fderiv ℂ f (x,z) (v,w) = 0 at hv
    rw [he.fderiv_eq] at hv
    have hc := hcoord x hxd a b z i hi
    refine (hx.2.2 a b z (ref i) hc.1 v w hv u).trans ?_
    have ht : (fun y : MPt × (ℂ × ℂ) => H.tau y.1 a b y.2 i) =
        fun y => X.tau y.1 a b y.2 (ref i) := funext fun _ => hτ _ _ _ _ _
    unfold affineVerticalPairing skyKod
    rw [ht,hα i,hc.2,he'.fderiv_eq]
  intro k P a W B hW hB p hp t ht hR hm
  obtain ⟨hE,_,_,_,_,_,_,_,hWr,hWm,hplus,hminus⟩ :=
    hW.2.2.2.2.2 p (hB.1.2.2 hp) t (closedBall_subset_closedBall hB.2.2.2.1.le ht)
  obtain ⟨_,_,_,_,_,_,_,_,hb,hh,_⟩ := hB.2.2.2.2.2.2.2.2 p hp t ht
  have his := ray _ _ inferInstance _ hb _ inferInstance _ hWr g _ hR hWm _ hh
  have hrec := records _ _ _ hm hE ((via _ _).mpr ⟨_,his⟩)
  exact ⟨his,hrec.1.trans hplus,hrec.2.trans hminus⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
