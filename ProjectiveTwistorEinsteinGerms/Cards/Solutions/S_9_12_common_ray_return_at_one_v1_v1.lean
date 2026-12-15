module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_common_ray_return_at_one_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_selected_operator_to_family_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

set_option maxHeartbeats 1400000

theorem S_9_12_common_ray_return_at_one_v1_v1
    (cmp : T_9_12_selected_operator_to_family_fibre_v1)
    (bridge : T_2_4_generated_ray_at_one_bridge_v1) :
    T_9_12_common_ray_return_at_one_v1 := by
  intro P src k a ha u v pick B unit p hp out ι Q g g' hQ hg he hR
  obtain ⟨_,_,_,_,_,_,_,hW⟩ := unit
  obtain ⟨_,_,_,_,_,hb,_,_,hw⟩ := hW u
  obtain ⟨_,_,_,_,hnb,_,_,_,hpt⟩ := hw v
  obtain ⟨_,g₁,_,_,_,_,_,_,_,hO,_,_,hray,hg₁,_,_,_,_,_,_,_,_,_,hRoot,_,hread⟩ := hpt p hp
  obtain ⟨_,_,_,_,_,hc,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  obtain ⟨_,_,_,_,_,hUnique,_⟩ := bridge.1 P k a u.W B ha hc hb.1 p (hnb hp)
  have hEq : g =ᶠ[𝓝 (0 : MPt)] g₁ :=
    he.trans ((hUnique _ hR).trans (hUnique _ hray).symm)
  have hback : CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g := by
    refine ⟨fun i j => (hg.1 i j),?_⟩
    filter_upwards [hEq,hg₁.2] with t heq hh
    rw [heq]
    exact hh
  obtain ⟨hplus,hminus,hC⟩ := hread g hback
  refine ⟨⟨hO,g₁,hg₁,hEq,?_⟩,hC,hplus,hminus⟩
  intro α x R_old hx hstraight hcover hframe
  exact cmp (a.label p) out Q x R_old hO hRoot.1 hRoot.2.1 hRoot.2.2.2 hQ hx
    hstraight hcover hframe g₁ g hg₁ hg hEq

end ProjectiveTwistorEinsteinGerms.Cards
end
