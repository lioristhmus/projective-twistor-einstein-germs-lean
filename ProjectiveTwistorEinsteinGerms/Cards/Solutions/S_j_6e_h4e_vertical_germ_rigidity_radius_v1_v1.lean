module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_vertical_germ_rigidity_radius_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h4e4_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem S_j_6e_h4e_vertical_germ_rigidity_radius_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    : T_j_6e_h4e_vertical_germ_rigidity_radius_v1 := by
  intro Λ κ _ Q g hN ρ E φ ψ hQ hRec hg hAdm
  rcases hj6a.2.2.2.2.2 Λ κ Q g hQ hRec hg with ⟨κr, hfinr, _, Sr, _, _, _, _, _, _, hRay⟩
  rcases h83pb.1 Λ κr hfinr Sr hRay.1.1 g hRay.1.2.1 hN ρ E φ ψ hAdm.1 with ⟨ρa, _, _, hRayAdm⟩
  rcases h57.2.1.2 Λ κ κr hfinr (opToCalibratedAffine Q) Sr g (h4e4_cal hQ) hRec hRay.1.1 hRay.1.2.1
      hN ρa E φ ψ hRayAdm with ⟨ρQ, hρQ, _, _, hEquiv, _⟩
  refine ⟨ρQ, hρQ, ?_⟩
  intro ι _ O g₁ hO hRecO hg₁ ρ' hρ' hρ'le
  rcases hj6a.2.2.2.2.2 Λ ι O g₁ hO hRecO hg₁ with ⟨κo, hfino, _, So, _, _, _, _, _, _, hRayO⟩
  exact (hEquiv ι κo hfino (opToCalibratedAffine O) So g₁ (h4e4_cal hO) hRecO hRayO.1.1 hRayO.1.2.1
    ρ' hρ' hρ'le).2.1

end ProjectiveTwistorEinsteinGerms.Cards

end
