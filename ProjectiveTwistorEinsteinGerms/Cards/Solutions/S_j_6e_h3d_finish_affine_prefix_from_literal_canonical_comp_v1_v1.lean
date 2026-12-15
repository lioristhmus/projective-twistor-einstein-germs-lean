module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_vertical_germ_rigidity_radius_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e2_eta_physical_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_finish_affine_prefix_from_literal_canonical_comp_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

theorem S_j_6e_h3d_finish_affine_prefix_from_literal_canonical_comp_v1_v1
    (hRig : T_j_6e_h4e_vertical_germ_rigidity_radius_v1)
    (hFixed : T_j_6e_h4e2_eta_physical_comp_v1)
    (hGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1) :
    T_j_6e_h3d_finish_affine_prefix_from_literal_canonical_comp_v1 := by
  intro Λ κ₃ _ Q₃ g₃ hN₃ R E₃ φ₃ ψ₃ hQ₃ hRec₃ hg₃ hAdm
  obtain ⟨ε, hε, hUse⟩ := hRig hQ₃ hRec₃ hg₃ hAdm
  refine ⟨ε, hε, ?_⟩
  intro ι₁ ι₃ κ₁ κ₂ _ O₁ O₃ Q₁ Q₂ g₁ hβ₁ hβ₃ fg hf hg K
    C_O₁ C_O₃ C_Q₁ C_Q₂ C_Q₃ hCan hTop hBot hO₁ hRec₁ hg₁ hOC₁ hQC₁ hQC₃
    hCompβ₁ hβ₁base hβ₃base hBase hCanPhys hTopPhys hSmall
  have hCanRefl : CalibratedAffineComparisonGermEq C_Q₁ C_Q₃ hCan hCan :=
    hGerm.2.1.1 hQC₁ hQC₃ hCanPhys.2.2.2.2.1 hCanPhys.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBotPhys : IsCalibratedAffinePhysicalArrow C_O₁ C_Q₃ R E₃ φ₃ ψ₃ hBot K :=
    (hFixed.2.1 Λ C_O₁ C_Q₁ C_Q₃ g₃ hN₃ R R E₃ φ₃ ψ₃ hβ₁ hCan K
      hOC₁ hQC₁ hCompβ₁ hAdm le_rfl hCanPhys).2
  have hTopBase : hTop.base = fg.base := by
    funext u
    exact congrFun hβ₃base (fg.base u)
  have hBotBase : hBot.base = fg.base := by
    funext u
    exact (congrArg hCan.base (congrFun hβ₁base u)).trans (congrFun hBase u)
  have hTopSmall : ψ₃ (hTop.base 0) ∈ Metric.ball (0 : Point) ε := by
    rw [hTopBase]
    exact hSmall
  have hBotSmall : ψ₃ (hBot.base 0) ∈ Metric.ball (0 : Point) ε := by
    rw [hBotBase]
    exact hSmall
  have hTopPhys' := hFixed.2.2 C_O₁ C_Q₃ R ε E₃ φ₃ ψ₃ hTop K hTopPhys hTopSmall
  have hBotPhys' := hFixed.2.2 C_O₁ C_Q₃ R ε E₃ φ₃ ψ₃ hBot K hBotPhys hBotSmall
  have heq : hTop.base = hBot.base := hTopBase.trans hBotBase.symm
  exact ⟨⟨hCanRefl, rfl⟩,
    hUse O₁ g₁ hO₁ hRec₁ hg₁ ε hε le_rfl hTop hBot K K hTopPhys' hBotPhys'
      (Filter.Eventually.of_forall (congrFun heq)) rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
