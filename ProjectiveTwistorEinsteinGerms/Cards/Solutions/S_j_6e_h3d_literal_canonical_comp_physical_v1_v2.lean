module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_literal_canonical_comp_physical_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Exact affine recentering on the existing hom domains. Both directions of
the fixed comparison supply a uniform nearby sky window. The inverse's source
domain agrees literally with the outgoing hom's target domain. -/
private theorem h3d_literal_recenter_right {κ₂ κ₃ : Type}
    {C₂ : CalibratedAffineTuple κ₂} {C₃ : CalibratedAffineTuple κ₃}
    {hg : CalibratedAffineHom κ₂ κ₃} {inv : CalibratedAffineHom κ₃ κ₂}
    (hFix : IsCalibratedAffineComparison C₂
      (calibratedAffineBasePullback hg.base C₃) { hg with base := id })
    (hInv : IsCalibratedAffineComparison (calibratedAffineBasePullback hg.base C₃) C₂ inv)
    (hInvDom : inv.Vsrc = hg.Vtgt) :
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ F : MPt → MPt, AnalyticAt ℂ F 0 → F 0 ∈ W →
        IsCalibratedAffineComparison (calibratedAffineBasePullback F C₂)
          (calibratedAffineBasePullback (fun x => hg.base (F x)) C₃)
          { hg with base := id } := by
  rcases hFix with ⟨_, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, hEv1⟩
  have hEv2 := hInv.2.2.2.2.2.2.2.2.2.2.2.2
  rcases _root_.mem_nhds_iff.mp (hEv1.and hEv2) with ⟨W, hWsub, hWopen, h0W⟩
  refine ⟨W, hWopen, h0W, fun F hF hF0 => ?_⟩
  have hPair := hWsub hF0
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  · refine ⟨h4.1, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    rcases hPair.1 with ⟨r1, r2, hr⟩
    rcases (hr a b z).1 with ⟨p₀, hp1, hp2, _⟩
    exact ⟨p₀, hp1, hp2⟩
  · refine ⟨h5.1, ?_⟩
    rintro q ⟨a, b, z, rfl⟩
    rcases hPair.2 with ⟨r1, r2, hr⟩
    rcases (hr a b z).1 with ⟨q₀, hq1, hq2, _⟩
    rw [hInvDom] at hq2
    exact ⟨q₀, hq1, hq2⟩
  · have hFW : ∀ᶠ x in 𝓝 (0 : MPt), F x ∈ W :=
      hF.continuousAt.eventually (hWopen.mem_nhds hF0)
    filter_upwards [hFW] with x hx
    exact (hWsub hx).1

/-- Discarding the base maps commutes definitionally with the actual chartwise
composition. Reindexing only the middle object's base leaves the chosen
intermediate chart, domains, inverse, unit, and clock shift unchanged. -/
private theorem h3d_literal_retag_comp {κ₁ κ₂ κ₃ : Type}
    (C₂ : CalibratedAffineTuple κ₂) (hf : CalibratedAffineHom κ₁ κ₂)
    (hg : CalibratedAffineHom κ₂ κ₃) :
    h4CompAffHom (calibratedAffineBasePullback hf.base C₂)
        { hf with base := id } { hg with base := id } =
      { h4CompAffHom C₂ hf hg with base := id } :=
  rfl

theorem S_j_6e_h3d_literal_canonical_comp_physical_v1_v2
    (hRec : T_5_7_affine_recognition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1) :
    T_j_6e_h3d_literal_canonical_comp_physical_v1 := by
  intro Λ κ₂ κ₃ C₂ C₃ g₂ g₃ hN₂ hN₃ ρ₂ R₂ ρ₃ R₃ E₂ E₃ φ₂ ψ₂ φ₃ ψ₃
    hg Ag hC₂ hAdm₂ hAdm₃ hρ₂ hρ₃ hG
  have hgParts := (h57.2.1.1 κ₂ κ₃ C₂ C₃ ρ₃ E₃ φ₃ ψ₃ hg Ag).1 hG
  let Cg := calibratedAffineBasePullback hg.base C₃
  have hCg : IsCalibratedAffineObject Λ Cg :=
    (hAdm₃.2 hg.base Ag hgParts.1.1 (Metric.ball_subset_ball hρ₃ hgParts.1.2.1)
      hgParts.1.2.2.1 hgParts.1.2.2.2).1
  obtain ⟨gi, hgi, _, _, _, hgiDom, _⟩ :=
    hRec.2.1.2.2 Λ κ₂ κ₃ C₂ Cg hC₂ hCg { hg with base := id } hgParts.2
  obtain ⟨W, hWo, h0W, hW⟩ :=
    h3d_literal_recenter_right (hg := hg) (inv := gi) hgParts.2 hgi hgiDom
  refine ⟨W, hWo, h0W, ?_⟩
  intro κ₁ ι₁ ι₃ C₁ Craw₁ Craw₃ hf hraw Af K hC₁ hF hx hBase hRaw
  have hfParts := (h57.2.1.1 κ₁ κ₂ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ hf Af).1 hF
  have hrawParts := (h57.2.1.1 ι₁ ι₃ Craw₁ Craw₃ ρ₃ E₃ φ₃ ψ₃ hraw K).1 hRaw
  let H := h4CompAffHom C₂ hf hg
  have hBaseH : hraw.base = H.base := hBase
  have hRawBase := hrawParts.1
  rw [hBaseH] at hRawBase
  obtain ⟨hAn, hBall, hInv, hD⟩ := hRawBase
  let Cf := calibratedAffineBasePullback hf.base C₂
  let Ch := calibratedAffineBasePullback H.base C₃
  have hCf : IsCalibratedAffineObject Λ Cf :=
    (hAdm₂.2 hf.base Af hfParts.1.1 (Metric.ball_subset_ball hρ₂ hfParts.1.2.1)
      hfParts.1.2.2.1 hfParts.1.2.2.2).1
  have hCh : IsCalibratedAffineObject Λ Ch :=
    (hAdm₃.2 H.base K hAn (Metric.ball_subset_ball hρ₃ hBall) hInv hD).1
  have hRight : IsCalibratedAffineComparison Cf Ch { hg with base := id } :=
    hW hf.base hfParts.1.1 hx
  have hBoth : IsCalibratedAffineComparison C₁ Ch { H with base := id } := by
    change IsCalibratedAffineComparison C₁ Ch
      { h4CompAffHom C₂ hf hg with base := id }
    rw [← h3d_literal_retag_comp C₂ hf hg]
    exact hComp Λ κ₁ κ₂ κ₃ C₁ Cf Ch { hf with base := id } { hg with base := id }
      hC₁ hCf hCh hfParts.2 hRight
  exact (h57.2.1.1 κ₁ κ₃ C₁ C₃ ρ₃ E₃ φ₃ ψ₃ H K).2
    ⟨⟨hAn, hBall, hInv, hD⟩, hBoth⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
