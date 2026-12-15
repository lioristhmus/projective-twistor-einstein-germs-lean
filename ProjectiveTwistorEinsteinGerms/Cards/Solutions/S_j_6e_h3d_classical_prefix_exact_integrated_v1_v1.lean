module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_pasting_endpoint_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b_moving_actual_nat_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_raw_rooted_composite_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_literal_canonical_comp_physical_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_finish_affine_prefix_from_literal_canonical_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_classical_prefix_exact_integrated_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h3d_prefix_canonical_admission {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {B : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can B) :
    let M := Can Λ B.gE B.hgE
    0 < B.data.ρ_O ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine M.Q_can) B.gE M.hN_can B.data.ρ_O
      M.E_can M.φ_can M.ψ_can := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1⟩

private theorem h3d_prefix_beta_comparison {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {B : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can B) :
    IsCalibratedAffineComparison (opToCalibratedAffine O)
      (opToCalibratedAffine (Can Λ B.gE B.hgE).Q_can) B.data.h_beta ∧
    B.data.h_beta.base = id :=
  ⟨hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem h3d_prefix_op_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem h3d_prefix_can_op {Λ : ℂ} {gE : MetricField} {M : J6eCanonicalModelData Λ}
    (hM : IsValidJ6eCanonicalModelData Λ gE M) :
    IsIndependentOperatorObjectV2 Λ M.Q_can :=
  hM.2.2.1.2.2.2.2.2.2.1

private theorem h3d_prefix_root_keep {Λ : ℂ} {gE : MetricField} {M : J6eCanonicalModelData Λ}
    (hM : IsValidJ6eCanonicalModelData Λ gE M) (x : MPt) (hx : x ∈ M.W_can) :
    (M.oldQ_can x hx).keep =
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M.Q_can.modDom x i) :=
  (hM.2.2.2.2.2.2.2.2.2.2.2) x hx

/-- One middle normal radius, obtained before the incoming arrow. The chosen
outgoing arrow's literal affine composition window and the moved endpoint
germ windows are intersected without changing any domains in the arrows. -/
private theorem h3d_prefix_middle_window {φ₂ ψ₂ ψ₃ G : Point → Point} {r : ℝ}
    {W : Set MPt} (hWo : IsOpen W) (h0W : (0 : MPt) ∈ W)
    (hφ₂ : ContinuousAt φ₂ 0) (hφ20 : φ₂ 0 = 0)
    (hG : ContinuousAt G 0) (hψ₃ : ContinuousAt ψ₃ (G 0))
    (hy : ψ₃ (G 0) ∈ Metric.ball (0 : Point) r) :
    ∃ δ > 0, ∀ x : MPt, ψ₂ x ∈ Metric.ball (0 : Point) δ →
      φ₂ (ψ₂ x) = x → x ∈ W ∧ ψ₃ (G x) ∈ Metric.ball (0 : Point) r := by
  let W' : Set MPt := W ∩ (ψ₃ ∘ G) ⁻¹' Metric.ball (0 : Point) r
  have hW' : W' ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem (hWo.mem_nhds h0W)
      ((hψ₃.comp hG).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy))
  have hpre : φ₂ ⁻¹' W' ∈ 𝓝 (0 : Point) :=
    hφ₂.preimage_mem_nhds (by rw [hφ20]; exact hW')
  obtain ⟨z, hz, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨z, hz, fun x hx hInv => ?_⟩
  have hx' : φ₂ (ψ₂ x) ∈ W' := hsub hx
  rw [hInv] at hx'
  exact hx'

theorem S_j_6e_h3d_classical_prefix_exact_integrated_v1_v1
    (hWin : T_j_6e_h3d_pasting_endpoint_windows_v1)
    (hNat : T_j_6e_h3b_moving_actual_nat_square_v1)
    (hRaw : T_j_6e_h3d_raw_rooted_composite_v1)
    (hAff : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hLit : T_j_6e_h3d_literal_canonical_comp_physical_v1)
    (hFinish : T_j_6e_h3d_finish_affine_prefix_from_literal_canonical_comp_v1) :
    T_j_6e_h3d_classical_prefix_exact_integrated_v1 := by
  intro Can β hCan hβ Λ ι₃ α₃ _ _ O₃ root₃ hO₃ B₃ M₃
  have hB₃ := hβ Λ O₃ root₃ hO₃
  have hM₃ := hCan Λ B₃.gE B₃.hgE
  have hQ₃ := h3d_prefix_can_op hM₃
  have hCQ₃ := h3d_prefix_op_cal hQ₃
  have hAdm₃ := (h3d_prefix_canonical_admission hB₃).2
  have hRec₃ : CalibratedAffineRecovers (opToCalibratedAffine M₃.Q_can) B₃.gE :=
    hM₃.2.2.2.2.1
  obtain ⟨ε, hε, hGerms⟩ := hFinish hQ₃ hRec₃ B₃.hgE hAdm₃
  obtain ⟨dW, hpW, hdW, hAtGWin⟩ := hWin Can β hCan hβ Λ O₃ root₃ hO₃
  obtain ⟨dA, hpA, _, _, hAtGNat⟩ := hNat.2 Can β hCan hβ Λ O₃ root₃ hO₃
  obtain ⟨dR, hpR, _, hAtGRaw⟩ := hRaw Can β hCan hβ Λ O₃ root₃ hO₃
  obtain ⟨dN, hpN, _, _, hβAtComp, _⟩ := hAff.2 Can β hCan hβ Λ O₃ root₃ hO₃
  let dNE := min dN ε
  let δ₃ := min dW (min dA (min dR dNE))
  have h₃W : δ₃ ≤ dW := min_le_left _ _
  have h₃A : δ₃ ≤ dA := (min_le_right _ _).trans (min_le_left _ _)
  have h₃R : δ₃ ≤ dR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃NE : δ₃ ≤ dNE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ₃, lt_min hpW (lt_min hpA (lt_min hpR (lt_min hpN hε))), h₃W.trans hdW, ?_⟩
  intro ι₂ α₂ γ₂ γ₃ α₃' _ _ _ _ _ O₂ root₂ hO₂ g oldO₃_y3 _r2g _r3g C2_g C3_g
    B₂ M₂ y₃ hy hAn2g hAn3g hg
  have hYW := hAtGWin O₂ root₂ hO₂ g oldO₃_y3 C2_g C3_g
    (Metric.ball_subset_ball h₃W hy) hAn2g hAn3g hg
  obtain ⟨eW, heWpos, heWle, hWinF⟩ := hYW.2.2.2
  obtain ⟨hG, h02, hy3, hGbase, hGSquare⟩ :=
    hAtGNat O₂ root₂ hO₂ g oldO₃_y3 C2_g C3_g
      (Metric.ball_subset_ball h₃A hy) hAn2g hAn3g hg
  obtain ⟨eA, heApos, _, _, hNatF⟩ := hNat.2 Can β hCan hβ Λ O₂ root₂ hO₂
  obtain ⟨eR, heRpos, _, hRawF⟩ := hAtGRaw O₂ root₂ hO₂ g oldO₃_y3 C2_g C3_g
    (Metric.ball_subset_ball h₃R hy) hAn2g hAn3g hg
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hM₂ := hCan Λ B₂.gE B₂.hgE
  have hCQ₂ := h3d_prefix_op_cal (h3d_prefix_can_op hM₂)
  have hAdm₂ := (h3d_prefix_canonical_admission hB₂).2
  have hGphys : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₂.Q_can)
    (opToCalibratedAffine M₃.Q_can) B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can hG g.spin :=
    hGSquare.1
  obtain ⟨W, hWo, h0W, hLitF⟩ :=
    hLit (opToCalibratedAffine M₂.Q_can) (opToCalibratedAffine M₃.Q_can)
      B₂.gE B₃.gE M₂.hN_can M₃.hN_can B₂.data.ρ_O B₂.data.ρ_O B₃.data.ρ_O B₃.data.ρ_O
      M₂.E_can M₃.E_can M₂.φ_can M₂.ψ_can M₃.φ_can M₃.ψ_can hG g.spin
      hCQ₂ hAdm₂ hAdm₃ le_rfl le_rfl hGphys
  have hψ₃ : ContinuousAt M₃.ψ_can y₃ := by
    have h := (hAdm₃.1.2.2.2.2.2.2.2.2.2.2 (M₃.ψ_can y₃) hg.1.2.1).2.1.continuousAt
    rw [hg.1.2.2.1] at h
    exact h
  obtain ⟨eX, heXpos, hXF⟩ := h3d_prefix_middle_window (ψ₂ := M₂.ψ_can) hWo h0W
    hAdm₂.1.2.2.1.continuousAt hAdm₂.1.2.2.2.1 hg.1.1.continuousAt hψ₃
    (Metric.ball_subset_ball h₃NE hy)
  let δ₂ := min eW (min eA (min eR eX))
  have h₂W : δ₂ ≤ eW := min_le_left _ _
  have h₂A : δ₂ ≤ eA := (min_le_right _ _).trans (min_le_left _ _)
  have h₂R : δ₂ ≤ eR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂X : δ₂ ≤ eX := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ₂, lt_min heWpos (lt_min heApos (lt_min heRpos heXpos)), h₂W.trans heWle, ?_⟩
  intro ι₁ α₁ σ₁ σ₂ α₂' α₃'' _ _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 _r1f _r2f C1_f C2_f
    B₁ M₁ x₂ x₃ C_O₁ C_O₂ C_O₃ C_Q₁ C_Q₂ C_Q₃ hx hAn1f hAn2f hf
  have hWF := hWinF O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 C1_f C2_f
    (Metric.ball_subset_ball h₂W hx) hAn1f hAn2f hf
  obtain ⟨hF, h01, hx2, hFbase, hFSquare⟩ :=
    hNatF O₁ root₁ hO₁ f oldO₂_x2 C1_f C2_f
      (Metric.ball_subset_ball h₂A hx) hAn1f hAn2f hf
  obtain ⟨K, hSpin, hRawPhys, hRawRooted⟩ :=
    hRawF O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 C1_f C2_f
      (Metric.ball_subset_ball h₂R hx) hAn1f hAn2f hf
  obtain ⟨hxW, hxNE⟩ := hXF x₂ (Metric.ball_subset_ball h₂X hx) hf.1.2.2.1
  let hfg := h4CompAffHom C_O₂ f.affHom g.affHom
  let H := h4CompAffHom C_Q₂ hF hG
  have hBaseH : H.base = hfg.base := by
    change (fun u => hG.base (hF.base u)) = (fun u => g.affHom.base (f.affHom.base u))
    rw [hFbase, hGbase]
  have hF0W : hF.base 0 ∈ W := by rw [hFbase]; exact hxW
  have hB₁ := hβ Λ O₁ root₁ hO₁
  have hM₁ := hCan Λ B₁.gE B₁.hgE
  have hCO₁ := h3d_prefix_op_cal hO₁
  have hCQ₁ := h3d_prefix_op_cal (h3d_prefix_can_op hM₁)
  have hFphys : IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₂ B₂.data.ρ_O
    M₂.E_can M₂.φ_can M₂.ψ_can hF f.spin := hFSquare.1
  have hPhys : IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₃ B₃.data.ρ_O
    M₃.E_can M₃.φ_can M₃.ψ_can H K :=
    hLitF C_Q₁ C_O₁ C_O₃ hF hfg f.spin K hCQ₁ hFphys hF0W hBaseH.symm hRawPhys
  have hβData := hβAtComp O₁ root₁ hO₁ B₃.data.ρ_O hfg K
    (h3d_prefix_canonical_admission hB₃).1 le_rfl hRawPhys
    (Metric.ball_subset_ball (min_le_left dN ε) hxNE)
  have hβ₁ := h3d_prefix_beta_comparison hB₁
  have hβ₃ := h3d_prefix_beta_comparison hB₃
  have hTop := hβData.2.2.2.1
  have hBottom := (hAff.1.2 hCO₁ hCQ₁ hβ₁.1 hβ₁.2 hAdm₃ le_rfl hPhys).2
  have hEq := hGerms O₁ O₃ M₁.Q_can M₂.Q_can B₁.gE B₁.data.h_beta B₃.data.h_beta
    hfg hF hG K hO₁ hB₁.1 B₁.hgE hCO₁ hCQ₁ hCQ₃ hβ₁.1 hβ₁.2 hβ₃.2 hBaseH
    hPhys hTop (Metric.ball_subset_ball (min_le_right dN ε) hxNE)
  have hx₂₀ : x₂ ∈ M₂.W_can := hWF.2.2.2.1
  have hy₃₀ : y₃ ∈ M₃.W_can := hYW.2.1
  have hx₃₀ : x₃ ∈ M₃.W_can := hWF.2.2.2.2.2.2
  exact ⟨K, hF, hG, H, h01, h02, hx2, hy3, hx₂₀, hy₃₀, hx₃₀,
    hSpin, hFbase, hGbase, hBaseH, hFSquare, hGSquare, hPhys, hPhys, hEq.1, hEq.2,
    hRawPhys, hTop, hBottom, h3d_prefix_root_keep hM₂ x₂ hx₂₀,
    h3d_prefix_root_keep hM₃ y₃ hy₃₀, h3d_prefix_root_keep hM₃ x₃ hx₃₀,
    hRawRooted⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
