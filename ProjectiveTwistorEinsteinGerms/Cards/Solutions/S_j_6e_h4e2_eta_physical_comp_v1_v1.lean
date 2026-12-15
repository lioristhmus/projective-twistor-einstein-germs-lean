module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e1_eta_chart_retag_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e2_eta_physical_comp_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h4e2_tendsto0 {F : MPt → MPt} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0) :
    Tendsto F (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
  have h := hF.continuousAt.tendsto
  rwa [h0] at h

/-- A comparison `h : C₁ → C₂` with an inverse pulls back along any analytic base map landing
near `0`, with its own base absorbed into the target pullback. -/
private theorem h4e2_comp_pullback {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} {hInv : CalibratedAffineHom κ ι}
    (hh : IsCalibratedAffineComparison C₁ C₂ h)
    (hhInv : IsCalibratedAffineComparison C₂ C₁ hInv)
    (hVeq : hInv.Vsrc = h.Vtgt) :
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ F : MPt → MPt, AnalyticAt ℂ F 0 → F 0 ∈ W →
        IsCalibratedAffineComparison
          (calibratedAffineBasePullback F C₁)
          (calibratedAffineBasePullback (fun x => h.base (F x)) C₂) { h with base := id } := by
  rcases hh with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, hEv1⟩
  have hEv2 := hhInv.2.2.2.2.2.2.2.2.2.2.2.2
  have hEv2' := (h4e2_tendsto0 h1 h2).eventually hEv2
  rcases _root_.mem_nhds_iff.mp (hEv1.and hEv2') with ⟨W, hWsub, hWopen, h0W⟩
  refine ⟨W, hWopen, h0W, fun F hF hF0 => ?_⟩
  have hF0_pair := hWsub hF0
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  · refine ⟨h4.1, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    rcases hF0_pair.1 with ⟨r1, r2, hr⟩
    rcases (hr ab1 ab2 z).1 with ⟨p₀, hp1, hp2, _⟩
    exact ⟨p₀, hp1, hp2⟩
  · refine ⟨h5.1, ?_⟩
    rintro q ⟨ab1, ab2, z, rfl⟩
    rcases hF0_pair.2 with ⟨r1, r2, hr⟩
    rcases (hr ab1 ab2 z).1 with ⟨q₀, hq1, hq2, _⟩
    rw [hVeq] at hq2
    exact ⟨q₀, hq1, hq2⟩
  · have hFW : ∀ᶠ x in 𝓝 (0 : MPt), F x ∈ W :=
      hF.continuousAt.eventually (hWopen.mem_nhds hF0)
    filter_upwards [hFW] with x hx
    exact (hWsub hx).1

/-- Absorb the base of a comparison into a base-pullback target. -/
private theorem h4e2_rebase {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ} {G : MPt → MPt}
    {k : CalibratedAffineHom ι κ}
    (hk : IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback G C₂) k) :
    IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback (fun x => G (k.base x)) C₂)
      { k with base := id } := by
  rcases hk with ⟨_, k2, _, k4, k5, k6, k7, k8, k9, k10, k11, k12, kEv⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, k4, ?_, k6, k7, k8, k9, k10, k11, k12, kEv⟩
  show IsAtlasNbhd C₂.U C₂.O C₂.phi k.Vtgt {q | ∃ ab1 ab2 z, q = C₂.Q (G (k.base 0)) ab1 ab2 z}
  rw [k2]
  exact k5

/-- Chain rule for a physical-arrow derivative followed by a differentiable map. -/
private theorem h4e2_deriv_comp {F G : Point → Point} {M : Matrix Index Index ℂ}
    (hG : HasFDerivAt G (Matrix.toLin' M).toContinuousLinearMap 0)
    (hF : DifferentiableAt ℂ F (G 0)) :
    HasFDerivAt (fun y => F (G y))
      (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F (G 0) * M)).toContinuousLinearMap 0 := by
  refine (hF.hasFDerivAt.comp (0 : Point) hG).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  rw [ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_mulVec]
  rfl

theorem S_j_6e_h4e2_eta_physical_comp_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h57aff : T_5_7_affine_recognition_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh4e1 : T_j_6e_h4e1_eta_chart_retag_v1) :
    T_j_6e_h4e2_eta_physical_comp_v1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro Λ ι₂ κ₂ C₂ C₂' g g' hN hN' ρ ρ' E E' φ ψ φ' ψ' h₂ hg hg' hC₂ hC₂' hAdm hAdm' hρ hρ' hh₂ hIso
    rcases h57aff.2.1.2.2 Λ ι₂ κ₂ C₂ C₂' hC₂ hC₂' h₂ hh₂ with ⟨h₂i, hh₂i, _, _, _, hVeq, _⟩
    rcases h4e2_comp_pullback hh₂ hh₂i hVeq with ⟨W, hWo, h0W, hPbW⟩
    rcases hh4e1.1 Λ g g' hN hN' ρ ρ' E E' φ ψ φ' ψ' h₂.base hg hg' hIso hAdm.1 hAdm'.1 hρ hρ' with
      ⟨δA, hδA, hδAρ, hδAρ', hRet⟩
    have hW_pre : φ ⁻¹' W ∈ 𝓝 (0 : Point) :=
      hAdm.1.2.2.1.continuousAt.preimage_mem_nhds
        (by rw [hAdm.1.2.2.2.1]; exact hWo.mem_nhds h0W)
    rcases Metric.mem_nhds_iff.mp hW_pre with ⟨δW, hδW, hδWsub⟩
    refine ⟨min δA δW, lt_min hδA hδW, (min_le_left _ _).trans hδAρ,
      (min_le_left _ _).trans hδAρ', ?_⟩
    intro ι₁ C₁ ρ₁ h A hC₁ hρ₁ hArr hb
    have hParts := (h57.2.1.1 _ _ C₁ C₂ ρ₁ E φ ψ h A).1 hArr
    have hφψ : φ (ψ (h.base 0)) = h.base 0 := hParts.1.2.2.1
    have hR := hRet (h.base 0) (Metric.ball_subset_ball (min_le_left _ _) hb) hφψ
    have hxW : h.base 0 ∈ W := by
      have hm : φ (ψ (h.base 0)) ∈ W := hδWsub (Metric.ball_subset_ball (min_le_right _ _) hb)
      rwa [hφψ] at hm
    refine ⟨hR.2.1, fun ρ₂ hρ₂ hb₂ => ?_⟩
    have hAn : AnalyticAt ℂ (fun x => h₂.base (h.base x)) 0 := hR.1.comp hParts.1.1
    have hBall2 : ψ' (h₂.base (h.base 0)) ∈ Metric.ball (0 : Point) ρ₂ := by
      rw [hR.2.1]; exact hb₂
    have hφψ2 : φ' (ψ' (h₂.base (h.base 0))) = h₂.base (h.base 0) := hR.2.2.1
    have hD2 : HasFDerivAt (fun x => h₂.base (h.base x))
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ' (ψ' (h₂.base (h.base 0))) *
          E' (ψ' (h₂.base (h.base 0)))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
      rw [hR.2.2.2, Matrix.mul_assoc (ActualNonlinearMetricPullback.jacobian h₂.base (h.base 0))]
      exact h4e2_deriv_comp hParts.1.2.2.2 hR.1.differentiableAt
    have hbρ : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ :=
      Metric.ball_subset_ball hρ₁ hParts.1.2.1
    have hbρ' : ψ' (h₂.base (h.base 0)) ∈ Metric.ball (0 : Point) ρ' := by
      rw [hR.2.1]
      exact Metric.ball_subset_ball ((min_le_left _ _).trans hδAρ') hb
    have hPb2 := (hAdm.2 h.base A hParts.1.1 hbρ hφψ hParts.1.2.2.2).1
    have hPb2' := (hAdm'.2 (fun x => h₂.base (h.base x)) A hAn hbρ' hφψ2 hD2).1
    have hCmp := hAffComp Λ _ _ _ C₁ (calibratedAffineBasePullback h.base C₂)
      (calibratedAffineBasePullback (fun x => h₂.base (h.base x)) C₂')
      { h with base := id } { h₂ with base := id } hC₁ hPb2 hPb2' hParts.2 (hPbW h.base hParts.1.1 hxW)
    exact (h57.2.1.1 _ _ C₁ C₂' ρ₂ E' φ' ψ' (h4CompAffHom C₂ h h₂) A).2
      ⟨⟨hAn, hBall2, hφψ2, hD2⟩, hCmp⟩
  · intro Λ ι₁ ι₁' ι₂ C₁ C₁' C₂ g hN ρ ρ₁ E φ ψ h₁ h A hC₁ hC₁' hh₁ hAdm hρ₁ hArr
    have hParts := (h57.2.1.1 _ _ C₁' C₂ ρ₁ E φ ψ h A).1 hArr
    have h0 : h₁.base 0 = 0 := hh₁.2.1
    have hb0 : h.base (h₁.base 0) = h.base 0 := by rw [h0]
    refine ⟨hb0, ?_⟩
    have hAn : AnalyticAt ℂ (fun x => h.base (h₁.base x)) 0 :=
      (by rw [h0]; exact hParts.1.1 : AnalyticAt ℂ h.base (h₁.base 0)).comp hh₁.1
    have hBall : ψ (h.base (h₁.base 0)) ∈ Metric.ball (0 : Point) ρ₁ := by
      rw [hb0]; exact hParts.1.2.1
    have hφψ : φ (ψ (h.base (h₁.base 0))) = h.base (h₁.base 0) := by
      rw [hb0]; exact hParts.1.2.2.1
    have hD : HasFDerivAt (fun x => h.base (h₁.base x))
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (h.base (h₁.base 0))) *
          E (ψ (h.base (h₁.base 0)))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
      rw [hb0]
      have hD0 : HasFDerivAt h.base
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (h.base 0)) *
            E (ψ (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap (h₁.base 0) := by
        rw [h0]; exact hParts.1.2.2.2
      exact (hD0.comp (0 : Point) hh₁.2.2.1).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hbρ : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ :=
      Metric.ball_subset_ball hρ₁ hParts.1.2.1
    have hPb2 := (hAdm.2 h.base A hParts.1.1 hbρ hParts.1.2.2.1 hParts.1.2.2.2).1
    have hc := hAffComp Λ _ _ _ C₁ C₁' (calibratedAffineBasePullback h.base C₂) h₁ { h with base := id }
      hC₁ hC₁' hPb2 hh₁ hParts.2
    exact (h57.2.1.1 _ _ C₁ C₂ ρ₁ E φ ψ (h4CompAffHom C₁' h₁ h) A).2
      ⟨⟨hAn, hBall, hφψ, hD⟩, h4e2_rebase hc⟩
  · intro ι κ C₁ C₂ ρ₁ ρ₂ E φ ψ h A hArr hb
    rw [h57.2.1.1] at hArr ⊢
    exact ⟨⟨hArr.1.1, hb, hArr.1.2.2.1, hArr.1.2.2.2⟩, hArr.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
