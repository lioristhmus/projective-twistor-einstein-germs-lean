module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Simultaneous preparation for frozen H3c(1b): in the first choice's
literal chart, choose the admissibility and endpoint radii before the source
and prove both exact rooted naturality squares using the given β choices. -/
def T_j_6e_h3c_two_actual_beta_squares_v1 : Prop :=
  ∀ (Can₁ Can₂ : J6eCanonicalModelAssignment)
    (β₁ : J6eObjectBetaAssignment Can₁) (β₂ : J6eObjectBetaAssignment Can₂),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can₁ Λ gE hgE)) →
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can₂ Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can₁ (β₁ Λ O root hO)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can₂ (β₂ Λ O root hO)) →
    ∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
    (O₂ : IndependentOperatorTuple ι₂)
    (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
    (hO₂ : IsIndependentOperatorObjectV2 Λ O₂),
    let B₁₂ := β₁ Λ O₂ root₂ hO₂
    let B₂₂ := β₂ Λ O₂ root₂ hO₂
    let M₁₂ := Can₁ Λ B₁₂.gE B₁₂.hgE
    let M₂₂ := Can₂ Λ B₂₂.gE B₂₂.hgE
    ∀ (h_tau₂ : CalibratedAffineHom (Fin M₁₂.n_can) (Fin M₂₂.n_can))
      (h_tauInv₂ : CalibratedAffineHom (Fin M₂₂.n_can) (Fin M₁₂.n_can))
      (tauLeg₂ : J6eFixedMarkLegData Λ M₁₂.Q_can M₂₂.Q_can),
      (∃ (h0₁₂ : (0 : MPt) ∈ M₁₂.W_can) (h0₂₂ : (0 : MPt) ∈ M₂₂.W_can),
        IsValidJ6eFixedMarkLegData Λ M₁₂.Q_can M₂₂.Q_can h_tau₂ h_tauInv₂
          (M₁₂.oldQ_can 0 h0₁₂) (M₂₂.oldQ_can 0 h0₂₂) tauLeg₂) →
      ∃ (ρ_view ρ_tr δ_tr : ℝ),
        0 < δ_tr ∧ δ_tr ≤ ρ_tr ∧ 0 < ρ_tr ∧ ρ_tr ≤ ρ_view ∧ ρ_view ≤ B₁₂.data.ρ_O ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine M₁₂.Q_can)
          M₁₂.g_can M₁₂.hN_can ρ_view M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine tauLeg₂.srcObj)
          M₁₂.g_can M₁₂.hN_can ρ_view M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine M₂₂.Q_can)
          M₁₂.g_can M₁₂.hN_can ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine tauLeg₂.tgtObj)
          M₁₂.g_can M₁₂.hN_can ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine O₂)
          M₁₂.g_can M₁₂.hN_can ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine B₂₂.data.betaLeg.srcObj)
          M₁₂.g_can M₁₂.hN_can ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        j6eCalPullbackAdm Λ (opToCalibratedAffine B₂₂.data.betaLeg.tgtObj)
          M₁₂.g_can M₁₂.hN_can ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can ∧
        ∀ {ι₁ α₁ γ₁ γ₂ α₂' : Type}
          [Fintype ι₁] [Fintype α₁] [Fintype γ₁] [Fintype γ₂] [Fintype α₂']
          (O₁ : IndependentOperatorTuple ι₁)
          (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
          (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
          (f : OpPhysicalComparison ι₁ ι₂)
          (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
          {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
          (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁)
            (fun _ => (0 : MPt)) r1)
          (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂)
            (fun _ => f.affHom.base 0) r2),
          let B₁₁ := β₁ Λ O₁ root₁ hO₁
          let B₂₁ := β₂ Λ O₁ root₁ hO₁
          let M₁₁ := Can₁ Λ B₁₁.gE B₁₁.hgE
          let M₂₁ := Can₂ Λ B₂₁.gE B₂₁.hgE
          let x₂ := f.affHom.base 0
          let h_CanRf₁ := h4CompAffHom (opToCalibratedAffine O₁) B₁₁.data.h_betaInv
            (h4CompAffHom (opToCalibratedAffine O₂) f.affHom B₁₂.data.h_beta)
          let h_CanRf₂ := h4CompAffHom (opToCalibratedAffine O₁) B₂₁.data.h_betaInv
            (h4CompAffHom (opToCalibratedAffine O₂) f.affHom B₂₂.data.h_beta)
          M₁₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ_tr →
          j6eRootSliceAnchoredTo root₁ C1_f →
          j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
          IsRootedOpPhysicalComparisonV1 O₁ O₂ B₁₂.data.ρ_O M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can
            f C1_f C2_f →
          ∃ (h0₁₁ : (0 : MPt) ∈ M₁₁.W_can) (h0₂₁ : (0 : MPt) ∈ M₂₁.W_can)
            (hx₁₂ : B₁₂.data.h_beta.base x₂ ∈ M₁₂.W_can)
            (hx₂₂ : B₂₂.data.h_beta.base x₂ ∈ M₂₂.W_can)
            (_hx₁₂_0 : x₂ ∈ M₁₂.W_can) (_hx₂₂_0 : x₂ ∈ M₂₂.W_can),
            h_CanRf₁.base = f.affHom.base ∧ h_CanRf₂.base = f.affHom.base ∧
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₁₁.Q_can)
              (opToCalibratedAffine M₁₂.Q_can) B₁₂.data.ρ_O M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can h_CanRf₁ f.spin ∧
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₂₁.Q_can)
              (opToCalibratedAffine M₂₂.Q_can) ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can h_CanRf₂ f.spin ∧
            J6eActualNaturalitySquare Λ O₁ O₂ M₁₁.Q_can M₁₂.Q_can f root₁ oldO₂_x2
              (M₁₁.oldQ_can 0 h0₁₁) B₁₂.data.ρ_O M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can
              B₁₁.data.h_beta B₁₂.data.h_beta (M₁₂.oldQ_can (B₁₂.data.h_beta.base x₂) hx₁₂)
              B₁₁.data.betaLeg B₁₂.data.betaLeg h_CanRf₁ ∧
            J6eActualNaturalitySquare Λ O₁ O₂ M₂₁.Q_can M₂₂.Q_can f root₁ oldO₂_x2
              (M₂₁.oldQ_can 0 h0₂₁) ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can
              B₂₁.data.h_beta B₂₂.data.h_beta (M₂₂.oldQ_can (B₂₂.data.h_beta.base x₂) hx₂₂)
              B₂₁.data.betaLeg B₂₂.data.betaLeg h_CanRf₂

end ProjectiveTwistorEinsteinGerms.Cards
end
