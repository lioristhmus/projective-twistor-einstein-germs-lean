module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Extract the actual shared-chart admissibility data from the fixed H3c
target inputs. Use M₁₂'s literal chart and recovered metric even on M₂₂ and
its fixed β and τ refinements. The radius is chosen after τ₂, before any
source or moving arrow. -/
def T_j_6e_h3c_original_target_radii_v1 : Prop :=
  ∀ (Can₁ Can₂ : J6eCanonicalModelAssignment)
    (β₁ : J6eObjectBetaAssignment Can₁) (β₂ : J6eObjectBetaAssignment Can₂)
    (Λ : ℂ) {ι₂ α₂ : Type} [Fintype α₂]
    (O₂ : IndependentOperatorTuple ι₂)
    (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
    (hO₂ : IsIndependentOperatorObjectV2 Λ O₂),
    let B₁₂ := β₁ Λ O₂ root₂ hO₂
    let B₂₂ := β₂ Λ O₂ root₂ hO₂
    let M₁₂ := Can₁ Λ B₁₂.gE B₁₂.hgE
    let M₂₂ := Can₂ Λ B₂₂.gE B₂₂.hgE
    IsValidJ6eCanonicalModelData Λ B₁₂.gE M₁₂ →
    IsValidJ6eCanonicalModelData Λ B₂₂.gE M₂₂ →
    IsValidJ6eObjectBetaEntry Λ O₂ root₂ Can₁ B₁₂ →
    IsValidJ6eObjectBetaEntry Λ O₂ root₂ Can₂ B₂₂ →
    ∀ (h_tau₂ : CalibratedAffineHom (Fin M₁₂.n_can) (Fin M₂₂.n_can))
      (h_tauInv₂ : CalibratedAffineHom (Fin M₂₂.n_can) (Fin M₁₂.n_can))
      (tauLeg₂ : J6eFixedMarkLegData Λ M₁₂.Q_can M₂₂.Q_can),
      (∃ (h0₁₂ : (0 : MPt) ∈ M₁₂.W_can) (h0₂₂ : (0 : MPt) ∈ M₂₂.W_can),
        IsValidJ6eFixedMarkLegData Λ M₁₂.Q_can M₂₂.Q_can h_tau₂ h_tauInv₂
          (M₁₂.oldQ_can 0 h0₁₂) (M₂₂.oldQ_can 0 h0₂₂) tauLeg₂) →
      ∃ (ρ_view ρ_tr : ℝ),
        0 < ρ_tr ∧ ρ_tr ≤ ρ_view ∧ ρ_view ≤ B₁₂.data.ρ_O ∧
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
          M₁₂.g_can M₁₂.hN_can ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can

end ProjectiveTwistorEinsteinGerms.Cards
end
