module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The exact two-choice transport square, built on the already chosen
ambient comparisons and fixed-mark legs. No upper/lower path, central-spin
comparison, or common-refinement witness is a premise. Choose the working
radius after the target τ₂ and its leg, before choosing the source and τ₁. -/
def T_j_6e_h3c3_exact_transport_assembly_v1 : Prop :=
  ∀ {Λ : ℂ} {n₁₂ n₂₂ : ℕ} {α₀ β₀ κT : Type} [Fintype α₀] [Fintype β₀] [Fintype κT]
    (Q₁₂ : IndependentOperatorTuple (Fin n₁₂)) (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (old₁₂_0 : H4OriginalRootAtEndpointV1 (α := α₀) Q₁₂ 0)
    (old₂₂_0 : H4OriginalRootAtEndpointV1 (α := β₀) Q₂₂ 0)
    (h_tau₂ : CalibratedAffineHom (Fin n₁₂) (Fin n₂₂))
    (h_tauInv₂ : CalibratedAffineHom (Fin n₂₂) (Fin n₁₂))
    (tauLeg₂ : J6eFixedMarkLegData Λ Q₁₂ Q₂₂)
    (ST : RayTuple κT) (gT hN : MetricField) (ρ₁ ρ_view ρ_tr ρRay : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (W₁₂ W₂₂ : Set MPt) (f₂₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
    IsIndependentOperatorObjectV2 Λ Q₁₂ → IsIndependentOperatorObjectV2 Λ Q₂₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂) (opToCalibratedAffine Q₂₂) h_tau₂ →
    h_tau₂.base = id →
    IsValidJ6eFixedMarkLegData Λ Q₁₂ Q₂₂ h_tau₂ h_tauInv₂ old₁₂_0 old₂₂_0 tauLeg₂ →
    0 < ρ_tr → ρ_tr ≤ ρ_view → ρ_view ≤ ρ₁ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₁₂) gT hN ρ_view E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine tauLeg₂.srcObj) gT hN ρ_view E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂₂) gT hN ρ_tr E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine tauLeg₂.tgtObj) gT hN ρ_tr E φ ψ →
    IsRayObjectT Λ ST → RayRecoversT ST gT →
    IsRayPullbackAdmissible Λ ST gT hN ρRay E φ ψ →
    IsOpen W₁₂ → (0 : MPt) ∈ W₁₂ → IsOpen W₂₂ → (0 : MPt) ∈ W₂₂ →
    (∀ x ∈ W₁₂, h4HasLocalSkyModuleDataV1 Q₁₂ x ∧
      ∃ (W : Set MPt) (f : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
        W ∈ 𝓝 x ∧ IsOpen W ∧
        (∀ u ∈ W, f1IsConeLocalSystemIso (Q₁₂.coneLocSys u) f1TrivialConeLocalSystem (f u) ∧
          f u ((false, false), false) f1CalibratedConePt = Q₁₂.coneFrame u ∧ Q₁₂.coneFrame u ≠ 0) ∧
        ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun u => f u I z) W) →
    (∀ x ∈ W₂₂, h4HasLocalSkyModuleDataV1 Q₂₂ x ∧
      (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 Q₂₂ u) ∧
      f1IsConeLocalSystemIso (Q₂₂.coneLocSys x) f1TrivialConeLocalSystem (f₂₂ x) ∧
      f₂₂ x ((false, false), false) f1CalibratedConePt = Q₂₂.coneFrame x ∧ Q₂₂.coneFrame x ≠ 0) →
    (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂₂ x I z) W₂₂) →
    ∃ δ > 0, δ ≤ ρ_tr ∧
      ∀ {n₁₁ n₂₁ : ℕ} {α₁ β₁ α₂ β₂ κS : Type}
        [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂] [Fintype κS]
        (Q₁₁ : IndependentOperatorTuple (Fin n₁₁)) (Q₂₁ : IndependentOperatorTuple (Fin n₂₁))
        (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
        (old₂₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₂₁ 0)
        (h_tau₁ : CalibratedAffineHom (Fin n₁₁) (Fin n₂₁))
        (h_tauInv₁ : CalibratedAffineHom (Fin n₂₁) (Fin n₁₁))
        (tauLeg₁ : J6eFixedMarkLegData Λ Q₁₁ Q₂₁),
        IsIndependentOperatorObjectV2 Λ Q₁₁ → IsIndependentOperatorObjectV2 Λ Q₂₁ →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₁) h_tau₁ →
        h_tau₁.base = id →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₂₁) (opToCalibratedAffine Q₁₁) h_tauInv₁ →
        h_tauInv₁.base = id →
        IsValidJ6eFixedMarkLegData Λ Q₁₁ Q₂₁ h_tau₁ h_tauInv₁ old₁₁ old₂₁ tauLeg₁ →
        ∀ (SS : RayTuple κS) (gS : MetricField),
          CalibratedAffineRecovers (opToCalibratedAffine Q₁₁) gS →
          IsRayObjectT Λ SS → RayRecoversT SS gS →
          ∀ (h_CanRf₁ : CalibratedAffineHom (Fin n₁₁) (Fin n₁₂))
            (h_CanRf₂ : CalibratedAffineHom (Fin n₂₁) (Fin n₂₂))
            (F : MPt → MPt) (s : FullSpinGroup.Spin),
            let x₂ := F 0
            ∀ (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) Q₁₂ x₂)
              (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂),
              h_CanRf₁.base = F → h_CanRf₂.base = F →
              ψ x₂ ∈ Metric.ball (0 : Point) δ →
              IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₁₂)
                ρ₁ E φ ψ h_CanRf₁ s →
              IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₂₁) (opToCalibratedAffine Q₂₂)
                ρ_tr E φ ψ h_CanRf₂ s →
              J6eTransportSquare Λ Q₁₁ Q₁₂ Q₂₁ Q₂₂ old₁₁ old₂₁ x₂ old₁₂ old₂₂ ρ₁ ρ_tr E φ ψ s
                tauLeg₁ tauLeg₂ h_CanRf₁ h_CanRf₂

end ProjectiveTwistorEinsteinGerms.Cards
end
