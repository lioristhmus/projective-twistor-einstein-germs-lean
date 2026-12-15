module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_h4c_path_witnesses_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Construct the full rooted upper witness of the exact H4c square on its common target radius. Its incoming radius is chosen uniformly before the source. -/
def T_j_6e_h4e_h4c_rooted_upper_path_v1 : Prop :=
  ∀ (Λ : ℂ) {ι₂ κ₂ α₂₀ β₂₀ : Type} [Fintype ι₂] [Fintype α₂₀] [Fintype β₂₀]
    (O₂ : IndependentOperatorTuple ι₂) (Q₂ : IndependentOperatorTuple κ₂)
    (root₂ : H4OriginalRootAtEndpointV1 (α := α₂₀) O₂ 0)
    (oldQ₂₀ : H4OriginalRootAtEndpointV1 (α := β₂₀) Q₂ 0)
    (h_leg₂ : CalibratedAffineHom ι₂ κ₂) (h_leg₂Inv : CalibratedAffineHom κ₂ ι₂)
    (L₂ : J6eFixedMarkLegData Λ O₂ Q₂)
    (g_read hN_read : MetricField) (ρ_read : ℝ)
    (E_read : Point → Matrix Index Index ℂ) (φ_read ψ_read : Point → Point)
    (g₂ hN₂ : MetricField) (ρ₂ : ℝ)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (W_Q₂ : Set MPt),
    IsIndependentOperatorObjectV2 Λ O₂ → IsIndependentOperatorObjectV2 Λ Q₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine Q₂) h_leg₂ →
    IsValidJ6eFixedMarkLegData Λ O₂ Q₂ h_leg₂ h_leg₂Inv root₂ oldQ₂₀ L₂ →
    IsOpen W_Q₂ → (0 : MPt) ∈ W_Q₂ →
    (∀ y ∈ W_Q₂, h4HasLocalSkyModuleDataV1 Q₂ y ∧ (∀ᶠ u in 𝓝 y, h4MovingAffineClockAtV1 Q₂ u)) →
    CalibratedAffineRecovers (opToCalibratedAffine L₂.srcObj) g_read →
    CalibratedAffineRecovers (opToCalibratedAffine L₂.tgtObj) g₂ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine L₂.srcObj) g_read hN_read ρ_read E_read φ_read ψ_read →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine L₂.tgtObj) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
    (∀ {ι : Type} {O : IndependentOperatorTuple ι} {gO : MetricField},
      IsIndependentOperatorObjectV2 Λ O → IsMarkedEinsteinGerm Λ gO → CalibratedAffineRecovers (opToCalibratedAffine O) gO →
      ∀ (s : FullSpinGroup.Spin) (b : MPt → MPt),
        ∀ {m : ℕ} (O_b : IndependentOperatorTuple (Fin m))
          (h_from : CalibratedAffineHom (Fin m) ι) (h₁ h₂ : CalibratedAffineHom (Fin m) (Fin L₂.n)),
          IsIndependentOperatorObjectV2 Λ O_b →
          IsCalibratedAffineComparison (opToCalibratedAffine O_b) (opToCalibratedAffine O) h_from →
          h_from.base = id →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_b) (opToCalibratedAffine L₂.tgtObj)
            ρ₂ E₂ φ₂ ψ₂ h₁ s →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_b) (opToCalibratedAffine L₂.tgtObj)
            ρ₂ E₂ φ₂ ψ₂ h₂ s →
          h₁.base = b → h₂.base = b →
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O_b) (opToCalibratedAffine L₂.tgtObj) h₁ h₂) →
    ∃ δ > 0,
      ∀ {ι₁ α₁ γ₁ γ₂ α₂' β₂' : Type} [Fintype ι₁] [Fintype α₁] [Fintype γ₁] [Fintype γ₂] [Fintype α₂'] [Fintype β₂']
        (O₁ : IndependentOperatorTuple ι₁)
        (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
        (f : OpPhysicalComparison ι₁ ι₂)
        (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
        (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂') Q₂ (h_leg₂.base (f.affHom.base 0)))
        {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
        (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁) (fun _ => (0 : MPt)) r1)
        (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂) (fun _ => f.affHom.base 0) r2)
        (ρ_init : ℝ) (g₁ : MetricField),
        IsIndependentOperatorObjectV2 Λ O₁ →
        IsMarkedEinsteinGerm Λ g₁ → CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
        ψ_read (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ →
        j6eRootSliceAnchoredTo root₁ C1_f →
        j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
        IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ_init E_read φ_read ψ_read f C1_f C2_f →
        ψ₂ (h_leg₂.base (f.affHom.base 0)) = ψ_read (f.affHom.base 0) →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂) ρ₂ E₂ φ₂ ψ₂
          (h4CompAffHom (opToCalibratedAffine O₂) f.affHom h_leg₂) f.spin →
        j6eH4cEtaTopData Λ O₁ O₂ Q₂ f root₁ oldO₂_x2 ρ₂ E₂ φ₂ ψ₂ h_leg₂ oldQ₂_y2 L₂

end ProjectiveTwistorEinsteinGerms.Cards

end
