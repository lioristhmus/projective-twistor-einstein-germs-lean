module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Pin the actual rooted β naturality square in any specified admissible
target chart; in particular one can apply the second choice in the first
choice's chart. The radius and all target data are selected before the source.
Both β legs and the affine arrow returned by H3c2 are unchanged. -/
def T_j_6e_h3c_actual_beta_square_in_chart_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    ∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
      (O₂ : IndependentOperatorTuple ι₂)
      (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
      (g hN : MetricField) (ρ : ℝ)
      (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
      let B₂ := β Λ O₂ root₂ hO₂
      let M₂ := Can Λ B₂.gE B₂.hgE
      IsMarkedEinsteinGerm Λ g → 0 < ρ →
      j6eCalPullbackAdm Λ (opToCalibratedAffine O₂) g hN ρ E φ ψ →
      j6eCalPullbackAdm Λ (opToCalibratedAffine B₂.data.betaLeg.srcObj) g hN ρ E φ ψ →
      j6eCalPullbackAdm Λ (opToCalibratedAffine M₂.Q_can) g hN ρ E φ ψ →
      j6eCalPullbackAdm Λ (opToCalibratedAffine B₂.data.betaLeg.tgtObj) g hN ρ E φ ψ →
      ∃ δ > 0, δ ≤ ρ ∧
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
          let B₁ := β Λ O₁ root₁ hO₁
          let M₁ := Can Λ B₁.gE B₁.hgE
          let x₂ := f.affHom.base 0
          let h_CanRf := h4CompAffHom (opToCalibratedAffine O₁) B₁.data.h_betaInv
            (h4CompAffHom (opToCalibratedAffine O₂) f.affHom B₂.data.h_beta)
          ψ x₂ ∈ Metric.ball (0 : Point) δ →
          j6eRootSliceAnchoredTo root₁ C1_f →
          j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
          IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ f C1_f C2_f →
          ∃ (h0₁ : (0 : MPt) ∈ M₁.W_can)
            (hy₂ : B₂.data.h_beta.base x₂ ∈ M₂.W_can)
            (_hx₂ : x₂ ∈ M₂.W_can),
            h_CanRf.base = f.affHom.base ∧
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₁.Q_can)
              (opToCalibratedAffine M₂.Q_can) ρ E φ ψ h_CanRf f.spin ∧
            J6eActualNaturalitySquare Λ O₁ O₂ M₁.Q_can M₂.Q_can f root₁ oldO₂_x2
              (M₁.oldQ_can 0 h0₁) ρ E φ ψ B₁.data.h_beta B₂.data.h_beta
              (M₂.oldQ_can (B₂.data.h_beta.base x₂) hy₂) B₁.data.betaLeg B₂.data.betaLeg h_CanRf

end ProjectiveTwistorEinsteinGerms.Cards
end
