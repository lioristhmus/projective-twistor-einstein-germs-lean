module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# S4 Helper H3c2: Chart-Generic Canonical Calibrated-Affine Naturality
(`T_j_6e_h3c2_chart_generic_can_aff_nat_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`). For a valid `(Can, β)` and a target object `O₂`, and for ANY
admissible canonical normal chart `(g, hN, ρ₀, E, φ, ψ)` of a marked Einstein germ `g` recovered by
both `O₂` and `Can(ℛ(O₂)).Q_can` (not necessarily the chart of `Can(ℛ(O₂))` itself), choose a
uniform `δ` before the source; then every short physical arrow `h : O₁ → O₂` in that chart yields
the pinned arrow `h_CanRf = β(O₁)⁻¹ ; h ; β(O₂)` with literal base `h.base`, physical in the same
chart, together with the calibrated-affine naturality square. Used by `h3c` (Clause 1b) for the
`(Can₂, β₂)` square written in the chart of `Can₁`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3c2: chart-generic pinned calibrated-affine naturality square for `(Can, β)`. -/
def T_j_6e_h3c2_chart_generic_can_aff_nat_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    ∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
      (O₂ : IndependentOperatorTuple ι₂)
      (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
      (g hN : MetricField) (ρ₀ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
      let B₂ := β Λ O₂ root₂ hO₂
      let M₂ := Can Λ B₂.gE B₂.hgE
      let C_O₂ := opToCalibratedAffine O₂
      let C_Qcan₂ := opToCalibratedAffine M₂.Q_can
      IsMarkedEinsteinGerm Λ g →
      CalibratedAffineRecovers C_O₂ g →
      CalibratedAffineRecovers C_Qcan₂ g →
      0 < ρ₀ →
      j6eCalPullbackAdm Λ C_O₂ g hN ρ₀ E φ ψ →
      j6eCalPullbackAdm Λ C_Qcan₂ g hN ρ₀ E φ ψ →
      ∃ δ > 0, δ ≤ ρ₀ ∧
        (∀ x : MPt, ψ x ∈ Metric.ball (0 : Point) δ → φ (ψ x) = x →
          x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
        ∀ {ι₁ α₁ : Type} [Fintype α₁]
          (O₁ : IndependentOperatorTuple ι₁)
          (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
          (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
          (ρ' : ℝ) (h : CalibratedAffineHom ι₁ ι₂) (s : FullSpinGroup.Spin),
          let B₁ := β Λ O₁ root₁ hO₁
          let M₁ := Can Λ B₁.gE B₁.hgE
          let C_O₁ := opToCalibratedAffine O₁
          let C_Qcan₁ := opToCalibratedAffine M₁.Q_can
          let h_CanRf := h4CompAffHom C_O₁ B₁.data.h_betaInv
            (h4CompAffHom C_O₂ h B₂.data.h_beta)
          0 < ρ' → ρ' ≤ ρ₀ →
          IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ' E φ ψ h s →
          ψ (h.base 0) ∈ Metric.ball (0 : Point) δ →
          h_CanRf.base = h.base ∧
          IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ ρ' E φ ψ h_CanRf s ∧
          IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E φ ψ
            (h4CompAffHom C_O₂ h B₂.data.h_beta) s ∧
          IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E φ ψ
            (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf) s ∧
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
            (h4CompAffHom C_O₂ h B₂.data.h_beta, s)
            (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf, s)

end ProjectiveTwistorEinsteinGerms.Cards

end
