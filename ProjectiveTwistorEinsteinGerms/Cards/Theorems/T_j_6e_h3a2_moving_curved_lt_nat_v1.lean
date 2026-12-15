module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3a2: Moving Curved `𝒯_{LT,ray}` Naturality
and Off-Origin `B i w` Flag/Pencil/Infinity-Pair Covariance (Clause 2a)
(`T_j_6e_h3a2_moving_curved_lt_nat_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) proving the complete Clause **(2a)** of
`T_j_6e_shared_beta_naturality_v1` for ANY valid `(Can, β)`:

- Uniform `δ > 0` (`δ ≤ B₂.data.ρ_O`) chosen from `(O₂, root₂, B₂)` BEFORE `O₁, root₁, comp`;
- Pinned calibrated-affine naturality square (`β(O₂) ∘ comp ≃ Can(ℛ(comp)) ∘ β(O₁)`);
- Full curved descended `𝒯_{LT,ray}` moving naturality (`J6SimultaneousNaturality`);
- Full off-origin moving `B i w` flag, optical pencil, and infinity-pair covariance
  (`J6eOffOriginMovingFlagPencilCov`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3a2: complete Clause (2a) of `T_j_6e_shared_beta_naturality_v1`
(pinned calibrated-affine naturality square, curved `𝒯_{LT,ray}` naturality
`J6SimultaneousNaturality`, and off-origin `J6eOffOriginMovingFlagPencilCov`)
for any valid `(Can, β)`. -/
def T_j_6e_h3a2_moving_curved_lt_nat_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    ∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
      (O₂ : IndependentOperatorTuple ι₂)
      (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (hO₂ : IsIndependentOperatorObjectV2 Λ O₂),
      let B₂ := β Λ O₂ root₂ hO₂
      let M₂ := Can Λ B₂.gE B₂.hgE
      let C_O₂ := opToCalibratedAffine O₂
      let C_Qcan₂ := opToCalibratedAffine M₂.Q_can
      ∃ δ > 0, δ ≤ B₂.data.ρ_O ∧
        (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) δ →
          M₂.φ_can (M₂.ψ_can x) = x → x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
        ∀ {ι₁ α₁ : Type} [Fintype α₁]
          (O₁ : IndependentOperatorTuple ι₁)
          (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
          (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
          (comp : OpPhysicalComparison ι₁ ι₂),
          let B₁ := β Λ O₁ root₁ hO₁
          let M₁ := Can Λ B₁.gE B₁.hgE
          let C_O₁ := opToCalibratedAffine O₁
          let C_Qcan₁ := opToCalibratedAffine M₁.Q_can
          IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
            comp.affHom comp.spin →
          M₂.ψ_can (comp.affHom.base 0) ∈ Metric.ball (0 : Point) δ →
          (∃ h_CanRf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can),
            IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂
              B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can h_CanRf comp.spin ∧
            h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
            IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂
              B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
              (h4CompAffHom C_O₂ comp.affHom B₂.data.h_beta) comp.spin ∧
            IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂
              B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
              (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf) comp.spin ∧
            CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
              (h4CompAffHom C_O₂ comp.affHom B₂.data.h_beta, comp.spin)
              (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf, comp.spin)) ∧
          J6SimultaneousNaturality Λ O₁ O₂ B₁.gE B₂.gE
            B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can comp ∧
          J6eOffOriginMovingFlagPencilCov Λ B₁.gE B₂.gE
            M₂.E_can M₂.φ_can M₂.ψ_can comp

end ProjectiveTwistorEinsteinGerms.Cards

end
