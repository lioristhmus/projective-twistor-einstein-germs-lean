module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3a1a2: Germ-Equal Base Arrows Give Common-Refinement Equivalence
(`T_j_6e_h3a1a2_rooted_ref_germ_inj_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`; single public proposition;
`set_option autoImplicit false`). Two guarded rooted operator references whose base calibrated-affine arrows are germ-equal are `J6eCommonRefOpEquiv`-equivalent (injectivity of the quotient map). Split out of `S_j_6e_h3a1a_rooted_op_quot_equiv_v1_v1`
to keep each compiled proof within the resource limits.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3a1a2: rooted references with germ-equal base arrows are common-refinement equivalent. -/
def T_j_6e_h3a1a2_rooted_ref_germ_inj_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ W_beta : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x},
    IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
    (∀ x ∈ W_beta, h4HasLocalSkyModuleDataV1 O₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u)) →
    (∀ x, ψ x ∈ Metric.ball (0 : Point) ρ → φ (ψ x) = x → x ∈ W₂ ∧ x ∈ W_beta) →
    ∀ (d1 d2 : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) (h1_O h2_O : CalibratedAffineHom ι₁ ι₂),
      (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h1_O d1.1.2.2.2.2.2.2.2.2.spin ∧
      h1_O.base 0 = d1.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
        (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d1.1.2.2.2.2.2.2.1 h1_O)
          d1.1.2.2.2.2.2.2.2.1, d1.1.2.2.2.2.2.2.2.2.spin)) →
      (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h2_O d2.1.2.2.2.2.2.2.2.2.spin ∧
      h2_O.base 0 = d2.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d2.1.2.2.1) (opToCalibratedAffine d2.1.2.2.2.1)
        (d2.1.2.2.2.2.2.2.2.2.affHom, d2.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d2.1.2.2.2.2.2.2.1 h2_O)
          d2.1.2.2.2.2.2.2.2.1, d2.1.2.2.2.2.2.2.2.2.spin)) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        (h1_O, d1.1.2.2.2.2.2.2.2.2.spin) (h2_O, d2.1.2.2.2.2.2.2.2.2.spin) →
      J6eCommonRefOpEquiv Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂ d1 d2

end ProjectiveTwistorEinsteinGerms.Cards

end
