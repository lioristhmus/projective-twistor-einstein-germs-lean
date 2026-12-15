module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3a1a3: Every Calibrated-Affine Arrow Lifts to a Rooted Reference
(`T_j_6e_h3a1a3_rooted_ref_lift_exists_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`; single public proposition;
`set_option autoImplicit false`). Every short calibrated-affine physical arrow `q` is represented by a guarded rooted operator reference `d` whose chart composite of `q` is germ-equal to `d` (surjectivity of the quotient map). Split out of `S_j_6e_h3a1a_rooted_op_quot_equiv_v1_v1`
to keep each compiled proof within the resource limits.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3a1a3: every short calibrated-affine arrow lifts to a guarded rooted operator reference. -/
def T_j_6e_h3a1a3_rooted_ref_lift_exists_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ W_beta : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x},
    IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
    IsOpen W_beta →
    (∀ x ∈ W_beta, h4HasLocalSkyModuleDataV1 O₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u)) →
    (∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W_beta,
        f1IsConeLocalSystemIso (O₂.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
        f_O x ((false, false), false) f1CalibratedConePt = O₂.coneFrame x ∧
        O₂.coneFrame x ≠ 0) ∧
      (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_O x I z) W_beta)) →
    (∀ x, ψ x ∈ Metric.ball (0 : Point) ρ → φ (ψ x) = x → x ∈ W₂ ∧ x ∈ W_beta) →
    ∀ q : J6eCalAffArrow O₁ O₂ ρ E φ ψ,
      ∃ d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂,
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
          (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom (opToCalibratedAffine O₂)
            (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 q.1.1)
            d.1.2.2.2.2.2.2.2.1, q.1.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
