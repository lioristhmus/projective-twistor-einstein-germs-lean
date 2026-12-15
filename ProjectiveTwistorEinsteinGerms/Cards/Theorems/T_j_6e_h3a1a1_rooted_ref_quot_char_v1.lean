module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3a1a1: Rooted-Reference Quotient Characterisation
(`T_j_6e_h3a1a1_rooted_ref_quot_char_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`; single public proposition;
`set_option autoImplicit false`). For a rooted operator reference `d` and any calibrated-affine base arrow `h0` whose composite with the reference charts is germ-equal to `d`, the class of `(h0, spin d)` in `J6eQCalAff` equals the class of `q` iff `q` composed with the reference charts is germ-equal to `d`; and this class is constant on `J6eCommonRefOpEquiv`-classes. Split out of `S_j_6e_h3a1a_rooted_op_quot_equiv_v1_v1`
to keep each compiled proof within the resource limits.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3a1a1: class of a rooted reference in `J6eQCalAff` (characterisation and well-definedness). -/
def T_j_6e_h3a1a1_rooted_ref_quot_char_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x},
    IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
    (∀ (d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) (q : J6eCalAffArrow O₁ O₂ ρ E φ ψ)
      (h0 : CalibratedAffineHom ι₁ ι₂)
      (h0spec : (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h0 d.1.2.2.2.2.2.2.2.2.spin ∧
      h0.base 0 = d.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 h0)
          d.1.2.2.2.2.2.2.2.1, d.1.2.2.2.2.2.2.2.2.spin))),
      (Quot.mk (J6eCalAffGermRel O₁ O₂ ρ E φ ψ) ⟨(h0, d.1.2.2.2.2.2.2.2.2.spin), h0spec.1⟩ =
          Quot.mk _ q) ↔
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
          (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom (opToCalibratedAffine O₂)
            (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 q.1.1)
            d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
    (∀ (d1 d2 : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) (h1 h2 : CalibratedAffineHom ι₁ ι₂)
      (h1spec : (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h1 d1.1.2.2.2.2.2.2.2.2.spin ∧
      h1.base 0 = d1.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
        (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d1.1.2.2.2.2.2.2.1 h1)
          d1.1.2.2.2.2.2.2.2.1, d1.1.2.2.2.2.2.2.2.2.spin)))
      (h2spec : (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h2 d2.1.2.2.2.2.2.2.2.2.spin ∧
      h2.base 0 = d2.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d2.1.2.2.1) (opToCalibratedAffine d2.1.2.2.2.1)
        (d2.1.2.2.2.2.2.2.2.2.affHom, d2.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d2.1.2.2.2.2.2.2.1 h2)
          d2.1.2.2.2.2.2.2.2.1, d2.1.2.2.2.2.2.2.2.2.spin))),
      J6eCommonRefOpEquiv Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂ d1 d2 →
      Quot.mk (J6eCalAffGermRel O₁ O₂ ρ E φ ψ) ⟨(h1, d1.1.2.2.2.2.2.2.2.2.spin), h1spec.1⟩ =
        Quot.mk (J6eCalAffGermRel O₁ O₂ ρ E φ ψ) ⟨(h2, d2.1.2.2.2.2.2.2.2.2.spin), h2spec.1⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
