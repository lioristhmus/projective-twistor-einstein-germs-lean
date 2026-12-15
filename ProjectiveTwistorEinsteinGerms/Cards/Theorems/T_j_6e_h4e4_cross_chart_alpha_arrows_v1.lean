module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4e4: cross-chart calibrated-affine part of Clause (4a.2) for any valid
germ-invariant `Can` and valid `β`. For a physical arrow `f : O_A → O_B` read in the chart of
`M_readB = Can(β_B.gE)`, the composite `h_CanF_AB = (Can(η_A)⁻¹ ; h_CanRf) ; Can(η_B)` with the
pinned `h_CanRf = β_A⁻¹ ; (f ; β_B)` is a physical arrow `M_gA.Q_can → M_gB.Q_can` read in the chart
of `M_gB = Can(g_B)`, and so are both paths `α_B ∘ f` and `h_CanF_AB ∘ α_A` of the square, which are
germ-equal. Radii `(ρ_gB, δ_src)` depend only on the `B` side. No physicality of `Can(η)` is
assumed: it is derived from the fixed-mark isometry `η_B` and the two canonical normal charts. -/
def T_j_6e_h4e4_cross_chart_alpha_arrows_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    ∀ (Λ : ℂ) {ιB αB : Type} [Fintype ιB] [Fintype αB]
      (O_B : IndependentOperatorTuple ιB)
      (root_B : H4OriginalRootAtEndpointV1 (α := αB) O_B 0)
      (hO_B : IsIndependentOperatorObjectV2 Λ O_B)
      (g_B : MetricField) (hg_B : IsMarkedEinsteinGerm Λ g_B)
      (η_B : MPt → MPt)
      (h_CanEta_B : CalibratedAffineHom
        (Fin (Can Λ (β Λ O_B root_B hO_B).gE (β Λ O_B root_B hO_B).hgE).n_can)
        (Fin (Can Λ g_B hg_B).n_can))
      (h_alpha_B : CalibratedAffineHom ιB (Fin (Can Λ g_B hg_B).n_can)),
      let B_B := β Λ O_B root_B hO_B
      let M_readB := Can Λ B_B.gE B_B.hgE
      let M_gB := Can Λ g_B hg_B
      IsFixedMarkIsometryVia η_B B_B.gE g_B →
      IsCalibratedAffineComparison (opToCalibratedAffine M_readB.Q_can)
        (opToCalibratedAffine M_gB.Q_can) h_CanEta_B →
      h_CanEta_B.base =ᶠ[𝓝 (0 : MPt)] η_B →
      h_alpha_B = h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B →
      IsCalibratedAffineComparison (opToCalibratedAffine O_B) (opToCalibratedAffine M_gB.Q_can) h_alpha_B →
      ∃ (ρ_gB δ_src : ℝ), 0 < ρ_gB ∧ ρ_gB ≤ M_gB.ρ_can ∧ 0 < δ_src ∧ δ_src ≤ B_B.data.ρ_O ∧
        δ_src ≤ ρ_gB ∧
        ∀ {ιA αA : Type} [Fintype ιA] [Fintype αA]
          (O_A : IndependentOperatorTuple ιA)
          (root_A : H4OriginalRootAtEndpointV1 (α := αA) O_A 0)
          (hO_A : IsIndependentOperatorObjectV2 Λ O_A)
          (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm Λ g_A)
          (h_CanEta_A : CalibratedAffineHom
            (Fin (Can Λ (β Λ O_A root_A hO_A).gE (β Λ O_A root_A hO_A).hgE).n_can)
            (Fin (Can Λ g_A hg_A).n_can))
          (h_CanEtaInv_A : CalibratedAffineHom (Fin (Can Λ g_A hg_A).n_can)
            (Fin (Can Λ (β Λ O_A root_A hO_A).gE (β Λ O_A root_A hO_A).hgE).n_can))
          (h_alpha_A : CalibratedAffineHom ιA (Fin (Can Λ g_A hg_A).n_can))
          (f : OpPhysicalComparison ιA ιB),
          let B_A := β Λ O_A root_A hO_A
          let M_readA := Can Λ B_A.gE B_A.hgE
          let M_gA := Can Λ g_A hg_A
          IsCalibratedAffineComparison (opToCalibratedAffine M_readA.Q_can)
            (opToCalibratedAffine M_gA.Q_can) h_CanEta_A →
          IsCalibratedAffineComparison (opToCalibratedAffine M_gA.Q_can)
            (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A →
          (h_CanEtaInv_A.base ∘ h_CanEta_A.base) =ᶠ[𝓝 (0 : MPt)] id →
          h_alpha_A = h4CompAffHom (opToCalibratedAffine M_readA.Q_can) B_A.data.h_beta h_CanEta_A →
          IsCalibratedAffineComparison (opToCalibratedAffine O_A) (opToCalibratedAffine M_gA.Q_can) h_alpha_A →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_A) (opToCalibratedAffine O_B)
            B_B.data.ρ_O M_readB.E_can M_readB.φ_can M_readB.ψ_can f.affHom f.spin →
          M_readB.ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_src →
          ∃ (h_CanRf : CalibratedAffineHom (Fin M_readA.n_can) (Fin M_readB.n_can))
            (h_CanF_AB : CalibratedAffineHom (Fin M_gA.n_can) (Fin M_gB.n_can)),
            h_CanRf.base =ᶠ[𝓝 (0 : MPt)] f.affHom.base ∧
            h_CanF_AB.base =ᶠ[𝓝 (0 : MPt)]
              (fun u => η_B (f.affHom.base (h_CanEtaInv_A.base u))) ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine M_gA.Q_can) (opToCalibratedAffine M_gB.Q_can)
              (h_CanF_AB, f.spin)
              (h4CompAffHom (opToCalibratedAffine M_readB.Q_can)
                (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A h_CanRf)
                h_CanEta_B, f.spin) ∧
            h_alpha_B.base (f.affHom.base 0) ∈ M_gB.W_can ∧
            M_gB.ψ_can (h_alpha_B.base (f.affHom.base 0)) = M_readB.ψ_can (f.affHom.base 0) ∧
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M_gA.Q_can)
              (opToCalibratedAffine M_gB.Q_can) ρ_gB M_gB.E_can M_gB.φ_can M_gB.ψ_can
              h_CanF_AB f.spin ∧
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_A)
              (opToCalibratedAffine M_gB.Q_can) ρ_gB M_gB.E_can M_gB.φ_can M_gB.ψ_can
              (h4CompAffHom (opToCalibratedAffine O_B) f.affHom h_alpha_B) f.spin ∧
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_A)
              (opToCalibratedAffine M_gB.Q_can) ρ_gB M_gB.E_can M_gB.φ_can M_gB.ψ_can
              (h4CompAffHom (opToCalibratedAffine M_gA.Q_can) h_alpha_A h_CanF_AB) f.spin ∧
            CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O_A)
              (opToCalibratedAffine M_gB.Q_can)
              (h4CompAffHom (opToCalibratedAffine O_B) f.affHom h_alpha_B, f.spin)
              (h4CompAffHom (opToCalibratedAffine M_gA.Q_can) h_alpha_A h_CanF_AB, f.spin)

end ProjectiveTwistorEinsteinGerms.Cards

end
