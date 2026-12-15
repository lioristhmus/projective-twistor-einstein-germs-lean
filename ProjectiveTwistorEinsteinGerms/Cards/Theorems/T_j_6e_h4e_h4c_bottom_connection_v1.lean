module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_h4c_path_witnesses_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The H4c bottom construction at the actual H4e4 arrow. Both radii are uniform in the source. -/
def T_j_6e_h4e_h4c_bottom_connection_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
    (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    (∀ (Λ : ℂ) {ιB αB : Type} [Fintype ιB] [Fintype αB]
          (O_B : IndependentOperatorTuple ιB)
          (root_B : H4OriginalRootAtEndpointV1 (α := αB) O_B 0)
          (hO_B : IsIndependentOperatorObjectV2 Λ O_B)
          (g_B : MetricField) (hg_B : IsMarkedEinsteinGerm Λ g_B)
          (η_B : MPt → MPt)
          (h_CanEta_B : CalibratedAffineHom
            (Fin (Can Λ (β Λ O_B root_B hO_B).gE (β Λ O_B root_B hO_B).hgE).n_can)
            (Fin (Can Λ g_B hg_B).n_can))
          (h_alpha_B : CalibratedAffineHom ιB (Fin (Can Λ g_B hg_B).n_can))
          (h_alphaInv_B : CalibratedAffineHom (Fin (Can Λ g_B hg_B).n_can) ιB)
          (alphaLeg_B : J6eFixedMarkLegData Λ O_B (Can Λ g_B hg_B).Q_can),
        let B_B := β Λ O_B root_B hO_B
        let M_readB := Can Λ B_B.gE B_B.hgE
        let M_gB := Can Λ g_B hg_B
        IsFixedMarkIsometryVia η_B B_B.gE g_B →
        IsCalibratedAffineComparison (opToCalibratedAffine M_readB.Q_can)
          (opToCalibratedAffine M_gB.Q_can) h_CanEta_B →
        h_CanEta_B.base =ᶠ[𝓝 (0 : MPt)] η_B →
        h_alpha_B = h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B →
        IsCalibratedAffineComparison (opToCalibratedAffine O_B) (opToCalibratedAffine M_gB.Q_can) h_alpha_B →
        IsCalibratedAffineComparison (opToCalibratedAffine M_gB.Q_can) (opToCalibratedAffine O_B) h_alphaInv_B →
        (∃ h0_gB : (0 : MPt) ∈ M_gB.W_can,
          IsValidJ6eFixedMarkLegData Λ O_B M_gB.Q_can h_alpha_B h_alphaInv_B
            root_B (M_gB.oldQ_can 0 h0_gB) alphaLeg_B) →
        -- Optional target control is supplied before choosing the two uniform radii.
        ∀ ρcap : ℝ, 0 < ρcap →
        ∃ (ρ_gB δ_src : ℝ), 0 < ρ_gB ∧ ρ_gB ≤ M_gB.ρ_can ∧ ρ_gB ≤ ρcap ∧ 0 < δ_src ∧ δ_src ≤ B_B.data.ρ_O ∧ δ_src ≤ ρ_gB ∧
          ∀ {ιA αA γ₁ γ₂ αB' : Type} [Fintype ιA] [Fintype αA] [Fintype γ₁] [Fintype γ₂] [Fintype αB']
            (O_A : IndependentOperatorTuple ιA)
            (root_A : H4OriginalRootAtEndpointV1 (α := αA) O_A 0)
            (hO_A : IsIndependentOperatorObjectV2 Λ O_A)
            (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm Λ g_A)
            (η_A : MPt → MPt)
            (h_CanEta_A : CalibratedAffineHom
              (Fin (Can Λ (β Λ O_A root_A hO_A).gE (β Λ O_A root_A hO_A).hgE).n_can)
              (Fin (Can Λ g_A hg_A).n_can))
            (h_CanEtaInv_A : CalibratedAffineHom (Fin (Can Λ g_A hg_A).n_can)
              (Fin (Can Λ (β Λ O_A root_A hO_A).gE (β Λ O_A root_A hO_A).hgE).n_can))
            (h_alpha_A : CalibratedAffineHom ιA (Fin (Can Λ g_A hg_A).n_can))
            (h_alphaInv_A : CalibratedAffineHom (Fin (Can Λ g_A hg_A).n_can) ιA)
            (alphaLeg_A : J6eFixedMarkLegData Λ O_A (Can Λ g_A hg_A).Q_can)
            (f : OpPhysicalComparison ιA ιB)
            (oldOB_x2 : H4OriginalRootAtEndpointV1 (α := αB') O_B (f.affHom.base 0))
            {rA : MPt → ιA → H3ModQ → Prop} {rB : MPt → ιB → H3ModQ → Prop}
            (CA_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O_A)
              (fun _ => (0 : MPt)) rA)
            (CB_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O_B)
              (fun _ => f.affHom.base 0) rB),
            let B_A := β Λ O_A root_A hO_A
            let M_readA := Can Λ B_A.gE B_A.hgE
            let M_gA := Can Λ g_A hg_A
            IsFixedMarkIsometryVia η_A B_A.gE g_A →
            IsCalibratedAffineComparison (opToCalibratedAffine M_readA.Q_can)
              (opToCalibratedAffine M_gA.Q_can) h_CanEta_A →
            IsCalibratedAffineComparison (opToCalibratedAffine M_gA.Q_can)
              (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A →
            h_CanEta_A.base =ᶠ[𝓝 (0 : MPt)] η_A →
            (h_CanEtaInv_A.base ∘ h_CanEta_A.base) =ᶠ[𝓝 (0 : MPt)] id →
            CalibratedAffineComparisonGermEq (opToCalibratedAffine M_readA.Q_can)
              (opToCalibratedAffine M_readA.Q_can)
              (h4CompAffHom (opToCalibratedAffine M_gA.Q_can) h_CanEta_A h_CanEtaInv_A)
              (idCalibratedAffineHom (opToCalibratedAffine M_readA.Q_can)) →
            h_alpha_A = h4CompAffHom (opToCalibratedAffine M_readA.Q_can) B_A.data.h_beta h_CanEta_A →
            IsCalibratedAffineComparison (opToCalibratedAffine O_A) (opToCalibratedAffine M_gA.Q_can) h_alpha_A →
            IsCalibratedAffineComparison (opToCalibratedAffine M_gA.Q_can) (opToCalibratedAffine O_A) h_alphaInv_A →
            (∃ h0_gA : (0 : MPt) ∈ M_gA.W_can,
              IsValidJ6eFixedMarkLegData Λ O_A M_gA.Q_can h_alpha_A h_alphaInv_A
                root_A (M_gA.oldQ_can 0 h0_gA) alphaLeg_A) →
            M_readB.ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_src →
            j6eRootSliceAnchoredTo root_A CA_f →
            j6eRootSliceAnchoredTo oldOB_x2 CB_f →
            IsRootedOpPhysicalComparisonV1 O_A O_B B_B.data.ρ_O M_readB.E_can M_readB.φ_can M_readB.ψ_can
              f CA_f CB_f →
            ∃ (h_CanRf : CalibratedAffineHom (Fin M_readA.n_can) (Fin M_readB.n_can))
              (h_CanF_AB : CalibratedAffineHom (Fin M_gA.n_can) (Fin M_gB.n_can))
              (h0_gA : (0 : MPt) ∈ M_gA.W_can)
              (hy2 : h_alpha_B.base (f.affHom.base 0) ∈ M_gB.W_can),
              h_CanRf.base =ᶠ[𝓝 (0 : MPt)] f.affHom.base ∧
              h_CanF_AB.base =ᶠ[𝓝 (0 : MPt)]
                (fun u => η_B (f.affHom.base (h_CanEtaInv_A.base u))) ∧
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine M_gA.Q_can) (opToCalibratedAffine M_gB.Q_can)
                (h_CanF_AB, f.spin)
                (h4CompAffHom (opToCalibratedAffine M_readB.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A h_CanRf)
                  h_CanEta_B, f.spin) ∧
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
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O_A) (opToCalibratedAffine M_gB.Q_can)
                (h4CompAffHom (opToCalibratedAffine O_B) f.affHom h_alpha_B, f.spin)
                (h4CompAffHom (opToCalibratedAffine M_gA.Q_can) h_alpha_A h_CanF_AB, f.spin) ∧
              j6eH4cEtaBottomData Λ O_A M_gA.Q_can M_gB.Q_can root_A (M_gA.oldQ_can 0 h0_gA)
                h_alpha_A alphaLeg_A ρ_gB M_gB.E_can M_gB.φ_can M_gB.ψ_can h_CanF_AB f.spin
                (h_alpha_B.base (f.affHom.base 0)) (M_gB.oldQ_can (h_alpha_B.base (f.affHom.base 0)) hy2))

end ProjectiveTwistorEinsteinGerms.Cards

end
