module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4a: Clause (4a.1) of `T_j_6e_shared_beta_naturality_v1` verbatim for any valid germ-invariant `Can` and valid `β`: general source-side `α_A = Can(η_A) ∘ β_{O_A}` with `J6SourceSideAlphaComparison`, unpacked fixed-mark legs and `J6eFixedMarkLegComp`, across all `Λ : ℂ`. -/
def T_j_6e_h4a_source_alpha_factorization_v1 : Prop :=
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
    (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
          (O_A : IndependentOperatorTuple ι)
          (root_A : H4OriginalRootAtEndpointV1 (α := α) O_A 0)
          (hO_A : IsIndependentOperatorObjectV2 Λ O_A)
          (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm Λ g_A),
        let B_A := β Λ O_A root_A hO_A
        let M_read := Can Λ B_A.gE B_A.hgE
        let M_gA := Can Λ g_A hg_A
        let C_A := opToCalibratedAffine O_A
        let C_Qread := opToCalibratedAffine M_read.Q_can
        let C_QgA := opToCalibratedAffine M_gA.Q_can
        germPlusRecord Λ B_A.gE = germPlusRecord Λ g_A →
        germMinusRecord Λ B_A.gE = germMinusRecord Λ g_A →
        ∃ (η_A : MPt → MPt)
          (h_CanEta : CalibratedAffineHom (Fin M_read.n_can) (Fin M_gA.n_can))
          (h_CanEtaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin M_read.n_can))
          (h_alpha : CalibratedAffineHom ι (Fin M_gA.n_can))
          (h_alphaInv : CalibratedAffineHom (Fin M_gA.n_can) ι)
          (canEtaLeg : J6eFixedMarkLegData Λ M_read.Q_can M_gA.Q_can)
          (alphaLeg : J6eFixedMarkLegData Λ O_A M_gA.Q_can)
          (h0_r : (0 : MPt) ∈ M_read.W_can) (h0_g : (0 : MPt) ∈ M_gA.W_can),
          IsFixedMarkIsometryVia η_A B_A.gE g_A ∧
          J6SourceSideAlphaComparison Λ O_A (fun _ : MPt => (0 : MPt)) root_A.atlas B_A.gE g_A ∧
          -- Exact factorization α_A = Can(η_A) ∘ β_{O_A} from THAT EXACT SAME B_A!
          IsCalibratedAffineComparison C_Qread C_QgA h_CanEta ∧ h_CanEta.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
          IsCalibratedAffineComparison C_QgA C_Qread h_CanEtaInv ∧
          (h_CanEtaInv.base ∘ h_CanEta.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          (h_CanEta.base ∘ h_CanEtaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_Qread C_Qread
            (h4CompAffHom C_QgA h_CanEta h_CanEtaInv) (idCalibratedAffineHom C_Qread) ∧
          CalibratedAffineComparisonGermEq C_QgA C_QgA
            (h4CompAffHom C_Qread h_CanEtaInv h_CanEta) (idCalibratedAffineHom C_QgA) ∧
          h_alpha = h4CompAffHom C_Qread B_A.data.h_beta h_CanEta ∧
          IsCalibratedAffineComparison C_A C_QgA h_alpha ∧ h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
          IsCalibratedAffineComparison C_QgA C_A h_alphaInv ∧
          (h_alphaInv.base ∘ h_alpha.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          (h_alpha.base ∘ h_alphaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_A C_A
            (h4CompAffHom C_QgA h_alpha h_alphaInv) (idCalibratedAffineHom C_A) ∧
          CalibratedAffineComparisonGermEq C_QgA C_QgA
            (h4CompAffHom C_A h_alphaInv h_alpha) (idCalibratedAffineHom C_QgA) ∧
          IsValidJ6eFixedMarkLegData Λ M_read.Q_can M_gA.Q_can h_CanEta h_CanEtaInv
            (M_read.oldQ_can 0 h0_r) (M_gA.oldQ_can 0 h0_g) canEtaLeg ∧
          IsValidJ6eFixedMarkLegData Λ O_A M_gA.Q_can h_alpha h_alphaInv
            root_A (M_gA.oldQ_can 0 h0_g) alphaLeg ∧
          J6eFixedMarkLegComp Λ O_A M_read.Q_can M_gA.Q_can root_A (M_gA.oldQ_can 0 h0_g)
            B_A.data.betaLeg canEtaLeg alphaLeg)

end ProjectiveTwistorEinsteinGerms.Cards

end
