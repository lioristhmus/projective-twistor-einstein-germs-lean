module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4: exact Clause (4) of `T_j_6e_shared_beta_naturality_v1` for ANY valid
germ-invariant canonical model assignment `Can` and ANY valid objectwise comparison assignment
`β` (the hypotheses are exactly Clause (0) of the target, supplied by H1 and H2(4)):
(4a.1) source-side `α_A = Can(η_A) ∘ β_{O_A}`, (4a.2) its moving naturality under source-side
arrows, (4a.3) simultaneous finite source-side diagrams, and (4b) the wiring onto one shared
`(P, pick)` for `pick.operator` and both directions of the Theorem 9.10 counit, across all
`Λ : ℂ` (including `Λ = 0`). -/
def T_j_6e_h4_shared_source_alpha_and_counit_v1 : Prop :=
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
    (-- (4a.1) General source-side α_A = Can(η_A) ∘ β_{O_A} from the SAME (Can, β) with S2 comp
     ((∀ (Λ : ℂ) {ι α : Type} [Fintype α]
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
            B_A.data.betaLeg canEtaLeg alphaLeg) ∧
      -- (4a.2) Source-side moving naturality commuting α_A, α_B with η_A, η_B and f : O_A → O_B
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
        -- Uniform (ρ_gB, δ_src) chosen BEFORE O_A, g_A, α_A, f!
        ∃ (ρ_gB δ_src : ℝ), 0 < ρ_gB ∧ ρ_gB ≤ M_gB.ρ_can ∧ 0 < δ_src ∧ δ_src ≤ B_B.data.ρ_O ∧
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
              J6eActualNaturalitySquare Λ O_A O_B M_gA.Q_can M_gB.Q_can
                f root_A oldOB_x2 (M_gA.oldQ_can 0 h0_gA)
                ρ_gB M_gB.E_can M_gB.φ_can M_gB.ψ_can
                h_alpha_A h_alpha_B
                (M_gB.oldQ_can (h_alpha_B.base (f.affHom.base 0)) hy2)
                alphaLeg_A alphaLeg_B h_CanF_AB) ∧
      -- (4a.3) Simultaneous finite source-side diagram naturality for v ↦ α v = Can(η v) ∘ β(O v)
      (∀ (Λ : ℂ) {V E : Type} [Fintype V] [Fintype E]
          (src tgt : E → V)
          (ι : V → Type) [∀ v : V, Fintype (ι v)]
          (α_r : V → Type) [∀ v : V, Fintype (α_r v)]
          (O : ∀ v : V, IndependentOperatorTuple (ι v))
          (root : ∀ v : V, H4OriginalRootAtEndpointV1 (α := α_r v) (O v) 0)
          (hO : ∀ v : V, IsIndependentOperatorObjectV2 Λ (O v))
          (g : V → MetricField) (hg : ∀ v : V, IsMarkedEinsteinGerm Λ (g v))
          (η : V → MPt → MPt)
          (h_CanEta : ∀ v : V, CalibratedAffineHom
            (Fin (Can Λ (β Λ (O v) (root v) (hO v)).gE (β Λ (O v) (root v) (hO v)).hgE).n_can)
            (Fin (Can Λ (g v) (hg v)).n_can))
          (h_CanEtaInv : ∀ v : V, CalibratedAffineHom
            (Fin (Can Λ (g v) (hg v)).n_can)
            (Fin (Can Λ (β Λ (O v) (root v) (hO v)).gE (β Λ (O v) (root v) (hO v)).hgE).n_can))
          (h_alpha : ∀ v : V, CalibratedAffineHom (ι v) (Fin (Can Λ (g v) (hg v)).n_can))
          (h_alphaInv : ∀ v : V, CalibratedAffineHom (Fin (Can Λ (g v) (hg v)).n_can) (ι v))
          (alphaLeg : ∀ v : V, J6eFixedMarkLegData Λ (O v) (Can Λ (g v) (hg v)).Q_can),
        let B : ∀ v : V, J6eObjectBetaEntry Λ (O v) (root v) Can :=
          fun v => β Λ (O v) (root v) (hO v)
        let M_r : V → J6eCanonicalModelData Λ := fun v => Can Λ (B v).gE (B v).hgE
        let M_g : V → J6eCanonicalModelData Λ := fun v => Can Λ (g v) (hg v)
        (∀ v : V,
          IsFixedMarkIsometryVia (η v) (B v).gE (g v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (M_r v).Q_can)
            (opToCalibratedAffine (M_g v).Q_can) (h_CanEta v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (M_g v).Q_can)
            (opToCalibratedAffine (M_r v).Q_can) (h_CanEtaInv v) ∧
          (h_CanEta v).base =ᶠ[𝓝 (0 : MPt)] (η v) ∧
          ((h_CanEtaInv v).base ∘ (h_CanEta v).base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine (M_r v).Q_can)
            (opToCalibratedAffine (M_r v).Q_can)
            (h4CompAffHom (opToCalibratedAffine (M_g v).Q_can) (h_CanEta v) (h_CanEtaInv v))
            (idCalibratedAffineHom (opToCalibratedAffine (M_r v).Q_can)) ∧
          h_alpha v = h4CompAffHom (opToCalibratedAffine (M_r v).Q_can) (B v).data.h_beta (h_CanEta v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (O v))
            (opToCalibratedAffine (M_g v).Q_can) (h_alpha v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (M_g v).Q_can)
            (opToCalibratedAffine (O v)) (h_alphaInv v) ∧
          ∃ h0_g : (0 : MPt) ∈ (M_g v).W_can,
            IsValidJ6eFixedMarkLegData Λ (O v) (M_g v).Q_can (h_alpha v) (h_alphaInv v)
              (root v) ((M_g v).oldQ_can 0 h0_g) (alphaLeg v)) →
        ∃ (ρ_g δ_src_diag : V → ℝ),
          (∀ v : V, 0 < ρ_g v ∧ ρ_g v ≤ (M_g v).ρ_can ∧ 0 < δ_src_diag v ∧ δ_src_diag v ≤ (B v).data.ρ_O) ∧
          ∀ (h_e : ∀ e : E, CalibratedAffineHom (ι (src e)) (ι (tgt e)))
            (s_e : E → FullSpinGroup.Spin),
            (∀ e : E,
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (O (tgt e)))
                ((B (tgt e)).data.ρ_O) ((M_r (tgt e)).E_can) ((M_r (tgt e)).φ_can) ((M_r (tgt e)).ψ_can)
                (h_e e) (s_e e) ∧
              (M_r (tgt e)).ψ_can ((h_e e).base 0) ∈ Metric.ball (0 : Point) (δ_src_diag (tgt e))) →
            ∃ h_CanFe : ∀ e : E,
                CalibratedAffineHom (Fin (M_g (src e)).n_can) (Fin (M_g (tgt e)).n_can),
              (∀ e : E,
                IsCalibratedAffinePhysicalArrow
                  (opToCalibratedAffine (M_g (src e)).Q_can) (opToCalibratedAffine (M_g (tgt e)).Q_can)
                  (ρ_g (tgt e)) ((M_g (tgt e)).E_can) ((M_g (tgt e)).φ_can) ((M_g (tgt e)).ψ_can)
                  (h_CanFe e) (s_e e) ∧
                (h_CanFe e).base =ᶠ[𝓝 (0 : MPt)]
                  (fun u => η (tgt e) ((h_e e).base ((h_CanEtaInv (src e)).base u))) ∧
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (M_g (tgt e)).Q_can)
                  (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (h_alpha (tgt e)), s_e e)
                  (h4CompAffHom (opToCalibratedAffine (M_g (src e)).Q_can) (h_alpha (src e))
                    (h_CanFe e), s_e e)) ∧
              (∀ (v_s v_t : V) (k1 : ℕ)
                  (v1 : Fin (k1 + 1) → V) (e1 : Fin k1 → E)
                  (base1 : Fin (k1 + 1) → MPt → MPt) (spin1 : Fin (k1 + 1) → FullSpinGroup.Spin),
                v1 0 = v_s → v1 ⟨k1, Nat.lt_succ_self k1⟩ = v_t →
                (∀ i : Fin k1, src (e1 i) = v1 i.castSucc ∧ tgt (e1 i) = v1 i.succ) →
                base1 0 = id → spin1 0 = 1 →
                (∀ i : Fin k1,
                  base1 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e1 i)).base (base1 i.castSucc u)) ∧
                  IsArrowComposite (M_r (v1 i.succ)).hN_can (B (v1 i.succ)).data.ρ_O (M_r (v1 i.succ)).E_can
                    ((M_r (v1 i.succ)).ψ_can ((h_e (e1 i)).base 0)) (s_e (e1 i))
                    ((M_r (v1 i.castSucc)).ψ_can (base1 i.castSucc 0)) (spin1 i.castSucc)
                    ((M_r (v1 i.succ)).ψ_can (base1 i.succ 0)) (spin1 i.succ)) →
                let b1 := base1 ⟨k1, Nat.lt_succ_self k1⟩
                let s1 := spin1 ⟨k1, Nat.lt_succ_self k1⟩
                (M_r v_t).ψ_can (b1 0) ∈ Metric.ball (0 : Point) (δ_src_diag v_t) →
                ∀ {α_t' γ₁ γ₂ : Type} [Fintype α_t'] [Fintype γ₁] [Fintype γ₂]
                  (c_p : OpPhysicalComparison (ι v_s) (ι v_t))
                  (oldO_t : H4OriginalRootAtEndpointV1 (α := α_t') (O v_t) (c_p.affHom.base 0))
                  {r_s : MPt → ι v_s → H3ModQ → Prop} {r_t : MPt → ι v_t → H3ModQ → Prop}
                  (Cs_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O v_s)
                    (fun _ => (0 : MPt)) r_s)
                  (Ct_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v_t)
                    (fun _ => c_p.affHom.base 0) r_t),
                  c_p.affHom.base =ᶠ[𝓝 (0 : Point)] b1 → c_p.spin = s1 →
                  j6eRootSliceAnchoredTo (root v_s) Cs_p →
                  j6eRootSliceAnchoredTo oldO_t Ct_p →
                  IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t)
                    (B v_t).data.ρ_O (M_r v_t).E_can (M_r v_t).φ_can (M_r v_t).ψ_can c_p Cs_p Ct_p →
                  ∃ (h_CanF_p : CalibratedAffineHom (Fin (M_g v_s).n_can) (Fin (M_g v_t).n_can))
                    (h0_gs : (0 : MPt) ∈ (M_g v_s).W_can)
                    (hyt : (h_alpha v_t).base (c_p.affHom.base 0) ∈ (M_g v_t).W_can),
                    h_CanF_p.base =ᶠ[𝓝 (0 : MPt)]
                      (fun u => η v_t (b1 ((h_CanEtaInv v_s).base u))) ∧
                    J6eActualNaturalitySquare Λ (O v_s) (O v_t) (M_g v_s).Q_can (M_g v_t).Q_can
                      c_p (root v_s) oldO_t ((M_g v_s).oldQ_can 0 h0_gs)
                      (ρ_g v_t) (M_g v_t).E_can (M_g v_t).φ_can (M_g v_t).ψ_can
                      (h_alpha v_s) (h_alpha v_t)
                      ((M_g v_t).oldQ_can ((h_alpha v_t).base (c_p.affHom.base 0)) hyt)
                      (alphaLeg v_s) (alphaLeg v_t) h_CanF_p))) ∧
     -- (4b) Direct wiring onto ONE shared (P, pick) for BOTH pick.operator (𝒮_op A)
     --      AND the actual Theorem 9.10 counit (𝒮_op 𝒟_op Q ≃ Q) feeding into the SAME β!
     (∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
        IsP59RepairPresentation P →
        HasSinglePRoundTrip P →
        (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
          HasSameRootedOriginalUnit P pick a ha) →
        HasSameRootedIndependentCounit P pick →
        -- (4b.1) Every source-generated operator out = pick.operator ... carries α_A = Can(η_A) ∘ β(out.tuple)
        (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
            (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
            (p : GenerationParam k) (hp : p ∈ pick.domain a ha u v)
            (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm (a.label p) g_A),
          germPlusRecord (a.label p) g_A = generationPlus (a.input p) →
          germMinusRecord (a.label p) g_A = generationMinus (a.input p) →
          let out := pick.operator a ha u v p hp
          ∃ (hInd : IsIndependentOperatorObjectV2 (a.label p) out.tuple)
            (root_out : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
            (∃ hk : root_out.keep = sameSourceKeep out.tuple, hk ▸ root_out.atlas = out.root) ∧
            let B_out := β (a.label p) out.tuple root_out hInd
            let M_read := Can (a.label p) B_out.gE B_out.hgE
            let M_gA := Can (a.label p) g_A hg_A
            germPlusRecord (a.label p) B_out.gE = germPlusRecord (a.label p) g_A ∧
            germMinusRecord (a.label p) B_out.gE = germMinusRecord (a.label p) g_A ∧
            ∃ (η_A : MPt → MPt)
              (h_CanEta : CalibratedAffineHom (Fin M_read.n_can) (Fin M_gA.n_can))
              (h_CanEtaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin M_read.n_can))
              (h_alpha : CalibratedAffineHom (Fin out.n) (Fin M_gA.n_can))
              (h_alphaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin out.n))
              (canEtaLeg : J6eFixedMarkLegData (a.label p) M_read.Q_can M_gA.Q_can)
              (alphaLeg : J6eFixedMarkLegData (a.label p) out.tuple M_gA.Q_can)
              (h0_r : (0 : MPt) ∈ M_read.W_can) (h0_g : (0 : MPt) ∈ M_gA.W_can),
              IsFixedMarkIsometryVia η_A B_out.gE g_A ∧
              h_alpha = h4CompAffHom (opToCalibratedAffine M_read.Q_can) B_out.data.h_beta h_CanEta ∧
              IsCalibratedAffineComparison (opToCalibratedAffine out.tuple)
                (opToCalibratedAffine M_gA.Q_can) h_alpha ∧
              h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
              IsValidJ6eFixedMarkLegData (a.label p) M_read.Q_can M_gA.Q_can h_CanEta h_CanEtaInv
                (M_read.oldQ_can 0 h0_r) (M_gA.oldQ_can 0 h0_g) canEtaLeg ∧
              IsValidJ6eFixedMarkLegData (a.label p) out.tuple M_gA.Q_can h_alpha h_alphaInv
                root_out (M_gA.oldQ_can 0 h0_g) alphaLeg ∧
              J6eFixedMarkLegComp (a.label p) out.tuple M_read.Q_can M_gA.Q_can
                root_out (M_gA.oldQ_can 0 h0_g) B_out.data.betaLeg canEtaLeg alphaLeg ∧
              J6SourceSideAlphaComparison (a.label p) out.tuple (fun _ : MPt => (0 : MPt))
                out.root B_out.gE g_A) ∧
        -- (4b.2) Actual Theorem 9.10 counit 𝒮_op 𝒟_op Q ≃ Q feeds directly into THE SAME β(out.tuple) and β(Q)!
        (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
            (Q : IndependentOperatorTuple ι)
            (root_Q : H4OriginalRootAtEndpointV1 (α := α) Q 0)
            (hQ : IsIndependentOperatorObjectV2 Λ Q),
          let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt)) :=
            { index := root_Q.atlas.index
              X := root_Q.atlas.X
              V := root_Q.atlas.V
              open_base := root_Q.atlas.open_base
              open_angle := root_Q.atlas.open_angle
              standard := root_Q.atlas.standard
              line := root_Q.atlas.line
              lift := root_Q.atlas.lift
              flat := root_Q.atlas.flat
              flat_iso := root_Q.atlas.flat_iso
              square := root_Q.atlas.square
              angular := root_Q.atlas.angular }
          SameSourceOldStraightening R_old →
          let B_Q := β Λ Q root_Q hQ
          let M_Q := Can Λ B_Q.gE B_Q.hgE
          ∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput Λ B_Q.gE δ ρ_in))
            (u : SameSourceAnalyticRequest P (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ_in)))
            (v : SameSourceOverlapRequest u.Tc)
            (h0_dom : (0 : GenerationParam 0) ∈
              pick.domain (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ_in))
                (sameRootedSingleInput Λ (germInput Λ B_Q.gE δ ρ_in) ha) u v),
            let out := pick.operator (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ_in))
              (sameRootedSingleInput Λ (germInput Λ B_Q.gE δ ρ_in) ha) u v 0 h0_dom
            ∃ (hNew : IsIndependentOperatorObjectV2 Λ out.tuple)
              (root_new : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
              (∃ hk : root_new.keep = sameSourceKeep out.tuple, hk ▸ root_new.atlas = out.root) ∧
              let B_new := β Λ out.tuple root_new hNew
              let M_new := Can Λ B_new.gE B_new.hgE
              ∃ (h_counit : CalibratedAffineHom (Fin out.n) ι)
                (h_counitInv : CalibratedAffineHom ι (Fin out.n))
                (counitLeg : J6eFixedMarkLegData Λ out.tuple Q)
                (h_CanTo : CalibratedAffineHom (Fin M_new.n_can) (Fin M_Q.n_can))
                (h_CanFrom : CalibratedAffineHom (Fin M_Q.n_can) (Fin M_new.n_can))
                (canToLeg : J6eFixedMarkLegData Λ M_new.Q_can M_Q.Q_can)
                (h0_new : (0 : MPt) ∈ M_new.W_can) (h0_Q : (0 : MPt) ∈ M_Q.W_can),
                IsCalibratedAffineComparison (opToCalibratedAffine out.tuple)
                  (opToCalibratedAffine Q) h_counit ∧
                IsCalibratedAffineComparison (opToCalibratedAffine Q)
                  (opToCalibratedAffine out.tuple) h_counitInv ∧
                IsFixedMarkIsometryVia h_counit.base B_new.gE B_Q.gE ∧
                IsFixedMarkIsometryVia h_counitInv.base B_Q.gE B_new.gE ∧
                IsValidJ6eFixedMarkLegData Λ out.tuple Q h_counit h_counitInv
                  root_new root_Q counitLeg ∧
                IsCalibratedAffineComparison (opToCalibratedAffine M_new.Q_can)
                  (opToCalibratedAffine M_Q.Q_can) h_CanTo ∧
                IsCalibratedAffineComparison (opToCalibratedAffine M_Q.Q_can)
                  (opToCalibratedAffine M_new.Q_can) h_CanFrom ∧
                h_CanTo.base =ᶠ[𝓝 (0 : MPt)] h_counit.base ∧
                h_CanFrom.base =ᶠ[𝓝 (0 : MPt)] h_counitInv.base ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine M_new.Q_can)
                  (opToCalibratedAffine M_new.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M_Q.Q_can) h_CanTo h_CanFrom)
                  (idCalibratedAffineHom (opToCalibratedAffine M_new.Q_can)) ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine M_Q.Q_can)
                  (opToCalibratedAffine M_Q.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M_new.Q_can) h_CanFrom h_CanTo)
                  (idCalibratedAffineHom (opToCalibratedAffine M_Q.Q_can)) ∧
                IsValidJ6eFixedMarkLegData Λ M_new.Q_can M_Q.Q_can h_CanTo h_CanFrom
                  (M_new.oldQ_can 0 h0_new) (M_Q.oldQ_can 0 h0_Q) canToLeg ∧
                -- Both directions of the 9.10 counit commute with THE EXACT SAME B_new and B_Q!
                CalibratedAffineComparisonGermEq (opToCalibratedAffine out.tuple)
                  (opToCalibratedAffine M_Q.Q_can)
                  (h4CompAffHom (opToCalibratedAffine Q) h_counit B_Q.data.h_beta)
                  (h4CompAffHom (opToCalibratedAffine M_new.Q_can) B_new.data.h_beta h_CanTo) ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine Q)
                  (opToCalibratedAffine M_new.Q_can)
                  (h4CompAffHom (opToCalibratedAffine out.tuple) h_counitInv B_new.data.h_beta)
                  (h4CompAffHom (opToCalibratedAffine M_Q.Q_can) B_Q.data.h_beta h_CanFrom) ∧
                -- Full S2 actual-representative commuting squares on BOTH directions of the 9.10 counit
                -- using THE EXACT SAME B_new.data.betaLeg and B_Q.data.betaLeg!
                J6eFixedMarkLegSquare Λ out.tuple Q M_new.Q_can M_Q.Q_can
                  root_new (M_Q.oldQ_can 0 h0_Q) counitLeg canToLeg
                  B_new.data.betaLeg B_Q.data.betaLeg ∧
                J6eFixedMarkLegSquare Λ Q out.tuple M_Q.Q_can M_new.Q_can
                  root_Q (M_new.oldQ_can 0 h0_new) counitLeg.symm canToLeg.symm
                  B_Q.data.betaLeg B_new.data.betaLeg)))

end ProjectiveTwistorEinsteinGerms.Cards

end
