module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_normalized_paste_v2

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- J.6, the simultaneous comparison for specified assignments.
The canonical model depends on the marked germ. The comparison depends on the
rooted operator object. Both choices precede the moving arrows and diagrams.
For a composable pair, the two squares use the same middle comparison. The
canonical affine composite is lifted on a refinement and compared with the
other mixed path by a normalized isomorphism over the fixed endpoint roots.
The last conjunct takes one presentation and one source selection for both
the original-input comparison and the two directions of the counit. -/
def J6eSharedBetaNaturalityAt (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
    -- =========================================================================
    -- CLAUSE (0): Global Validity & Germ-Invariance of ONE Pre-Chosen (Can, β)
    --             with Explicit Identification β_O = Q(θ_O) ∘ ρ_O
    -- =========================================================================
    ((∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) ∧
     (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) ∧
     (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO))) ∧
    -- =========================================================================
    -- CLAUSE (1): Coherent Normalized Transport Between ANY Two Eligible Choices
    --             (Can₁, β₁) and (Can₂, β₂)
    -- =========================================================================
    (∀ (Can₁ Can₂ : J6eCanonicalModelAssignment)
        (β₁ : J6eObjectBetaAssignment Can₁) (β₂ : J6eObjectBetaAssignment Can₂),
      (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can₁ Λ gE hgE)) →
      (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can₂ Λ gE hgE)) →
      (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can₁ (β₁ Λ O root hO)) →
      (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can₂ (β₂ Λ O root hO)) →
      -- (1a) Objectwise fixed-mark comparison τ_O : Can₁(ℛ(O)) ≃ Can₂(ℛ(O)) equating τ_O ∘ β₁(O) ≃ β₂(O)
      (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
          (O : IndependentOperatorTuple ι)
          (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
          (hO : IsIndependentOperatorObjectV2 Λ O),
        let B₁ := β₁ Λ O root hO
        let B₂ := β₂ Λ O root hO
        let M₁ := Can₁ Λ B₁.gE B₁.hgE
        let M₂ := Can₂ Λ B₂.gE B₂.hgE
        let C_O := opToCalibratedAffine O
        let C_Q₁ := opToCalibratedAffine M₁.Q_can
        let C_Q₂ := opToCalibratedAffine M₂.Q_can
        ∃ (h_tau : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can))
          (h_tauInv : CalibratedAffineHom (Fin M₂.n_can) (Fin M₁.n_can))
          (tauLeg : J6eFixedMarkLegData Λ M₁.Q_can M₂.Q_can)
          (h0₁ : (0 : MPt) ∈ M₁.W_can) (h0₂ : (0 : MPt) ∈ M₂.W_can),
          IsCalibratedAffineComparison C_Q₁ C_Q₂ h_tau ∧ h_tau.base = id ∧
          IsCalibratedAffineComparison C_Q₂ C_Q₁ h_tauInv ∧ h_tauInv.base = id ∧
          CalibratedAffineComparisonGermEq C_Q₁ C_Q₁
            (h4CompAffHom C_Q₂ h_tau h_tauInv) (idCalibratedAffineHom C_Q₁) ∧
          CalibratedAffineComparisonGermEq C_Q₂ C_Q₂
            (h4CompAffHom C_Q₁ h_tauInv h_tau) (idCalibratedAffineHom C_Q₂) ∧
          CalibratedAffineComparisonGermEq C_O C_Q₂
            (h4CompAffHom C_Q₁ B₁.data.h_beta h_tau) B₂.data.h_beta ∧
          IsValidJ6eFixedMarkLegData Λ M₁.Q_can M₂.Q_can h_tau h_tauInv
            (M₁.oldQ_can 0 h0₁) (M₂.oldQ_can 0 h0₂) tauLeg ∧
          J6eFixedMarkLegComp Λ O M₁.Q_can M₂.Q_can root (M₂.oldQ_can 0 h0₂)
            B₁.data.betaLeg tauLeg B₂.data.betaLeg) ∧
      -- (1b) Coherent moving-square transport between (Can₁, β₁) and (Can₂, β₂)
      (∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
          (O₂ : IndependentOperatorTuple ι₂)
          (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
          (hO₂ : IsIndependentOperatorObjectV2 Λ O₂),
        let B₁₂ := β₁ Λ O₂ root₂ hO₂
        let B₂₂ := β₂ Λ O₂ root₂ hO₂
        let M₁₂ := Can₁ Λ B₁₂.gE B₁₂.hgE
        let M₂₂ := Can₂ Λ B₂₂.gE B₂₂.hgE
        -- Universally quantified over ANY valid objectwise τ at O₂ BEFORE ρ_tr, δ_tr, O₁, τ₁, f!
        ∀ (h_tau₂ : CalibratedAffineHom (Fin M₁₂.n_can) (Fin M₂₂.n_can))
          (h_tauInv₂ : CalibratedAffineHom (Fin M₂₂.n_can) (Fin M₁₂.n_can))
          (tauLeg₂ : J6eFixedMarkLegData Λ M₁₂.Q_can M₂₂.Q_can),
          IsCalibratedAffineComparison (opToCalibratedAffine M₁₂.Q_can)
            (opToCalibratedAffine M₂₂.Q_can) h_tau₂ →
          h_tau₂.base = id →
          IsCalibratedAffineComparison (opToCalibratedAffine M₂₂.Q_can)
            (opToCalibratedAffine M₁₂.Q_can) h_tauInv₂ →
          h_tauInv₂.base = id →
          CalibratedAffineComparisonGermEq (opToCalibratedAffine M₁₂.Q_can)
            (opToCalibratedAffine M₁₂.Q_can)
            (h4CompAffHom (opToCalibratedAffine M₂₂.Q_can) h_tau₂ h_tauInv₂)
            (idCalibratedAffineHom (opToCalibratedAffine M₁₂.Q_can)) →
          CalibratedAffineComparisonGermEq (opToCalibratedAffine M₂₂.Q_can)
            (opToCalibratedAffine M₂₂.Q_can)
            (h4CompAffHom (opToCalibratedAffine M₁₂.Q_can) h_tauInv₂ h_tau₂)
            (idCalibratedAffineHom (opToCalibratedAffine M₂₂.Q_can)) →
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O₂) (opToCalibratedAffine M₂₂.Q_can)
            (h4CompAffHom (opToCalibratedAffine M₁₂.Q_can) B₁₂.data.h_beta h_tau₂)
            B₂₂.data.h_beta →
          (∃ (h0₁₂ : (0 : MPt) ∈ M₁₂.W_can) (h0₂₂ : (0 : MPt) ∈ M₂₂.W_can),
            IsValidJ6eFixedMarkLegData Λ M₁₂.Q_can M₂₂.Q_can h_tau₂ h_tauInv₂
              (M₁₂.oldQ_can 0 h0₁₂) (M₂₂.oldQ_can 0 h0₂₂) tauLeg₂) →
          -- Uniform (ρ_tr, δ_tr) chosen from (O₂, root₂, tauLeg₂) BEFORE O₁, root₁, tauLeg₁, f!
          ∃ (ρ_tr δ_tr : ℝ),
            0 < δ_tr ∧ δ_tr ≤ ρ_tr ∧ ρ_tr ≤ B₁₂.data.ρ_O ∧
            ∀ {ι₁ α₁ : Type} [Fintype ι₁] [Fintype α₁]
              (O₁ : IndependentOperatorTuple ι₁)
              (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
              (hO₁ : IsIndependentOperatorObjectV2 Λ O₁),
              let B₁₁ := β₁ Λ O₁ root₁ hO₁
              let B₂₁ := β₂ Λ O₁ root₁ hO₁
              let M₁₁ := Can₁ Λ B₁₁.gE B₁₁.hgE
              let M₂₁ := Can₂ Λ B₂₁.gE B₂₁.hgE
              -- Universally quantified over ANY valid objectwise τ at O₁ BEFORE f!
              ∀ (h_tau₁ : CalibratedAffineHom (Fin M₁₁.n_can) (Fin M₂₁.n_can))
                (h_tauInv₁ : CalibratedAffineHom (Fin M₂₁.n_can) (Fin M₁₁.n_can))
                (tauLeg₁ : J6eFixedMarkLegData Λ M₁₁.Q_can M₂₁.Q_can),
                IsCalibratedAffineComparison (opToCalibratedAffine M₁₁.Q_can)
                  (opToCalibratedAffine M₂₁.Q_can) h_tau₁ →
                h_tau₁.base = id →
                IsCalibratedAffineComparison (opToCalibratedAffine M₂₁.Q_can)
                  (opToCalibratedAffine M₁₁.Q_can) h_tauInv₁ →
                h_tauInv₁.base = id →
                CalibratedAffineComparisonGermEq (opToCalibratedAffine M₁₁.Q_can)
                  (opToCalibratedAffine M₁₁.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M₂₁.Q_can) h_tau₁ h_tauInv₁)
                  (idCalibratedAffineHom (opToCalibratedAffine M₁₁.Q_can)) →
                CalibratedAffineComparisonGermEq (opToCalibratedAffine M₂₁.Q_can)
                  (opToCalibratedAffine M₂₁.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M₁₁.Q_can) h_tauInv₁ h_tau₁)
                  (idCalibratedAffineHom (opToCalibratedAffine M₂₁.Q_can)) →
                CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁)
                  (opToCalibratedAffine M₂₁.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M₁₁.Q_can) B₁₁.data.h_beta h_tau₁)
                  B₂₁.data.h_beta →
                (∃ (h0₁₁ : (0 : MPt) ∈ M₁₁.W_can) (h0₂₁ : (0 : MPt) ∈ M₂₁.W_can),
                  IsValidJ6eFixedMarkLegData Λ M₁₁.Q_can M₂₁.Q_can h_tau₁ h_tauInv₁
                    (M₁₁.oldQ_can 0 h0₁₁) (M₂₁.oldQ_can 0 h0₂₁) tauLeg₁) →
                ∀ {γ₁ γ₂ α₂' : Type} [Fintype γ₁] [Fintype γ₂] [Fintype α₂']
                  (f : OpPhysicalComparison ι₁ ι₂)
                  (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
                  {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
                  (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁)
                    (fun _ => (0 : MPt)) r1)
                  (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂)
                    (fun _ => f.affHom.base 0) r2),
                  let x₂ : MPt := f.affHom.base 0
                  M₁₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ_tr →
                  j6eRootSliceAnchoredTo root₁ C1_f →
                  j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
                  IsRootedOpPhysicalComparisonV1 O₁ O₂ B₁₂.data.ρ_O M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can
                    f C1_f C2_f →
                  ∃ (h_CanRf₁ : CalibratedAffineHom (Fin M₁₁.n_can) (Fin M₁₂.n_can))
                    (h_CanRf₂ : CalibratedAffineHom (Fin M₂₁.n_can) (Fin M₂₂.n_can))
                    (h0₁₁ : (0 : MPt) ∈ M₁₁.W_can) (h0₂₁ : (0 : MPt) ∈ M₂₁.W_can)
                    (hx₁₂ : B₁₂.data.h_beta.base x₂ ∈ M₁₂.W_can)
                    (hx₂₂ : B₂₂.data.h_beta.base x₂ ∈ M₂₂.W_can)
                    (hx₁₂_0 : x₂ ∈ M₁₂.W_can) (hx₂₂_0 : x₂ ∈ M₂₂.W_can),
                    h_CanRf₁.base = f.affHom.base ∧
                    h_CanRf₂.base = f.affHom.base ∧
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine M₁₁.Q_can) (opToCalibratedAffine M₂₂.Q_can)
                      (h4CompAffHom (opToCalibratedAffine M₁₂.Q_can) h_CanRf₁ h_tau₂, f.spin)
                      (h4CompAffHom (opToCalibratedAffine M₂₁.Q_can) h_tau₁ h_CanRf₂, f.spin) ∧
                    -- Both (Can₁, β₁) and (Can₂, β₂) satisfy the full S2 naturality square for f
                    J6eActualNaturalitySquare Λ O₁ O₂ M₁₁.Q_can M₁₂.Q_can
                      f root₁ oldO₂_x2 (M₁₁.oldQ_can 0 h0₁₁)
                      B₁₂.data.ρ_O M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can
                      B₁₁.data.h_beta B₁₂.data.h_beta
                      (M₁₂.oldQ_can (B₁₂.data.h_beta.base x₂) hx₁₂)
                      B₁₁.data.betaLeg B₁₂.data.betaLeg h_CanRf₁ ∧
                    J6eActualNaturalitySquare Λ O₁ O₂ M₂₁.Q_can M₂₂.Q_can
                      f root₁ oldO₂_x2 (M₂₁.oldQ_can 0 h0₂₁)
                      ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can
                      B₂₁.data.h_beta B₂₂.data.h_beta
                      (M₂₂.oldQ_can (B₂₂.data.h_beta.base x₂) hx₂₂)
                      B₂₁.data.betaLeg B₂₂.data.betaLeg h_CanRf₂ ∧
                    -- Coherent S2 moving transport square on anchored finite-refinement canonical lifts:
                    --   tauLeg₂.cTo ∘ c_CanRf₁  ≃  c_CanRf₂ ∘ tauLeg₁.cTo
                    J6eTransportSquare Λ M₁₁.Q_can M₁₂.Q_can M₂₁.Q_can M₂₂.Q_can
                      (M₁₁.oldQ_can 0 h0₁₁) (M₂₁.oldQ_can 0 h0₂₁)
                      x₂ (M₁₂.oldQ_can x₂ hx₁₂_0) (M₂₂.oldQ_can x₂ hx₂₂_0)
                      B₁₂.data.ρ_O ρ_tr M₁₂.E_can M₁₂.φ_can M₁₂.ψ_can f.spin
                      tauLeg₁ tauLeg₂ h_CanRf₁ h_CanRf₂)) ∧
    -- =========================================================================
    -- CLAUSE (2): Moving Physical Naturality for the same (Can, β)
    --             (Pinned Square, Physical Hom Classes QRootedOpRef ≃ QCalAff,
    --              and Actual Representatives via S2 on BOTH Paths)
    -- =========================================================================
    (∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
        (O₂ : IndependentOperatorTuple ι₂)
        (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
        (hO₂ : IsIndependentOperatorObjectV2 Λ O₂),
      let B₂ := β Λ O₂ root₂ hO₂
      let M₂ := Can Λ B₂.gE B₂.hgE
      let C_O₂ := opToCalibratedAffine O₂
      let C_Qcan₂ := opToCalibratedAffine M₂.Q_can
      -- Uniform δ > 0 chosen from (O₂, root₂, B₂) BEFORE O₁, root₁, f!
      ∃ δ > 0, δ ≤ B₂.data.ρ_O ∧
        (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) δ →
          M₂.φ_can (M₂.ψ_can x) = x → x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
        -- (2a) Pinned calibrated-affine naturality square + curved 𝒯_{LT,ray} + off-origin B i w
        (∀ {ι₁ α₁ : Type} [Fintype α₁]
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
            M₂.E_can M₂.φ_can M₂.ψ_can comp) ∧
        -- (2b) Exact physical Hom-class naturality β_{O₂} ∘ [f] = [Can(ℛ(f))] ∘ β_{O₁}
        --      on the exact H.4 common-refinement quotient bijections QRootedOpRef ≃ QCalAff
        (∀ {β₂ : Type} [Fintype β₂]
            (W₂ : Set MPt)
            (oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x),
          IsOpen W₂ → (0 : MPt) ∈ W₂ →
          ∃ ρ_hom > 0, ρ_hom ≤ δ ∧
            (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) ρ_hom →
              M₂.φ_can (M₂.ψ_can x) = x → x ∈ W₂ ∧ x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
            ∀ {ι₁ α₁ : Type} [Fintype α₁]
              (O₁ : IndependentOperatorTuple ι₁)
              (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
              (hO₁ : IsIndependentOperatorObjectV2 Λ O₁),
              let B₁ := β Λ O₁ root₁ hO₁
              let M₁ := Can Λ B₁.gE B₁.hgE
              let C_O₁ := opToCalibratedAffine O₁
              let C_Qcan₁ := opToCalibratedAffine M₁.Q_can
              ∃ h0₁ : (0 : MPt) ∈ M₁.W_can,
                let QCal_O := J6eQCalAff O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                let QCal_mix := J6eQCalAff O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                let QCal_can := J6eQCalAff M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                let QOp_O := J6eQRootedOpRef Λ O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                  root₁ W₂ oldT₂
                let QOp_mix := J6eQRootedOpRef Λ O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                  root₁ M₂.W_can M₂.oldQ_can
                let QOp_can := J6eQRootedOpRef Λ M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                  (M₁.oldQ_can 0 h0₁) M₂.W_can M₂.oldQ_can
                ∃ (e_O : QOp_O ≃ QCal_O)
                  (e_mix : QOp_mix ≃ QCal_mix)
                  (e_can : QOp_can ≃ QCal_can)
                  (postBeta₂_cal : QCal_O ≃ QCal_mix)
                  (preBeta₁_cal : QCal_can ≃ QCal_mix)
                  (canR_cal : QCal_O ≃ QCal_can)
                  (postBeta₂_op : QOp_O ≃ QOp_mix)
                  (preBeta₁_op : QOp_can ≃ QOp_mix)
                  (canR_op : QOp_O ≃ QOp_can),
                  -- Exact quotient bijections on all three Hom sets
                  (∀ (d : J6eRootedOpRef Λ O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can root₁ W₂ oldT₂)
                     (q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
                    e_O (Quot.mk _ d) = Quot.mk _ q ↔
                      CalibratedAffinePhysicalArrowGermEq
                        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                        (h4CompAffHom C_O₂ (h4CompAffHom C_O₁ d.1.2.2.2.2.2.2.1 q.1.1)
                          d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
                  (∀ (d : J6eRootedOpRef Λ O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                        root₁ M₂.W_can M₂.oldQ_can)
                     (q : J6eCalAffArrow O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
                    e_mix (Quot.mk _ d) = Quot.mk _ q ↔
                      CalibratedAffinePhysicalArrowGermEq
                        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                        (h4CompAffHom C_Qcan₂ (h4CompAffHom C_O₁ d.1.2.2.2.2.2.2.1 q.1.1)
                          d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
                  (∀ (d : J6eRootedOpRef Λ M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                        (M₁.oldQ_can 0 h0₁) M₂.W_can M₂.oldQ_can)
                     (q : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
                    e_can (Quot.mk _ d) = Quot.mk _ q ↔
                      CalibratedAffinePhysicalArrowGermEq
                        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                        (h4CompAffHom C_Qcan₂ (h4CompAffHom C_Qcan₁ d.1.2.2.2.2.2.2.1 q.1.1)
                          d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
                  -- Postcomposition by B₂.data.h_beta, precomposition by B₁.data.h_beta, and Can(ℛ(-))
                  (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                    ∃ hq : IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂
                        ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                        (h4CompAffHom C_O₂ q.1.1 B₂.data.h_beta) q.1.2,
                      postBeta₂_cal (Quot.mk _ q) =
                        Quot.mk _ ⟨(h4CompAffHom C_O₂ q.1.1 B₂.data.h_beta, q.1.2), hq⟩) ∧
                  (∀ q : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                    ∃ hq : IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂
                        ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                        (h4CompAffHom C_Qcan₁ B₁.data.h_beta q.1.1) q.1.2,
                      preBeta₁_cal (Quot.mk _ q) =
                        Quot.mk _ ⟨(h4CompAffHom C_Qcan₁ B₁.data.h_beta q.1.1, q.1.2), hq⟩) ∧
                  (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                    ∃ q' : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                      canR_cal (Quot.mk _ q) = Quot.mk _ q' ∧
                      q'.1.1.base =ᶠ[𝓝 (0 : MPt)] q.1.1.base ∧
                      q'.1.2 = q.1.2) ∧
                  -- Exact naturality equality β_{O₂} ∘ [f] = [Can(ℛ(f))] ∘ β_{O₁} on BOTH quotients!
                  (∀ z : QOp_O,
                    postBeta₂_op z = preBeta₁_op (canR_op z) ∧
                    e_mix (postBeta₂_op z) = postBeta₂_cal (e_O z) ∧
                    e_can (canR_op z) = canR_cal (e_O z) ∧
                    e_mix (preBeta₁_op (canR_op z)) = preBeta₁_cal (e_can (canR_op z))) ∧
                  -- Central Spin (-1, -1) separation preserved across all three quotients
                  (∀ (h : CalibratedAffineHom ι₁ ι₂)
                     (h1 : IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can h 1)
                     (hC : IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                       h FullSpinGroup.central),
                    let z1 : QOp_O := e_O.symm (Quot.mk _ ⟨(h, 1), h1⟩)
                    let zC : QOp_O := e_O.symm (Quot.mk _ ⟨(h, FullSpinGroup.central), hC⟩)
                    z1 ≠ zC ∧ postBeta₂_op z1 ≠ postBeta₂_op zC ∧ canR_op z1 ≠ canR_op zC)) ∧
        -- (2c) Actual-representative naturality via S2 on BOTH paths (β(O₂).cTo ∘ f and c_{Can(ℛ(f))} ∘ β(O₁).cTo)
        (∀ {ι₁ α₁ γ₁ γ₂ α₂' : Type} [Fintype ι₁] [Fintype α₁] [Fintype γ₁] [Fintype γ₂] [Fintype α₂']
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
          let x₂ : MPt := f.affHom.base 0
          M₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ →
          j6eRootSliceAnchoredTo root₁ C1_f →
          j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
          IsRootedOpPhysicalComparisonV1 O₁ O₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can f C1_f C2_f →
          ∃ (h_CanRf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can))
            (h0₁ : (0 : MPt) ∈ M₁.W_can)
            (hx₂ : B₂.data.h_beta.base x₂ ∈ M₂.W_can),
            h_CanRf.base =ᶠ[𝓝 (0 : MPt)] f.affHom.base ∧
            J6eActualNaturalitySquare Λ O₁ O₂ M₁.Q_can M₂.Q_can
              f root₁ oldO₂_x2 (M₁.oldQ_can 0 h0₁)
              B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
              B₁.data.h_beta B₂.data.h_beta
              (M₂.oldQ_can (B₂.data.h_beta.base x₂) hx₂)
              B₁.data.betaLeg B₂.data.betaLeg h_CanRf)) ∧
    -- =========================================================================
    -- CLAUSE (3): Composable Morphisms O₁ → O₂ → O₃ & Conditioned Finite Diagrams
    --             Sharing Syntactically the same β_{O₂} / β_{O v}
    -- =========================================================================
    (-- (3a) Composable moving pair f : O₁ → O₂, g : O₂ → O₃ sharing the same β(O₂)
     (∀ (Λ : ℂ) {ι₃ α₃ : Type} [Fintype ι₃] [Fintype α₃]
        (O₃ : IndependentOperatorTuple ι₃)
        (root₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
        (hO₃ : IsIndependentOperatorObjectV2 Λ O₃),
      let B₃ := β Λ O₃ root₃ hO₃
      let M₃ := Can Λ B₃.gE B₃.hgE
      ∃ δ₃ > 0, δ₃ ≤ B₃.data.ρ_O ∧
        ∀ {ι₂ α₂ γ₂ γ₃ α₃' : Type} [Fintype ι₂] [Fintype α₂] [Fintype γ₂] [Fintype γ₃] [Fintype α₃']
          (O₂ : IndependentOperatorTuple ι₂)
          (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
          (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
          (g : OpPhysicalComparison ι₂ ι₃)
          (oldO₃_y3 : H4OriginalRootAtEndpointV1 (α := α₃') O₃ (g.affHom.base 0))
          {r2g : MPt → ι₂ → H3ModQ → Prop} {r3g : MPt → ι₃ → H3ModQ → Prop}
          (C2_g : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂)
            (fun _ => (0 : MPt)) r2g)
          (C3_g : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ : MPt => O₃)
            (fun _ => g.affHom.base 0) r3g),
          let B₂ := β Λ O₂ root₂ hO₂
          let M₂ := Can Λ B₂.gE B₂.hgE
          let y₃ : MPt := g.affHom.base 0
          M₃.ψ_can y₃ ∈ Metric.ball (0 : Point) δ₃ →
          j6eRootSliceAnchoredTo root₂ C2_g →
          j6eRootSliceAnchoredTo oldO₃_y3 C3_g →
          IsRootedOpPhysicalComparisonV1 O₂ O₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can g C2_g C3_g →
          -- Uniform δ₂ > 0 chosen from (O₃, B₃, O₂, B₂, g) BEFORE O₁, root₁, f!
          ∃ δ₂ > 0, δ₂ ≤ B₂.data.ρ_O ∧
            ∀ {ι₁ α₁ σ₁ σ₂ α₂' α₃'' : Type}
              [Fintype ι₁] [Fintype α₁] [Fintype σ₁] [Fintype σ₂] [Fintype α₂'] [Fintype α₃'']
              (O₁ : IndependentOperatorTuple ι₁)
              (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
              (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
              (f : OpPhysicalComparison ι₁ ι₂)
              (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
              (oldO₃_x3 : H4OriginalRootAtEndpointV1 (α := α₃'') O₃ (g.affHom.base (f.affHom.base 0)))
              {r1f : MPt → ι₁ → H3ModQ → Prop} {r2f : MPt → ι₂ → H3ModQ → Prop}
              (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₁) (fun _ : MPt => O₁)
                (fun _ => (0 : MPt)) r1f)
              (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂)
                (fun _ => f.affHom.base 0) r2f),
              let B₁ := β Λ O₁ root₁ hO₁
              let M₁ := Can Λ B₁.gE B₁.hgE
              let x₂ : MPt := f.affHom.base 0
              let x₃ : MPt := g.affHom.base x₂
              let C_O₁ := opToCalibratedAffine O₁
              let C_O₂ := opToCalibratedAffine O₂
              let C_O₃ := opToCalibratedAffine O₃
              let C_Q₁ := opToCalibratedAffine M₁.Q_can
              let C_Q₂ := opToCalibratedAffine M₂.Q_can
              let C_Q₃ := opToCalibratedAffine M₃.Q_can
              M₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ₂ →
              j6eRootSliceAnchoredTo root₁ C1_f →
              j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
              IsRootedOpPhysicalComparisonV1 O₁ O₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
                f C1_f C2_f →
              ∃ (K_gf : FullSpinGroup.Spin)
                (h_CanRf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can))
                (h_CanRg : CalibratedAffineHom (Fin M₂.n_can) (Fin M₃.n_can))
                (h_CanRgf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₃.n_can))
                (h0₁ : (0 : MPt) ∈ M₁.W_can) (h0₂ : (0 : MPt) ∈ M₂.W_can)
                (hx₂ : B₂.data.h_beta.base x₂ ∈ M₂.W_can)
                (hy₃ : B₃.data.h_beta.base y₃ ∈ M₃.W_can)
                (hx₂_0 : x₂ ∈ M₂.W_can) (hy₃_0 : y₃ ∈ M₃.W_can) (hx₃ : x₃ ∈ M₃.W_can),
                -- Exact §8.3 double-shift spin K_gf shared by O-side and Can-side
                IsArrowComposite M₃.hN_can B₃.data.ρ_O M₃.E_can
                  (M₃.ψ_can y₃) g.spin (M₂.ψ_can x₂) f.spin (M₃.ψ_can x₃) K_gf ∧
                h_CanRf.base = f.affHom.base ∧
                h_CanRg.base = g.affHom.base ∧
                h_CanRgf.base = (fun u => g.affHom.base (f.affHom.base u)) ∧
                -- Left square (O₁ → O₂) and right square (O₂ → O₃) use the same B₂!
                J6eActualNaturalitySquare Λ O₁ O₂ M₁.Q_can M₂.Q_can
                  f root₁ oldO₂_x2 (M₁.oldQ_can 0 h0₁)
                  B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
                  B₁.data.h_beta B₂.data.h_beta
                  (M₂.oldQ_can (B₂.data.h_beta.base x₂) hx₂)
                  B₁.data.betaLeg B₂.data.betaLeg h_CanRf ∧
                J6eActualNaturalitySquare Λ O₂ O₃ M₂.Q_can M₃.Q_can
                  g root₂ oldO₃_y3 (M₂.oldQ_can 0 h0₂)
                  B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                  B₂.data.h_beta B₃.data.h_beta
                  (M₃.oldQ_can (B₃.data.h_beta.base y₃) hy₃)
                  B₂.data.betaLeg B₃.data.betaLeg h_CanRg ∧
                -- Functoriality of Can(ℛ(-)) on full-spin physical arrows
                IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                  h_CanRgf K_gf ∧
                IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                  (h4CompAffHom C_Q₂ h_CanRf h_CanRg) K_gf ∧
                CalibratedAffinePhysicalArrowGermEq C_Q₁ C_Q₃
                  (h_CanRgf, K_gf) (h4CompAffHom C_Q₂ h_CanRf h_CanRg, K_gf) ∧
                CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₃
                  (h4CompAffHom C_O₃ (h4CompAffHom C_O₂ f.affHom g.affHom) B₃.data.h_beta, K_gf)
                  (h4CompAffHom C_Q₁ B₁.data.h_beta (h4CompAffHom C_Q₂ h_CanRf h_CanRg), K_gf) ∧
                -- The same exact literal arrows are physical, not only compared as germs.
                IsCalibratedAffinePhysicalArrow C_O₁ C_O₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                  (h4CompAffHom C_O₂ f.affHom g.affHom) K_gf ∧
                IsCalibratedAffinePhysicalArrow C_O₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                  (h4CompAffHom C_O₃ (h4CompAffHom C_O₂ f.affHom g.affHom) B₃.data.h_beta) K_gf ∧
                IsCalibratedAffinePhysicalArrow C_O₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                  (h4CompAffHom C_Q₁ B₁.data.h_beta (h4CompAffHom C_Q₂ h_CanRf h_CanRg)) K_gf ∧
                -- The same original canonical roots at the three moved endpoints.
                (M₂.oldQ_can x₂ hx₂_0).keep =
                  (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M₂.Q_can.modDom x₂ i) ∧
                (M₃.oldQ_can y₃ hy₃_0).keep =
                  (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M₃.Q_can.modDom y₃ i) ∧
                (M₃.oldQ_can x₃ hx₃).keep =
                  (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M₃.Q_can.modDom x₃ i) ∧
                -- The original-side S2 witness, including its unchanged rooted maps.
                let O₂_gf_pb := h4ReindexPointV1 O₂ f.affHom.base
                let g_gf_pb : CalibratedAffineHom ι₂ ι₃ :=
                  { g.affHom with base := fun u => g.affHom.base (f.affHom.base u) }
                ∃ (C2_gf_pb : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂_gf_pb)
                    (fun _ => (0 : MPt)) (fun _ j q => r2f x₂ j q))
                  (k_gf_x3 : ℕ)
                  (C3_gf_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_gf_x3) (fun _ : MPt => O₃)
                    (fun _ => x₃) (fun _ k q => ((q 0, q 1), (1 : ℂ)) ∈ O₃.modDom x₃ k))
                  (M_gf : h4HasSliceGluedModuleMapsV1 O₂_gf_pb O₃ g_gf_pb g.kOp g.TOp C2_gf_pb C3_gf_x3)
                  (m_gf n_gf : ℕ)
                  (O₁_gf : IndependentOperatorTuple (Fin m_gf))
                  (O₃_gf : IndependentOperatorTuple (Fin n_gf))
                  (p1_gf : Fin m_gf → ι₁) (p3_gf : Fin n_gf → ι₃) (mid_gf : Fin n_gf → ι₂)
                  (c_gf : OpPhysicalComparison (Fin m_gf) (Fin n_gf)),
                  let FMod_g_x3 := Classical.choose (Classical.choose_spec M_gf)
                  -- Actual S2 composite c_gf = g ∘ f (with pinned kOp, TOp, FMod & rooted germ lift)
                  (j6eTransportedRootAt C2_f C2_gf_pb ∧
                   j6eRootSliceAnchoredTo oldO₃_x3 C3_gf_x3 ∧
                   IsIndependentOperatorObjectV2 Λ O₁_gf ∧ IsIndependentOperatorObjectV2 Λ O₃_gf ∧
                   IsOpFiniteRefinementV2 O₁ O₁_gf p1_gf ∧ IsOpFiniteRefinementV2 O₃ O₃_gf p3_gf ∧
                   j6eIsAnchoredRefLift O₁ O₃ O₁_gf O₃_gf p1_gf p3_gf
                     B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can (h4CompAffHom C_O₂ f.affHom g.affHom) K_gf x₃ root₁ oldO₃_x3 c_gf ∧
                   j6eCompDomainGuard O₁ O₂ f.affHom O₂ O₃ g.affHom O₁_gf O₃_gf c_gf.affHom
                     p1_gf mid_gf mid_gf p3_gf ∧
                   (∀ a b, c_gf.kOp a b = g.kOp (mid_gf b) (p3_gf b) ∘ f.kOp (p1_gf a) (mid_gf b)) ∧
                   (∀ a1 a2 b1 b2, c_gf.TOp a1 a2 b1 b2 =
                     j6CompUnit (g.kOp (mid_gf b1) (p3_gf b1))
                       (f.TOp (p1_gf a1) (p1_gf a2) (mid_gf b1) (mid_gf b2))
                       (g.TOp (mid_gf b1) (mid_gf b2) (p3_gf b1) (p3_gf b2))) ∧
                   (∀ a b, c_gf.FMod a b = FMod_g_x3 (mid_gf b) (p3_gf b) ∘ f.FMod (p1_gf a) (mid_gf b))) ∧
                  J6eNormalizedPaste Λ O₁ O₃ M₁.Q_can M₃.Q_can root₁ (M₁.oldQ_can 0 h0₁)
                    x₃ oldO₃_x3 (M₃.oldQ_can x₃ hx₃)
                    B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can K_gf
                    (h4CompAffHom C_O₂ f.affHom g.affHom) (h4CompAffHom C_Q₂ h_CanRf h_CanRg)
                    B₁.data.h_beta B₃.data.h_beta B₁.data.betaLeg B₃.data.betaLeg
                    O₁_gf O₃_gf p1_gf p3_gf c_gf) ∧
     -- (3b) Conditioned finite diagram naturality over explicit Fin k directed paths
     --      sharing syntactically v ↦ β(O v) at every vertex v : V
     (∀ (Λ : ℂ) {V E : Type} [Fintype V] [Fintype E]
        (src tgt : E → V)
        (ι : V → Type) [∀ v : V, Fintype (ι v)]
        (α_r : V → Type) [∀ v : V, Fintype (α_r v)]
        (O : ∀ v : V, IndependentOperatorTuple (ι v))
        (root : ∀ v : V, H4OriginalRootAtEndpointV1 (α := α_r v) (O v) 0)
        (hO : ∀ v : V, IsIndependentOperatorObjectV2 Λ (O v)),
      let B : ∀ v : V, J6eObjectBetaEntry Λ (O v) (root v) Can := fun v => β Λ (O v) (root v) (hO v)
      let M : V → J6eCanonicalModelData Λ := fun v => Can Λ (B v).gE (B v).hgE
      ∃ δ_diag : V → ℝ,
        (∀ v : V, 0 < δ_diag v ∧ δ_diag v ≤ (B v).data.ρ_O) ∧
        ∀ (h_e : ∀ e : E, CalibratedAffineHom (ι (src e)) (ι (tgt e)))
          (s_e : E → FullSpinGroup.Spin),
          (∀ e : E,
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (O (tgt e)))
              ((B (tgt e)).data.ρ_O) ((M (tgt e)).E_can) ((M (tgt e)).φ_can) ((M (tgt e)).ψ_can)
              (h_e e) (s_e e) ∧
            (M (tgt e)).ψ_can ((h_e e).base 0) ∈ Metric.ball (0 : Point) (δ_diag (tgt e))) →
          -- Edgewise naturality with the SINGLE vertex assignment v ↦ B v
          ∃ h_CanRe : ∀ e : E,
              CalibratedAffineHom (Fin (M (src e)).n_can) (Fin (M (tgt e)).n_can),
            (∀ e : E,
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine (M (src e)).Q_can) (opToCalibratedAffine (M (tgt e)).Q_can)
                ((B (tgt e)).data.ρ_O) ((M (tgt e)).E_can) ((M (tgt e)).φ_can) ((M (tgt e)).ψ_can)
                (h_CanRe e) (s_e e) ∧
              (h_CanRe e).base = (h_e e).base ∧
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (M (tgt e)).Q_can)
                (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (B (tgt e)).data.h_beta,
                  s_e e)
                (h4CompAffHom (opToCalibratedAffine (M (src e)).Q_can) (B (src e)).data.h_beta
                  (h_CanRe e), s_e e)) ∧
            -- Pathwise determinism, coherence, central-spin separation, and naturality
            -- across any two Fin k directed paths from v_s to v_t
            (∀ (v_s v_t : V) (k1 k2 : ℕ)
                (v1 : Fin (k1 + 1) → V) (e1 : Fin k1 → E)
                (base1 : Fin (k1 + 1) → MPt → MPt) (spin1 : Fin (k1 + 1) → FullSpinGroup.Spin)
                (v2 : Fin (k2 + 1) → V) (e2 : Fin k2 → E)
                (base2 : Fin (k2 + 1) → MPt → MPt) (spin2 : Fin (k2 + 1) → FullSpinGroup.Spin),
              v1 0 = v_s → v1 ⟨k1, Nat.lt_succ_self k1⟩ = v_t →
              (∀ i : Fin k1, src (e1 i) = v1 i.castSucc ∧ tgt (e1 i) = v1 i.succ) →
              base1 0 = id → spin1 0 = 1 →
              (∀ i : Fin k1,
                base1 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e1 i)).base (base1 i.castSucc u)) ∧
                IsArrowComposite (M (v1 i.succ)).hN_can (B (v1 i.succ)).data.ρ_O (M (v1 i.succ)).E_can
                  ((M (v1 i.succ)).ψ_can ((h_e (e1 i)).base 0)) (s_e (e1 i))
                  ((M (v1 i.castSucc)).ψ_can (base1 i.castSucc 0)) (spin1 i.castSucc)
                  ((M (v1 i.succ)).ψ_can (base1 i.succ 0)) (spin1 i.succ)) →
              v2 0 = v_s → v2 ⟨k2, Nat.lt_succ_self k2⟩ = v_t →
              (∀ i : Fin k2, src (e2 i) = v2 i.castSucc ∧ tgt (e2 i) = v2 i.succ) →
              base2 0 = id → spin2 0 = 1 →
              (∀ i : Fin k2,
                base2 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e2 i)).base (base2 i.castSucc u)) ∧
                IsArrowComposite (M (v2 i.succ)).hN_can (B (v2 i.succ)).data.ρ_O (M (v2 i.succ)).E_can
                  ((M (v2 i.succ)).ψ_can ((h_e (e2 i)).base 0)) (s_e (e2 i))
                  ((M (v2 i.castSucc)).ψ_can (base2 i.castSucc 0)) (spin2 i.castSucc)
                  ((M (v2 i.succ)).ψ_can (base2 i.succ 0)) (spin2 i.succ)) →
              let b1 := base1 ⟨k1, Nat.lt_succ_self k1⟩
              let s1 := spin1 ⟨k1, Nat.lt_succ_self k1⟩
              let b2 := base2 ⟨k2, Nat.lt_succ_self k2⟩
              let s2 := spin2 ⟨k2, Nat.lt_succ_self k2⟩
              -- (i) Path determinism on BOTH O-side and Can-side along (v1, e1) and (v2, e2)
              ((∀ (base1' : Fin (k1 + 1) → MPt → MPt) (spin1' : Fin (k1 + 1) → FullSpinGroup.Spin),
                  base1' 0 = id → spin1' 0 = 1 →
                  (∀ i : Fin k1,
                    base1' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_CanRe (e1 i)).base (base1' i.castSucc u)) ∧
                    IsArrowComposite (M (v1 i.succ)).hN_can (B (v1 i.succ)).data.ρ_O (M (v1 i.succ)).E_can
                      ((M (v1 i.succ)).ψ_can ((h_CanRe (e1 i)).base 0)) (s_e (e1 i))
                      ((M (v1 i.castSucc)).ψ_can (base1' i.castSucc 0)) (spin1' i.castSucc)
                      ((M (v1 i.succ)).ψ_can (base1' i.succ 0)) (spin1' i.succ)) →
                  base1' ⟨k1, Nat.lt_succ_self k1⟩ =ᶠ[𝓝 (0 : Point)] b1 ∧
                  spin1' ⟨k1, Nat.lt_succ_self k1⟩ = s1) ∧
               (∀ (base2' : Fin (k2 + 1) → MPt → MPt) (spin2' : Fin (k2 + 1) → FullSpinGroup.Spin),
                  base2' 0 = id → spin2' 0 = 1 →
                  (∀ i : Fin k2,
                    base2' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_CanRe (e2 i)).base (base2' i.castSucc u)) ∧
                    IsArrowComposite (M (v2 i.succ)).hN_can (B (v2 i.succ)).data.ρ_O (M (v2 i.succ)).E_can
                      ((M (v2 i.succ)).ψ_can ((h_CanRe (e2 i)).base 0)) (s_e (e2 i))
                      ((M (v2 i.castSucc)).ψ_can (base2' i.castSucc 0)) (spin2' i.castSucc)
                      ((M (v2 i.succ)).ψ_can (base2' i.succ 0)) (spin2' i.succ)) →
                  base2' ⟨k2, Nat.lt_succ_self k2⟩ =ᶠ[𝓝 (0 : Point)] b2 ∧
                  spin2' ⟨k2, Nat.lt_succ_self k2⟩ = s2)) ∧
              -- (ii) Pathwise coherence, central-spin separation, and naturality via the SINGLE v ↦ B v
              ((M v_t).ψ_can (b1 0) ∈ Metric.ball (0 : Point) (δ_diag v_t) →
               (M v_t).ψ_can (b2 0) ∈ Metric.ball (0 : Point) (δ_diag v_t) →
               ∀ {α_t1 α_t2 γ₁ γ₂ : Type} [Fintype α_t1] [Fintype α_t2] [Fintype γ₁] [Fintype γ₂]
                 (c_p c_q : OpPhysicalComparison (ι v_s) (ι v_t))
                 (oldO_t1 : H4OriginalRootAtEndpointV1 (α := α_t1) (O v_t) (c_p.affHom.base 0))
                 (oldO_t2 : H4OriginalRootAtEndpointV1 (α := α_t2) (O v_t) (c_q.affHom.base 0))
                 {r_s : MPt → ι v_s → H3ModQ → Prop} {r_t : MPt → ι v_t → H3ModQ → Prop}
                 (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O v_s)
                   (fun _ => (0 : MPt)) r_s)
                 (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v_t)
                   (fun _ => c_p.affHom.base 0) r_t)
                 (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v_t)
                   (fun _ => c_q.affHom.base 0) r_t),
                 c_p.affHom.base =ᶠ[𝓝 (0 : Point)] b1 → c_p.spin = s1 →
                 c_q.affHom.base =ᶠ[𝓝 (0 : Point)] b2 → c_q.spin = s2 →
                 j6eRootSliceAnchoredTo (root v_s) Cs →
                 j6eRootSliceAnchoredTo oldO_t1 Ct1 →
                 j6eRootSliceAnchoredTo oldO_t2 Ct2 →
                 (∀ h0 : c_p.affHom.base 0 = c_q.affHom.base 0, h0 ▸ Ct1 = Ct2) →
                 IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t)
                   (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can c_p Cs Ct1 →
                 IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t)
                   (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can c_q Cs Ct2 →
                 ((b1 =ᶠ[𝓝 (0 : Point)] b2 ∧ s1 = s2) →
                   j6eUniqueCompIsoWithShadow (O v_s) (O v_t) c_p c_q ∧
                   ∃ (h_CanPath : CalibratedAffineHom (Fin (M v_s).n_can) (Fin (M v_t).n_can))
                     (h0_s : (0 : MPt) ∈ (M v_s).W_can)
                     (hxt1 : (B v_t).data.h_beta.base (c_p.affHom.base 0) ∈ (M v_t).W_can)
                     (hxt2 : (B v_t).data.h_beta.base (c_q.affHom.base 0) ∈ (M v_t).W_can),
                     h_CanPath.base =ᶠ[𝓝 (0 : MPt)] b1 ∧
                     J6eActualNaturalitySquare Λ (O v_s) (O v_t) (M v_s).Q_can (M v_t).Q_can
                       c_p (root v_s) oldO_t1 ((M v_s).oldQ_can 0 h0_s)
                       (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can
                       (B v_s).data.h_beta (B v_t).data.h_beta
                       ((M v_t).oldQ_can ((B v_t).data.h_beta.base (c_p.affHom.base 0)) hxt1)
                       (B v_s).data.betaLeg (B v_t).data.betaLeg h_CanPath ∧
                     J6eActualNaturalitySquare Λ (O v_s) (O v_t) (M v_s).Q_can (M v_t).Q_can
                       c_q (root v_s) oldO_t2 ((M v_s).oldQ_can 0 h0_s)
                       (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can
                       (B v_s).data.h_beta (B v_t).data.h_beta
                       ((M v_t).oldQ_can ((B v_t).data.h_beta.base (c_q.affHom.base 0)) hxt2)
                       (B v_s).data.betaLeg (B v_t).data.betaLeg h_CanPath) ∧
                 (s1 ≠ s2 → ¬ OpPhysicalHomEquivV2 (O v_s) (O v_t) c_p c_q))))) ∧
    -- =========================================================================
    -- CLAUSE (4): Source-Side α_A = Can(η_A) ∘ β_{𝒮_op A} from the same
    --             (Can, β) — General, Naturality/Diagrams, & Wired onto (P, pick)
    -- =========================================================================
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
          -- Exact factorization α_A = Can(η_A) ∘ β_{O_A} from the same B_A!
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
        -- (4b.2) Actual Theorem 9.10 counit 𝒮_op 𝒟_op Q ≃ Q feeds directly into the same β(out.tuple) and β(Q).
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
                -- Both directions of the 9.10 counit commute with the same B_new and B_Q!
                CalibratedAffineComparisonGermEq (opToCalibratedAffine out.tuple)
                  (opToCalibratedAffine M_Q.Q_can)
                  (h4CompAffHom (opToCalibratedAffine Q) h_counit B_Q.data.h_beta)
                  (h4CompAffHom (opToCalibratedAffine M_new.Q_can) B_new.data.h_beta h_CanTo) ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine Q)
                  (opToCalibratedAffine M_new.Q_can)
                  (h4CompAffHom (opToCalibratedAffine out.tuple) h_counitInv B_new.data.h_beta)
                  (h4CompAffHom (opToCalibratedAffine M_Q.Q_can) B_Q.data.h_beta h_CanFrom) ∧
                -- Full S2 actual-representative commuting squares on BOTH directions of the 9.10 counit
                -- using the same B_new.data.betaLeg and B_Q.data.betaLeg.
                J6eFixedMarkLegSquare Λ out.tuple Q M_new.Q_can M_Q.Q_can
                  root_new (M_Q.oldQ_can 0 h0_Q) counitLeg canToLeg
                  B_new.data.betaLeg B_Q.data.betaLeg ∧
                J6eFixedMarkLegSquare Λ Q out.tuple M_Q.Q_can M_new.Q_can
                  root_Q (M_new.oldQ_can 0 h0_new) counitLeg.symm canToLeg.symm
                  B_Q.data.betaLeg B_new.data.betaLeg)))

end ProjectiveTwistorEinsteinGerms.Cards

end
