module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3c: exact Clause (1b) — coherent moving-square transport (`J6eTransportSquare`)
between any two eligible choices `(Can₁, β₁)` and `(Can₂, β₂)` across all `Λ : ℂ`. -/
def T_j_6e_h3c_clause_1b_transport_square_v1 : Prop :=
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
                    tauLeg₁ tauLeg₂ h_CanRf₁ h_CanRf₂))

end ProjectiveTwistorEinsteinGerms.Cards

end
