module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4b: Clause (4b) of `T_j_6e_shared_beta_naturality_v1` verbatim for any valid germ-invariant `Can` and valid `β`: wiring of `pick.operator` and of both directions of the Theorem 9.10 counit onto the same `β`, across all `Λ : ℂ`. -/
def T_j_6e_h4b_pick_and_counit_wiring_v1 : Prop :=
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
                  B_Q.data.betaLeg B_new.data.betaLeg))

end ProjectiveTwistorEinsteinGerms.Cards

end
