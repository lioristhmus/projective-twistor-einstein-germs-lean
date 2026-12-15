module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- On the same retained counit witness, read the alpha comparison of
the actual regenerated output at the very same original root and beta
entry. No output or root is selected independently in the alpha clause. -/
def T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1 : Prop :=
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
        ∀ {k : ℕ} {ι V E U C α γ : Type}
          [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
          {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
          {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
          {sites : Set (H1PassivePointV1 k)}
          (B : H1BoundedIndependentFamilyV2 (α := α) (β := γ) a Tin R D L O sites)
          (uRet : H1PassiveParameterV1 k), uRet ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
          let Q := O uRet.1 uRet.2
          ∀ (root_Q : H4OriginalRootAtEndpointV1 (α := α) Q 0),
          h4EndpointKeepsRootAtlasV1 B.rootAtlas (uRet,0) root_Q →
          ∀ (Λ : ℂ) (hQ : IsIndependentOperatorObjectV2 Λ Q)
            (G : MetricField) (_hG : IsMarkedEinsteinGerm Λ G),
          CalibratedAffineRecovers (opToCalibratedAffine Q) G →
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
                  B_Q.data.betaLeg B_new.data.betaLeg ∧
                (∀ (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm Λ g_A),
                  CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g_A →
                  let M_gA := Can Λ g_A hg_A;
                    germPlusRecord Λ B_new.gE = germPlusRecord Λ g_A ∧
                    germMinusRecord Λ B_new.gE = germMinusRecord Λ g_A ∧
                    ∃ (η_A : MPt → MPt)
                      (h_CanEta : CalibratedAffineHom (Fin M_new.n_can) (Fin M_gA.n_can))
                      (h_CanEtaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin M_new.n_can))
                      (h_alpha : CalibratedAffineHom (Fin out.n) (Fin M_gA.n_can))
                      (h_alphaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin out.n))
                      (canEtaLeg : J6eFixedMarkLegData Λ M_new.Q_can M_gA.Q_can)
                      (alphaLeg : J6eFixedMarkLegData Λ out.tuple M_gA.Q_can)
                      (h0_r : (0 : MPt) ∈ M_new.W_can) (h0_g : (0 : MPt) ∈ M_gA.W_can),
                      IsFixedMarkIsometryVia η_A B_new.gE g_A ∧
                      h_alpha = h4CompAffHom (opToCalibratedAffine M_new.Q_can) B_new.data.h_beta h_CanEta ∧
                      IsCalibratedAffineComparison (opToCalibratedAffine out.tuple)
                        (opToCalibratedAffine M_gA.Q_can) h_alpha ∧
                      h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
                      IsValidJ6eFixedMarkLegData Λ M_new.Q_can M_gA.Q_can h_CanEta h_CanEtaInv
                        (M_new.oldQ_can 0 h0_r) (M_gA.oldQ_can 0 h0_g) canEtaLeg ∧
                      IsValidJ6eFixedMarkLegData Λ out.tuple M_gA.Q_can h_alpha h_alphaInv
                        root_new (M_gA.oldQ_can 0 h0_g) alphaLeg ∧
                      J6eFixedMarkLegComp Λ out.tuple M_new.Q_can M_gA.Q_can
                        root_new (M_gA.oldQ_can 0 h0_g) B_new.data.betaLeg canEtaLeg alphaLeg ∧
                      J6SourceSideAlphaComparison Λ out.tuple (fun _ : MPt => (0 : MPt))
                        out.root B_new.gE g_A))

end ProjectiveTwistorEinsteinGerms.Cards

end
