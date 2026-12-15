module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Read the source α comparison on the already specified exact
root of the same picked output, e.g. the one used by its retained
counit. The proof of independent admission is an arbitrary proof of
the same property, not a different β choice. -/
def T_9_12_recovered_output_alpha_at_specified_same_root_v1 : Prop :=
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
          CalibratedAffineRecovers (opToCalibratedAffine (pick.operator a ha u v p hp).tuple) g_A →
          let out := pick.operator a ha u v p hp
          ∀ (hInd : IsIndependentOperatorObjectV2 (a.label p) out.tuple)
            (root_out : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
            (∃ hk : root_out.keep = sameSourceKeep out.tuple, hk ▸ root_out.atlas = out.root) →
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
                out.root B_out.gE g_A))

end ProjectiveTwistorEinsteinGerms.Cards
end
