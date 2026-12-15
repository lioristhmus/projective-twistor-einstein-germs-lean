module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v1_payload_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The fixed-mark source comparison on a specified output and endpoint.
The root pin to the actual atlas is supplied by each caller below. -/
def thm912AlphaAtV2 (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    (Λ : ℂ) (out : SameRootedGeneratedOperator)
    (hInd : IsIndependentOperatorObjectV2 Λ out.tuple)
    (root_out : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0)
    (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm Λ g_A) : Prop :=
  let B_out := β Λ out.tuple root_out hInd
  let M_read := Can Λ B_out.gE B_out.hgE
  let M_gA := Can Λ g_A hg_A
  germPlusRecord Λ B_out.gE = germPlusRecord Λ g_A ∧
  germMinusRecord Λ B_out.gE = germMinusRecord Λ g_A ∧
  ∃ (η_A : MPt → MPt)
    (h_CanEta : CalibratedAffineHom (Fin M_read.n_can) (Fin M_gA.n_can))
    (h_CanEtaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin M_read.n_can))
    (h_alpha : CalibratedAffineHom (Fin out.n) (Fin M_gA.n_can))
    (h_alphaInv : CalibratedAffineHom (Fin M_gA.n_can) (Fin out.n))
    (canEtaLeg : J6eFixedMarkLegData Λ M_read.Q_can M_gA.Q_can)
    (alphaLeg : J6eFixedMarkLegData Λ out.tuple M_gA.Q_can)
    (h0_r : (0 : MPt) ∈ M_read.W_can) (h0_g : (0 : MPt) ∈ M_gA.W_can),
    IsFixedMarkIsometryVia η_A B_out.gE g_A ∧
    h_alpha = h4CompAffHom (opToCalibratedAffine M_read.Q_can) B_out.data.h_beta h_CanEta ∧
    IsCalibratedAffineComparison (opToCalibratedAffine out.tuple)
      (opToCalibratedAffine M_gA.Q_can) h_alpha ∧
    h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
    IsValidJ6eFixedMarkLegData Λ M_read.Q_can M_gA.Q_can h_CanEta h_CanEtaInv
      (M_read.oldQ_can 0 h0_r) (M_gA.oldQ_can 0 h0_g) canEtaLeg ∧
    IsValidJ6eFixedMarkLegData Λ out.tuple M_gA.Q_can h_alpha h_alphaInv
      root_out (M_gA.oldQ_can 0 h0_g) alphaLeg ∧
    J6eFixedMarkLegComp Λ out.tuple M_read.Q_can M_gA.Q_can
      root_out (M_gA.oldQ_can 0 h0_g) B_out.data.betaLeg canEtaLeg alphaLeg ∧
    J6SourceSideAlphaComparison Λ out.tuple (fun _ : MPt => (0 : MPt))
      out.root B_out.gE g_A

/-- Read the very metric occurring in the old source comparison against
the new beta at the atlas of that same generated operator. -/
def thm912SourceAtV2 (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    (Λ : ℂ) (out : SameRootedGeneratedOperator) (g_read g_A : MetricField)
    (hg_A : IsMarkedEinsteinGerm Λ g_A) : Prop :=
  ∃ (hInd : IsIndependentOperatorObjectV2 Λ out.tuple)
    (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
    (∃ hk : root.keep = sameSourceKeep out.tuple, hk ▸ root.atlas = out.root) ∧
    g_read =ᶠ[𝓝 (0 : Point)] (β Λ out.tuple root hInd).gE ∧
    thm912AlphaAtV2 Can β Λ out hInd root g_A hg_A

/-- At the retained endpoint, the original decoded metric and the beta
metric determine the same canonical model. Both directions of the counit
and alpha use one regenerated output and one pinned endpoint. Alpha
targets the old decoded metric itself and every recovered marked metric. -/
def thm912RetainedAtV2 (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    (Λ : ℂ) {ι α : Type} [Fintype α] (Q : IndependentOperatorTuple ι)
    (root_Q : H4OriginalRootAtEndpointV1 (α := α) Q 0)
    (hQ : IsIndependentOperatorObjectV2 Λ Q) (G : MetricField)
    (hG : IsMarkedEinsteinGerm Λ G) : Prop :=
  let B_Q := β Λ Q root_Q hQ
  IsValidJ6eObjectBetaEntry Λ Q root_Q Can B_Q ∧
  G =ᶠ[𝓝 (0 : Point)] B_Q.gE ∧ Can Λ G hG = Can Λ B_Q.gE B_Q.hgE ∧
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
        CalibratedAffineComparisonGermEq (opToCalibratedAffine out.tuple)
          (opToCalibratedAffine M_Q.Q_can)
          (h4CompAffHom (opToCalibratedAffine Q) h_counit B_Q.data.h_beta)
          (h4CompAffHom (opToCalibratedAffine M_new.Q_can) B_new.data.h_beta h_CanTo) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine Q)
          (opToCalibratedAffine M_new.Q_can)
          (h4CompAffHom (opToCalibratedAffine out.tuple) h_counitInv B_new.data.h_beta)
          (h4CompAffHom (opToCalibratedAffine M_Q.Q_can) B_Q.data.h_beta h_CanFrom) ∧
        J6eFixedMarkLegSquare Λ out.tuple Q M_new.Q_can M_Q.Q_can
          root_new (M_Q.oldQ_can 0 h0_Q) counitLeg canToLeg
          B_new.data.betaLeg B_Q.data.betaLeg ∧
        J6eFixedMarkLegSquare Λ Q out.tuple M_Q.Q_can M_new.Q_can
          root_Q (M_new.oldQ_can 0 h0_new) counitLeg.symm canToLeg.symm
          B_Q.data.betaLeg B_new.data.betaLeg ∧
        thm912AlphaAtV2 Can β Λ out hNew root_new G hG ∧
        (∀ (g_A : MetricField) (hg_A : IsMarkedEinsteinGerm Λ g_A),
          CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g_A →
          thm912AlphaAtV2 Can β Λ out hNew root_new g_A hg_A)

/-- The source and retained-family selections of Theorem 9.12, with one
additional J.6 comparison on each selected operator. For a prescribed
real involution the root is the one underlying its old anchored lift.
Different retained-root witnesses are never asserted to be equal. -/
def D_9_12_original_selections_at_v2 (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  (∀ (Λ : ℂ) (h : MetricField) (hh : IsMarkedEinsteinGerm Λ h),
    ∃ δ ρ_in : ℝ,
      ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
        let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
        let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
        ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 Λ out.tuple ∧
          J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
          ∃ g g_read : MetricField,
            CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧
            normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
            germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h ∧
            FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
            g =ᶠ[𝓝 (0 : Point)] g_read ∧
            J6SourceSideAlphaComparison Λ out.tuple (fun _ => (0 : MPt)) out.root g_read h ∧
            thm912SourceAtV2 Can β Λ out g_read h hh) ∧
  (∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a), let a₀ := singleGenerationInput Λ a; let ha₀ := sameRootedSingleInput Λ a ha
     ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v), let out := pick.operator a₀ ha₀ u v 0 h0
       IsIndependentOperatorObjectV2 Λ out.tuple ∧ IsCalibratedAffineObject Λ (opToCalibratedAffine out.tuple) ∧ J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
       ∃ (g g_read : MetricField), CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ ∃ hg : IsMarkedEinsteinGerm Λ g, normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
         germPlusRecord Λ g = generationPlus a ∧ germMinusRecord Λ g = generationMinus a ∧
         g =ᶠ[𝓝 (0 : Point)] g_read ∧ J6SourceSideAlphaComparison Λ out.tuple (fun _ => (0 : MPt)) out.root g_read g ∧
         thm912SourceAtV2 Can β Λ out g_read g hg ∧
         ∀ δ' ρ' : ℝ, IsOriginalInput (germInput Λ g δ' ρ') → OriginalInputEquiv (germInput Λ g δ' ρ') a) ∧
  ∀ {k : ℕ} {ι V E U C α γ₀ : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
     (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C) (L : GenerationParam k → ℂ → ℂ)
     (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) (sites : Set (H1PassivePointV1 k)) (R : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites),
     let B := R.param; let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad; let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
     let Λ := fun s : H1PassiveParameterV1 k => L s.1 s.2; let Qh := h1CanonicalHomogeneousSkyV1 O
     ∃ P_open : Set (H1PassivePointV1 k), IsOpen P_open ∧ R.base.pointCore ⊆ P_open ∧ P_open ⊆ R.skyParent ∧ H1RelativeContactSkyCoordinatesV1 B P_open Cf Qh ∧
       ∃ (Ω : Set (H1PassiveParameterV1 k)) (r : ℝ) (G : H1PassiveParameterV1 k × MPt → Matrix Index Index ℂ) (Cbd R₀ : ℝ),
         let Up := fun t : H1PassiveParameterV1 k => germPlusRecord (Λ t) (fun x => G (t, x)); let Um := fun t : H1PassiveParameterV1 k => germMinusRecord (Λ t) (fun x => G (t, x))
         IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball (0 : MPt) r ⊆ P_open ∧
         (∀ j l, AnalyticOnNhd ℂ (fun p => G p j l) (Ω ×ˢ Metric.ball (0 : MPt) r)) ∧ (∀ p ∈ Ω ×ˢ Metric.ball (0 : MPt) r, (G p).det ≠ 0 ∧ ∀ j l, G p j l = G p l j) ∧ AnalyticOnNhd ℂ Λ Ω ∧
         (∀ s ∈ Ω, G (s, 0) = FixedTangent.metric ∧ CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧ IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧ ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g → (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g) ∧
         0 < Cbd ∧ 0 < R₀ ∧ (∀ t ∈ Ω, ∀ n : ℕ, residueEvNormPlus n (Up t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧ residueEvNormMinus n (Um t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
         (∀ n a' j : ℕ, AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a' j) Ω ∧ AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a' j) Ω) ∧
         (∀ (m : ℕ) (e : (Fin m → ℂ) ≃L[ℂ] H1PassiveParameterV1 k), let T := e ⁻¹' Ω
           IsResidueHoloPlusFamily m T (fun t => Up (e t)) ∧ IsResidueHoloMinusFamily m T (fun t => Um (e t)) ∧
           ∃ δ ρ : ℝ, IsCechBoundedFamily m T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧ IsCechBoundedFamily m T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
             ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p) (residueEncoderPlus (Up (e t)) p) ∧ HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p) (residueEncoderMinus (Um (e t)) p)) ∧
         ∀ u ∈ K, (u, (0 : MPt)) ∈ R.base.pointCore ∧
           ∃ (hO : IsIndependentOperatorObjectV2 (Λ u) (O u.1 u.2))
             (hG : IsMarkedEinsteinGerm (Λ u) (fun x => G (u, x))),
              normalProlongationLambda (fun x => G (u, x)) (fun _ => 1) 0 = Λ u ∧
           (∃ g_diag : MetricField, J6SimultaneousOutputDiagram (Λ u) (O u.1 u.2) g_diag ∧ (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g_diag) ∧
           (∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0, h4EndpointKeepsRootAtlasV1 R.base.rootAtlas (u, 0) K_ep ∧
             let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O u.1 u.2) (fun _ => 0) :=
               { index := K_ep.atlas.index, X := K_ep.atlas.X, V := K_ep.atlas.V, open_base := K_ep.atlas.open_base, open_angle := K_ep.atlas.open_angle, standard := K_ep.atlas.standard, line := K_ep.atlas.line, lift := K_ep.atlas.lift, flat := K_ep.atlas.flat, flat_iso := K_ep.atlas.flat_iso, square := K_ep.atlas.square, angular := K_ep.atlas.angular }
             HasSameRootedIndependentCounitAt P pick (Λ u) (O u.1 u.2) (fun _ => 0) R_old ∧
             thm912RetainedAtV2 P pick Can β (Λ u) (O u.1 u.2) K_ep hO (fun x => G (u, x)) hG ∧
             ∀ g : MetricField, CalibratedAffineRecovers (Cf u) g → (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g ∧ germPlusRecord (Λ u) g = Up u ∧ germMinusRecord (Λ u) g = Um u ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ u) ∧
           ∀ (Λ_r : ℝ), Λ u = (Λ_r : ℂ) →
           ∀ (J_p : CalibratedAffineHom ι ι),
             IsCalibratedAffineRealityInvolution (Cf u) J_p →
             ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0,
               thm912RetainedAtV2 P pick Can β (Λ u) (O u.1 u.2) K_ep hO (fun x => G (u, x)) hG ∧
               ∃ (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι)
               (chartSwap_p : Fin n → Fin n)
               (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι)
               (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
               (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym)
               (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec)
               (comp_p : OpPhysicalComparison (Fin n) (Fin n))
               (γ : Type) (fγ : Fintype γ),
               letI := fγ
               let RpBar := conjOpTuple R_p
               let keepP : MPt → Fin n → H3ModQ → Prop :=
                 fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c
               let keepPBar : MPt → Fin n → H3ModQ → Prop :=
                 fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ RpBar.modDom 0 c
               ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => RpBar)
                   (fun _ => (0 : MPt)) keepPBar)
                 (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R_p)
                   (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) keepP)
                 (old_p : γ → α),
                 h4EndpointKeepsRootAtlasV1 R.base.rootAtlas (u, (0 : MPt)) K_ep ∧
                 (conjCalibratedAffineHom J_aff_p).base 0 = 0 ∧
                 IsIndependentOperatorObjectV2 (Λ_r : ℂ) R_p ∧
                 IsIndependentOperatorObjectV2 (Λ_r : ℂ) RpBar ∧
                 IsOpFiniteRefinementV2 (O u.1 u.2) R_p ref_p ∧
                 (∀ i, chartSwap_p (chartSwap_p i) = i) ∧
                 h_to_p.base = id ∧ h_from_p.base = id ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine (O u.1 u.2)) (opToCalibratedAffine R_p) h_to_p ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O u.1 u.2)) h_from_p ∧
                 CalibratedAffineComparisonGermEq (opToCalibratedAffine (O u.1 u.2)) (opToCalibratedAffine (O u.1 u.2))
                   (h4CompAffHom (opToCalibratedAffine R_p) h_to_p h_from_p)
                   (idCalibratedAffineHom (opToCalibratedAffine (O u.1 u.2))) ∧
                 CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (opToCalibratedAffine R_p)
                   (h4CompAffHom (opToCalibratedAffine (O u.1 u.2)) h_from_p h_to_p)
                   (idCalibratedAffineHom (opToCalibratedAffine R_p)) ∧
                 IsCalibratedAffineRealityInvolution (opToCalibratedAffine R_p) J_aff_p ∧
                 CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p)
                   (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
                   (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O u.1 u.2)))
                     (h4CompAffHom (opToCalibratedAffine (O u.1 u.2)) h_from_p J_p)
                     (conjCalibratedAffineHom h_to_p)) ∧
                 (∀ c : γ, R.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧
                   (u, (0 : MPt)) ∈ R.base.rootAtlas.X (old_p c)) ∧
                 h4RootSliceStandardAtV1 Cbar_p ∧ h4RootSliceStandardAtV1 C_p ∧
                 (∀ c : γ, Cbar_p.index c = C_p.index c ∧ K_ep.atlas.index (old_p c) = ref_p (C_p.index c) ∧
                   Cbar_p.X c = Set.univ ∧ C_p.X c = Set.univ ∧
                   Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_p.V c}) ∧
                 h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
                 (∀ (c : γ) (s : MPt) (q : H3ModQ),
                   (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
                 (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
                 Cbar_p.flat 0 ((false, false), false) f1CalibratedConePt = RpBar.coneFrame 0 ∧
                 C_p.flat 0 ((false, false), false) f1CalibratedConePt = R_p.coneFrame 0 ∧
                 (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
                   Cbar_p.flat 0 I z = star (C_p.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
                 (∀ (c : γ) (q : H3ModQ),
                   (Cbar_p.line c).frame.line (0, q) 1 =
                     star ((C_p.line c).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
                 (∀ (c : γ) (s : MPt) (v : OpModSec),
                   Cbar_p.standard c s v = opModSecConj (C_p.standard c 0 (opModSecConj v))) ∧
                 (∀ (c : γ) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
                   (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
                   (v : H1RootGermRepV1 RpBar 0 (Cbar_p.index c) pt),
                   v.W ⊆ h1SymbolCone (Cbar_p.V c) →
                   h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
                     star ((C_p.line c).frame.line
                       (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                       opModPrincipal 0 (C_p.standard c 0 (opModSecConj v.rep.val))
                         (conjAngular pt.1) (star pt.2))) ∧
                 IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p jMod_p Cbar_p C_p ∧
                 comp_p.affHom = conjCalibratedAffineHom J_aff_p ∧ comp_p.spin = 1 ∧
                 (∀ i, comp_p.kOp i (chartSwap_p i) = JOp_p i ∧ comp_p.FMod i (chartSwap_p i) = jMod_p i) ∧
                 (∀ i j, comp_p.TOp i j (chartSwap_p i) (chartSwap_p j) = TOp_p i j) ∧
                 (∀ h_eq : comp_p.affHom.base 0 = (conjCalibratedAffineHom J_aff_p).base 0,
                   IsRootedOpPhysicalComparisonV1 RpBar R_p 1 (fun _ => 1) id id comp_p
                     Cbar_p (h_eq.symm ▸ C_p)) ∧
                 (∀ s : ℂ, s ≠ 1 →
                   ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p
                     (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p)

end ProjectiveTwistorEinsteinGerms.Cards
end
