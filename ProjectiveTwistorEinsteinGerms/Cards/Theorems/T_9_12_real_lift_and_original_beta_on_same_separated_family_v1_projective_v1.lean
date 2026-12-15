module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- The full paired lift chosen from the original separated real-slice
representative is the one compared to the same supplied canonical
assignment and the same beta on every original retained fibre.
Neither the recovered metric nor the root is selected a second time.
The theorem does not assert common refinement of arbitrary choices. -/
def T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      {P_sky : Set (H1PassivePointV1 k)}
      (realBase realRetained : Set (Fin k → ℝ)) (Can : J6eCanonicalModelAssignment)
      (βChosen : J6eObjectBetaAssignment Can),
      (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
      (∀ (Λ : ℂ) {j α' : Type} [Fintype α'] (O' : IndependentOperatorTuple j)
        (root : H4OriginalRootAtEndpointV1 (α := α') O' 0) (hO : IsIndependentOperatorObjectV2 Λ O'),
        IsValidJ6eObjectBetaEntry Λ O' root Can (βChosen Λ O' root hO)) →
      H1RelativeContactSkyCoordinatesV1 F.param P_sky
        (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      let K_R : Set (H1PassiveParameterV1 k) :=
        h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
      ∀ (Vg : Set (H1PassiveParameterV1 k)), IsOpen Vg → K_R ⊆ Vg →
      Vg ⊆ F.param →
      let Kc : Set (H1PassivePointV1 k) :=
        {w | w ∈ F.base.pointCore ∧ w.1 ∈ Vg ∧ w.2 = 0}
      H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := Z) F Vg Kc ∅ (fun _ => False) →
      ∃ (Ω₀ : Set (H1PassiveParameterV1 k))
        (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (M : ℕ) (paramSwap : Fin M → Fin M)
        (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
        (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
        (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
        (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
        (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
        (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
        (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
        (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
        (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
        (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
        (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
        (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
        (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
        (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
        (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
        (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        -- Automatic Identity-Theorem upgrade from real slice to paired complex neighborhood Ω₀
        IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
        -- Complete Part 1 paired complex lift verbatim (M1: includes rootAtlas.flat, G uniqueness,
        -- B5 triple-overlap associator cocycle, common uniform Gevrey-1 bounds, J.7, & jets)
        IsPairedLorentzRealFamilyLiftV1Projective F K_R Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
          h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
          q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
          G gN F_N φ_exp ψ_exp γ_N P_LT ∧
        (∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m →
          ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n) (y : P9Pt),
            AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 ab1 ab2 z) (ref m j, y) →
            y ∈ (R m p).UY j →
            AtlasInChart (R m p).OY ((R m p).Q 0 ab1 ab2 z) j) ∧
        -- Real-slice real-analyticity, real Lorentzian Einstein family gR, & real-compatible diagram D
        IsRealSliceDiagramAndRealAnalyticCompatV1Projective D L realBase realRetained Rrad M paramSwap Ω n
          chartSwap U_tgt U_sq U_ov V_mod V_sq JOp TOp ZOp straight τ_J
          ρ_N r_N K_N Tm_N gN F_N γ_N P_LT ∧
        ∀ p ∈ K_R, ∀ (root : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0),
          let g : MetricField := fun x => G (p,x)
          let Λ := L p.1 p.2
          ∃ (hO : IsIndependentOperatorObjectV2 Λ (O p.1 p.2)) (hg : IsMarkedEinsteinGerm Λ g),
            let b := βChosen Λ (O p.1 p.2) root hO
            CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g ∧
            IsValidJ6eObjectBetaEntry Λ (O p.1 p.2) root Can b ∧
            g =ᶠ[𝓝 (0 : Point)] b.gE ∧ Can Λ g hg = Can Λ b.gE b.hgE


end ProjectiveTwistorEinsteinGerms.Cards
end
