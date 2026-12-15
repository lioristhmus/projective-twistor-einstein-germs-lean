module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_h1_faithful_separated_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- One actual cap of the original separated relative space at each
retained incidence suffices to produce the existing paired lift on
those very same original fibres, roots and kept parameters. This is
existence, not yet the independence of arbitrary choices of lifts. -/
def T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      {P_sky : Set (H1PassivePointV1 k)}
      (K_sym Ω₀ : Set (H1PassiveParameterV1 k)),
      H1RelativeContactSkyCoordinatesV1 F.param P_sky
        (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
      IsPairedLorentzCompatibleOpFamilyV1Projective F K_sym Ω₀ →
      let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω₀ i)
      let Kc : Set (H1PassivePointV1 k) :=
        {w | w ∈ F.base.pointCore ∧ w.1 ∈ Ω₀ ∧ w.2 = 0}
      let S := h4c2dRetainedSkyInputsV1 Kc ∅ (fun _ => False)
      ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] (cap : ∀ i, Set (A i)) (e : ∀ i, ↥(cap i) → Z),
        (∀ i, IsOpen (cap i)) → (∀ i, Topology.IsOpenEmbedding (e i)) →
        (∀ i j (x : ↥(cap i)) (y : ↥(cap j)),
          e i x = e j y ↔
            x.val.val.1 = y.val.val.1 ∧ AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY
              (O x.val.val.1.1 x.val.val.1.2).phiY (i,x.val.val.2) (j,y.val.val.2)) →
        (∀ u : ↥S, ∃ (i : ι) (x : ↥(cap i)),
          x.val.val.1 = u.val.1.1 ∧
          AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
            (O u.val.1.1.1 u.val.1.1.2).phiY
            (h4c2dRetainedSkyReadV1 O u.val) (i,x.val.val.2)) →
      ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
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
        IsPairedLorentzRealFamilyLiftV1Projective F K_sym Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
          h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
          q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
          G gN F_N φ_exp ψ_exp γ_N P_LT ∧
        -- B8 is a conclusion for every chart, including its paired chart.
        (∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m →
          ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n) (y : P9Pt),
            AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 ab1 ab2 z) (ref m j, y) →
            y ∈ (R m p).UY j →
            AtlasInChart (R m p).OY ((R m p).Q 0 ab1 ab2 z) j)

end ProjectiveTwistorEinsteinGerms.Cards

end
