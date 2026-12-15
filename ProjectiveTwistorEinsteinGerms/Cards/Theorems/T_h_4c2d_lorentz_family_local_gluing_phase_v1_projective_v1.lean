module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a2a2: Local Pairwise Overlap Nested Tubes & Exact Phase Agreement (`T_h_4c2d_lorentz_family_local_gluing_phase_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) providing Steps 1–5 of
off-diagonal local pairwise overlap gluing under B8:

Constructs an open parameter neighborhood `Ω_loc ∋ p₀` (`⊆ Ω₁ ∩ Ω₂`), a conic tube
`U_loc = h2ConicTube (p9ToH2Pt y₁₀) r ⊆ U_sq₁ j₁`, three nested open conic phase tubes
`(V_1, V_2, V_3)`, and a local sheaf-local inverse `phiInv_b1` of `(O p.1 p.2).phiOp b₁ b₂`, with:
- Joint continuity of `Φ_J1`, `Φ_b`, `Φ_a`, `Φ_J2inv` and fiberwise `MapsTo` / inverse identities;
- `f4FamilyIsAnalytic` preservation for `phiInv_b1`, `JOp₂_bar`, `O.phiOp a₁ a₂`, and `JOp₁`;
- Exact phase-map agreement `Φ_a p (Φ_J1 p q) = Φ_J2 p (Φ_b p q)` on `U_loc` for all `p ∈ Ω_loc`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a2a2: local nested conic tubes, family-analytic map preservation, and exact phase-map
agreement `Φ_a ∘ Φ_J1 = Φ_J2 ∘ Φ_b` on `(Ω_loc, U_loc)` under B8. -/
def T_h_4c2d_lorentz_family_local_gluing_phase_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)) (ρ₁ ρ₁_bar ρ₂ ρ₂_bar : ℝ)
    (n₁ n₂ : ℕ)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ chartSwap₁_bar : Fin n₁ → Fin n₁)
    (chartSwap₂ chartSwap₂_bar : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂))
    (h_to₁ h_to₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₁))
    (h_from₁ h_from₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) ι)
    (h_to₂ h_to₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₂))
    (h_from₂ h_from₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) ι)
    (J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar :
      H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff₁ J_aff₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂ J_aff₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂))
    (U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar : Fin n₁ → Set F1PhasePt)
    (U_ov₁ U_ov₁_bar : Fin n₁ → Fin n₁ → Set F1PhasePt)
    (U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar : Fin n₂ → Set F1PhasePt)
    (U_ov₂ U_ov₂_bar : Fin n₂ → Fin n₂ → Set F1PhasePt)
    (JOp₁ JOp₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym)
    (TOp₁ TOp₁_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₁ → F1ZSym)
    (ZOp₁ ZOp₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1ZSym)
    (jMod₁ jMod₁_bar : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (comp₁ comp₁_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₁) (Fin n₁))
    (JOp₂ JOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (TOp₂ TOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → Fin n₂ → F1ZSym)
    (ZOp₂ ZOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym)
    (jMod₂ jMod₂_bar : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (comp₂ comp₂_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₂) (Fin n₂))
    (V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar : Fin n₁ → Set H3ModQ)
    (q0₁ q0₁_bar : Fin n₁ → ℂ × ℂ) (rZ₁ rTh₁ rZ₁_bar rTh₁_bar : ℝ)
    (phi_st₁ phi_st₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1PhasePt → F1PhasePt)
    (straight₁ straight₁_bar : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym)
    (iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar :
      H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar : Fin n₂ → Set H3ModQ)
    (q0₂ q0₂_bar : Fin n₂ → ℂ × ℂ) (rZ₂ rTh₂ rZ₂_bar rTh₂_bar : ℝ)
    (phi_st₂ phi_st₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1PhasePt → F1PhasePt)
    (straight₂ straight₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar :
      H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (p₀ : H1PassiveParameterV1 k) (i₁ : Fin n₁) (i₂ : Fin n₂)
    (ab1 ab2 : Bool) (z₀ : ℂ × ℂ) (β₁ β₂ : β),
    let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
    let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
    let Rbar₁ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁) :=
      fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
    let Rbar₂ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) :=
      fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
    let Rbar₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) :=
      fun pb => conjOpTuple (R₂ (h4ConjParamV1 pb))
    let J_rev₁ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁) :=
      fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
    let J_rev₂ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) :=
      fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
    let J_rev₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) :=
      fun pb => conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
    let j₁ : Fin n₁ := chartSwap₁ i₁
    let j₂ : Fin n₂ := chartSwap₂ i₂
    let a₁ : ι := ref₁_bar i₁
    let a₂ : ι := ref₂_bar i₂
    let b₁ : ι := ref₁ j₁
    let b₂ : ι := ref₂ j₂
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let y₁₀ : P9Pt := atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z₀) j₁
    let y₂₀ : P9Pt := atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z₀) j₂
    let q₁ : F1PhasePt := f1ContactToPhase y₁₀ 1
    let q₂ : F1PhasePt := f1ContactToPhase y₂₀ 1
    let Φ_J1 : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁
    let Φ_J2 : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
    let Φ_J2_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun pb => opCompPhaseMap (Rbar₂_bar pb) (J_rev₂_bar pb) j₂ i₂
    let Φ_J2inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p r =>
      let s := Φ_J2_bar (h4ConjParamV1 p) (conjVec r.1, conjVec r.2)
      (conjVec s.1, conjVec s.2)
    let Φ_b : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => f1ContactSymplect ((O p.1 p.2).phiY b₁ b₂) ((O p.1 p.2).cY b₁ b₂)
    let ΦInv_b : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => f1ContactSymplect ((O p.1 p.2).phiY b₂ b₁) ((O p.1 p.2).cY b₂ b₁)
    let Φ_a : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => f1ContactSymplect ((h4ConjParamOpV1 O p).phiY a₁ a₂) ((h4ConjParamOpV1 O p).cY a₁ a₂)
    let qbar₁ : F1PhasePt := Φ_J1 p₀ q₁
    let qbar₂ : F1PhasePt := Φ_J2 p₀ q₂
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω₁ ρ₁ n₁ ref₁ ref₁_bar chartSwap₁ chartSwap₁_bar R₁ R₁_bar
      h_to₁ h_to₁_bar h_from₁ J_aff_orig₁ J_aff_orig₁_bar J_aff₁ J_aff₁_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ JOp₁ JOp₁_bar TOp₁ ZOp₁ ZOp₁_bar
      jMod₁ jMod₁_bar comp₁ V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ q0₁ rZ₁ rTh₁
      phi_st₁ straight₁ iso₁ isoInv₁ isoInv₁_bar τ_J₁ τ_J₁_bar →
    IsRootedOpRealFamilyChartV1Projective F f₁ Ωbar₁ ρ₁_bar n₁ ref₁_bar ref₁ chartSwap₁_bar chartSwap₁ R₁_bar R₁
      h_to₁_bar h_to₁ h_from₁_bar J_aff_orig₁_bar J_aff_orig₁ J_aff₁_bar J_aff₁
      U_tgt₁_bar U_tgt₁ U_sq₁_bar U_sq₁ U_ov₁_bar JOp₁_bar JOp₁ TOp₁_bar ZOp₁_bar ZOp₁
      jMod₁_bar jMod₁ comp₁_bar V_mod₁_bar V_mod₁ V_mid₁_bar V_mid₁ V_sq₁_bar q0₁_bar
      rZ₁_bar rTh₁_bar phi_st₁_bar straight₁_bar iso₁_bar isoInv₁_bar isoInv₁ τ_J₁_bar τ_J₁ →
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω₂ ρ₂ n₂ ref₂ ref₂_bar chartSwap₂ chartSwap₂_bar R₂ R₂_bar
      h_to₂ h_to₂_bar h_from₂ J_aff_orig₂ J_aff_orig₂_bar J_aff₂ J_aff₂_bar
      U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ JOp₂ JOp₂_bar TOp₂ ZOp₂ ZOp₂_bar
      jMod₂ jMod₂_bar comp₂ V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ q0₂ rZ₂ rTh₂
      phi_st₂ straight₂ iso₂ isoInv₂ isoInv₂_bar τ_J₂ τ_J₂_bar →
    IsRootedOpRealFamilyChartV1Projective F f₁ Ωbar₂ ρ₂_bar n₂ ref₂_bar ref₂ chartSwap₂_bar chartSwap₂ R₂_bar R₂
      h_to₂_bar h_to₂ h_from₂_bar J_aff_orig₂_bar J_aff_orig₂ J_aff₂_bar J_aff₂
      U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar JOp₂_bar JOp₂ TOp₂_bar ZOp₂_bar ZOp₂
      jMod₂_bar jMod₂ comp₂_bar V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar q0₂_bar
      rZ₂_bar rTh₂_bar phi_st₂_bar straight₂_bar iso₂_bar isoInv₂_bar isoInv₂ τ_J₂_bar τ_J₂ →
    (∀ p ∈ Ω₁, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₁) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref₁ j, y) →
      y ∈ (R₁ p).UY j → AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1' ab2' z') j) →
    (∀ p ∈ Ω₂, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₂) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref₂ j, y) →
      y ∈ (R₂ p).UY j → AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1' ab2' z') j) →
    p₀ ∈ Ω₁ ∩ Ω₂ →
    AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z₀) j₁ →
    AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z₀) j₂ →
    q₁ ∈ U_sq₁ j₁ → q₂ ∈ U_sq₂ j₂ →
    qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) →
    qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) →
    (F.base.opParent β₁).i = b₁ → (F.base.opParent β₁).j = b₂ →
    p₀ ∈ (F.base.opParent β₁).param → q₁ ∈ (F.base.opParent β₁).U_i →
    (F.base.opParent β₂).i = a₁ → (F.base.opParent β₂).j = a₂ →
    p₀bar ∈ (F.base.opParent β₂).param →
    (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i →
    ∃ (Ω_loc : Set (H1PassiveParameterV1 k)) (r : ℝ)
      (V_1 V_2 V_3 : Set F1PhasePt) (phiInv_b1 : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      let U_loc : Set F1PhasePt := h2ConicTube (p9ToH2Pt y₁₀) r
      IsOpen Ω_loc ∧ p₀ ∈ Ω_loc ∧ Ω_loc ⊆ Ω₁ ∩ Ω₂ ∧ 0 < r ∧
      U_loc ⊆ U_sq₁ j₁ ∧
      IsOpen V_1 ∧ f1IsConic V_1 ∧
      IsOpen V_2 ∧ f1IsConic V_2 ∧ V_2 ⊆ f1ConjPhaseSet (U_sq₂_bar i₂) ∧ V_2 ⊆ f1ConicSector ∧
      IsOpen V_3 ∧ f1IsConic V_3 ∧ V_3 ⊆ U_sq₂ j₂ ∧
      ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J1 x.1 x.2) (Ω_loc ×ˢ U_loc) ∧
      ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_b x.1 x.2) (Ω_loc ×ˢ U_loc) ∧
      ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_a x.1 x.2) (Ω_loc ×ˢ V_1) ∧
      ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J2inv x.1 x.2) (Ω_loc ×ˢ V_2) ∧
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_loc V_3 (fun p => phiInv_b1 p (f1ZCoordY c))) ∧
      (∀ P : H1PassiveParameterV1 k → F1ZSym,
        f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_3) P →
        f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) (fun pb => JOp₂_bar pb j₂ (P pb))) ∧
      (∀ P : H1PassiveParameterV1 k → F1ZSym,
        f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) P →
        f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_1)
          (fun pb => (O pb.1 pb.2).phiOp a₁ a₂ (P pb))) ∧
      (∀ P : H1PassiveParameterV1 k → F1ZSym,
        f4FamilyIsAnalytic 0 Ω_loc V_1 P →
        f4FamilyIsAnalytic 0 Ω_loc U_loc (fun p => JOp₁ p i₁ (P p))) ∧
      ∀ p ∈ Ω_loc,
        IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
        IsIndependentOperatorObjectV2 (L p.1 p.2) (h4ConjParamOpV1 O p) ∧
        U_loc ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
        U_loc ⊆ (O p.1 p.2).OOp b₁ b₂ ∧
        V_1 ⊆ (Rbar₁ p).UOp i₁ ∧ V_1 ⊆ (h4ConjParamOpV1 O p).OOp a₁ a₂ ∧
        V_2 ⊆ (h4ConjParamOpV1 O p).UOp a₂ ∧
        V_3 ⊆ (O p.1 p.2).UOp b₂ ∧ V_3 ⊆ opCompDtgt (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ j₂ ∧
        Set.MapsTo (Φ_b p) U_loc V_3 ∧ Set.MapsTo (Φ_J1 p) U_loc V_1 ∧
        Set.MapsTo (Φ_a p) V_1 V_2 ∧ Set.MapsTo (Φ_J2inv p) V_2 V_3 ∧
        ContinuousOn (ΦInv_b p) V_3 ∧
        f1IsSheafLocalOpMap U_loc V_3 (phiInv_b1 p) (ΦInv_b p) ∧
        (∀ q ∈ U_loc, ΦInv_b p (Φ_b p q) = q) ∧
        (∀ z ∈ V_3, Φ_b p (ΦInv_b p z) = z) ∧
        (∀ z ∈ V_3, Φ_J2inv p (Φ_J2 p z) = z) ∧
        (∀ r ∈ V_2, Φ_J2 p (Φ_J2inv p r) = r) ∧
        (∀ (W_3 V_tgt : Set F1PhasePt),
          IsOpen W_3 → f1IsConic W_3 → W_3 ⊆ V_3 →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_loc →
          Set.MapsTo (Φ_b p) V_tgt W_3 → Set.MapsTo (ΦInv_b p) W_3 V_tgt →
          ∀ m B, f1ZIsAnalytic m W_3 B → f1ZEqOn W_3 (phiInv_b1 p ((O p.1 p.2).phiOp b₁ b₂ B)) B) ∧
        ∀ q ∈ U_loc, Φ_a p (Φ_J1 p q) = Φ_J2 p (Φ_b p q)

end ProjectiveTwistorEinsteinGerms.Cards

end
