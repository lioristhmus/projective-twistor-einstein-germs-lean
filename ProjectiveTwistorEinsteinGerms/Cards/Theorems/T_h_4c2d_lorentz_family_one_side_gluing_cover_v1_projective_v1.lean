module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a2b2b: One-Sided Compact Sky & Closed-Core Gluing Cover (`T_h_4c2d_lorentz_family_one_side_gluing_cover_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`): given B7 + B8 +
closed sky-core predicates `(InCore₁, InCore₂)` pairwise `F.base.opParent`-covered at `p₀`, produces
an open parameter neighborhood `Ω_s ∋ p₀`, finite patch families `(U_u, P_u)` (unbarred) and
`(U_c, P_c)` (conjugate barred), and sky-covering buffered real-square tubes `W_sq` mapping into
`f1ConjPhaseSet (⋃ t, U_c j₁ j₂ t)` together with all-pairs `(InCore₁, InCore₂)` coverage.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a2b2b: one-sided compact sky & closed-core gluing cover producing finite patch lists
`(U_u, P_u)`, matching conjugate patches `(U_c, P_c)`, and sky-covering buffered `W_sq`. -/
def T_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1 : Prop :=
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
    (J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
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
    (iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar : Fin n₂ → Set H3ModQ)
    (q0₂ q0₂_bar : Fin n₂ → ℂ × ℂ) (rZ₂ rTh₂ rZ₂_bar rTh₂_bar : ℝ)
    (phi_st₂ phi_st₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1PhasePt → F1PhasePt)
    (straight₂ straight₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (p₀ : H1PassiveParameterV1 k)
    (InCore₁ : H1PassiveParameterV1 k → Fin n₁ → Bool → Bool → ℂ × ℂ → Prop)
    (InCore₂ : H1PassiveParameterV1 k → Fin n₂ → Bool → Bool → ℂ × ℂ → Prop),
    let Ωbar₁ := h4ConjParamV1 ⁻¹' Ω₁; let Ωbar₂ := h4ConjParamV1 ⁻¹' Ω₂; let p₀bar := h4ConjParamV1 p₀
    let Rbar₁ := fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
    let Rbar₂ := fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
    let Rbar₁_b := fun pb => conjOpTuple (R₁ (h4ConjParamV1 pb))
    let Rbar₂_b := fun pb => conjOpTuple (R₂ (h4ConjParamV1 pb))
    let J_rev₁ := fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
    let J_rev₂ := fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
    let J_rev₁_b := fun pb => conjCalibratedAffineHom (J_aff₁ (h4ConjParamV1 pb))
    let J_rev₂_b := fun pb => conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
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
    (∀ pb ∈ Ωbar₁, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₁) (y : P9Pt),
      AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (ref₁_bar j, y) →
      y ∈ (R₁_bar pb).UY j → AtlasInChart (R₁_bar pb).OY ((R₁_bar pb).Q 0 ab1' ab2' z') j) →
    (∀ p ∈ Ω₂, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₂) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref₂ j, y) →
      y ∈ (R₂ p).UY j → AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1' ab2' z') j) →
    (∀ pb ∈ Ωbar₂, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₂) (y : P9Pt),
      AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (ref₂_bar j, y) →
      y ∈ (R₂_bar pb).UY j → AtlasInChart (R₂_bar pb).OY ((R₂_bar pb).Q 0 ab1' ab2' z') j) →
    p₀ ∈ Ω₁ ∩ Ω₂ →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ (j₁ : Fin n₁) (j₂ : Fin n₂) (β₁ β₂ : β),
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        let q₁ := f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
        let q₂ := f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
        let qbar₁ := opCompPhaseMap (Rbar₁ p₀) (J_rev₁ p₀) i₁ j₁ q₁
        let qbar₂ := opCompPhaseMap (Rbar₂ p₀) (J_rev₂ p₀) i₂ j₂ q₂
        AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ ∧
        AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ ∧
        q₁ ∈ U_sq₁ j₁ ∧ q₂ ∈ U_sq₂ j₂ ∧
        qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) ∧
        qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) ∧
        (F.base.opParent β₁).i = ref₁ j₁ ∧ (F.base.opParent β₁).j = ref₂ j₂ ∧
        p₀ ∈ (F.base.opParent β₁).param ∧ q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
        (F.base.opParent β₂).i = ref₁_bar i₁ ∧ (F.base.opParent β₂).j = ref₂_bar i₂ ∧
        p₀bar ∈ (F.base.opParent β₂).param ∧
        (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
        (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j) →
    (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool),
      IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
        x.1 ∈ Ω₁ ∩ Ω₂ ∧ ¬ (InCore₁ x.1 j₁ ab1 ab2 x.2 ∧ InCore₂ x.1 j₂ ab1 ab2 x.2)}) →
    (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → InCore₁ p₀ j₁ ab1 ab2 z → InCore₂ p₀ j₂ ab1 ab2 z →
      ∃ (β₁ β₂ : β),
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        let q₁ := f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
        let q₂ := f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
        let qbar₁ := opCompPhaseMap (Rbar₁ p₀) (J_rev₁ p₀) i₁ j₁ q₁
        let qbar₂ := opCompPhaseMap (Rbar₂ p₀) (J_rev₂ p₀) i₂ j₂ q₂
        AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ ∧
        AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ ∧
        q₁ ∈ U_sq₁ j₁ ∧ q₂ ∈ U_sq₂ j₂ ∧
        qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) ∧
        qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) ∧
        (F.base.opParent β₁).i = ref₁ j₁ ∧ (F.base.opParent β₁).j = ref₂ j₂ ∧
        p₀ ∈ (F.base.opParent β₁).param ∧ q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
        (F.base.opParent β₂).i = ref₁_bar i₁ ∧ (F.base.opParent β₂).j = ref₂_bar i₂ ∧
        p₀bar ∈ (F.base.opParent β₂).param ∧
        (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
        (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j) →
    ∃ (Ω_s : Set (H1PassiveParameterV1 k))
      (N_u : Fin n₁ → Fin n₂ → ℕ)
      (U_u : ∀ i₁ i₂, Fin (N_u i₁ i₂) → Set F1PhasePt)
      (P_u : ∀ i₁ i₂, Fin (N_u i₁ i₂) → H1PassiveParameterV1 k → F1ZSym)
      (N_c : Fin n₁ → Fin n₂ → ℕ)
      (U_c : ∀ j₁ j₂, Fin (N_c j₁ j₂) → Set F1PhasePt)
      (P_c : ∀ j₁ j₂, Fin (N_c j₁ j₂) → H1PassiveParameterV1 k → F1ZSym)
      (W_sq : Fin n₁ → Fin n₂ → Set F1PhasePt),
      let Ω_s_bar := h4ConjParamV1 ⁻¹' Ω_s
      IsOpen Ω_s ∧ p₀ ∈ Ω_s ∧ Ω_s ⊆ Ω₁ ∩ Ω₂ ∧
      (∀ i₁ i₂ (t : Fin (N_u i₁ i₂)),
        let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
        let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (U_u i₁ i₂ t) ∧ f1IsConic (U_u i₁ i₂ t) ∧ U_u i₁ i₂ t ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_s (U_u i₁ i₂ t) (P_u i₁ i₂ t) ∧
        f4FamilyIsAnalytic 0 Ω_s (U_u i₁ i₂ t) (fun p => f1ZAdjoint 0 (P_u i₁ i₂ t p)) ∧
        ∀ p ∈ Ω_s,
          let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
          U_u i₁ i₂ t ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
          U_u i₁ i₂ t ⊆ O_p.OOp b₁ b₂ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (U_u i₁ i₂ t) (U_tgt₂ i₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (U_u i₁ i₂ t) (Obar_p.OOp a₁ a₂) ∧
          (∀ q ∈ U_u i₁ i₂ t,
            f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂) (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁ q) =
            opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) ∧
          g5IsNormalizedUnitary (U_u i₁ i₂ t) (P_u i₁ i₂ t p) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_u i₁ i₂ t →
            Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
              (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A))
                (g5Ad (P_u i₁ i₂ t p) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) ∧
      (∀ j₁ j₂ (t : Fin (N_c j₁ j₂)),
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (U_c j₁ j₂ t) ∧ f1IsConic (U_c j₁ j₂ t) ∧ U_c j₁ j₂ t ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_s_bar (U_c j₁ j₂ t) (P_c j₁ j₂ t) ∧
        f4FamilyIsAnalytic 0 Ω_s_bar (U_c j₁ j₂ t) (fun pb => f1ZAdjoint 0 (P_c j₁ j₂ t pb)) ∧
        ∀ pb ∈ Ω_s_bar,
          let O_pb := O pb.1 pb.2; let Obar_pb := h4ConjParamOpV1 O pb
          U_c j₁ j₂ t ⊆ opCompDtgt (Rbar₁_b pb) (R₁_bar pb) (J_rev₁_b pb) j₁ i₁ ∧
          U_c j₁ j₂ t ⊆ O_pb.OOp a₁ a₂ ∧
          Set.MapsTo (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂)) (U_c j₁ j₂ t) (U_tgt₂_bar j₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁_b pb) (J_rev₁_b pb) j₁ i₁) (U_c j₁ j₂ t) (Obar_pb.OOp b₁ b₂) ∧
          (∀ q ∈ U_c j₁ j₂ t,
            f1ContactSymplect (Obar_pb.phiY b₁ b₂) (Obar_pb.cY b₁ b₂) (opCompPhaseMap (Rbar₁_b pb) (J_rev₁_b pb) j₁ i₁ q) =
            opCompPhaseMap (Rbar₂_b pb) (J_rev₂_b pb) j₂ i₂ (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) ∧
          g5IsNormalizedUnitary (U_c j₁ j₂ t) (P_c j₁ j₂ t pb) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂_b pb).UOp j₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_c j₁ j₂ t →
            Set.MapsTo (fun q => opCompPhaseMap (Rbar₂_b pb) (J_rev₂_b pb) j₂ i₂
              (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp b₁ b₂ A))
                (g5Ad (P_c j₁ j₂ t pb) m (O_pb.phiOp a₁ a₂ (JOp₂_bar pb j₂ A)))) ∧
      (∀ j₁ j₂,
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (W_sq j₁ j₂) ∧ f1IsConic (W_sq j₁ j₂) ∧ W_sq j₁ j₂ ⊆ f1ConicSector ∧
        W_sq j₁ j₂ ⊆ ⋃ t : Fin (N_u i₁ i₂), U_u i₁ i₂ t ∧
        ∀ p ∈ Ω_s,
          let pbar := h4ConjParamV1 p; let O_p := O p.1 p.2
          W_sq j₁ j₂ ⊆ opPairedRealDsqV1 (R₁ p) (R₁_bar pbar) (J_aff₁ p) (J_aff₁_bar pbar) chartSwap₁_bar j₁ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (W_sq j₁ j₂)
            (opPairedRealDsqV1 (R₂ p) (R₂_bar pbar) (J_aff₂ p) (J_aff₂_bar pbar) chartSwap₂_bar j₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (W_sq j₁ j₂)
            (f1ConjPhaseSet (⋃ t : Fin (N_c j₁ j₂), U_c j₁ j₂ t))) ∧
      (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ (j₁ : Fin n₁) (j₂ : Fin n₂),
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) j₂ ∧
          f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) j₁) t ∈ W_sq j₁ j₂) ∧
      (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
        ∀ (j₁ : Fin n₁) (j₂ : Fin n₂),
          InCore₁ p j₁ ab1 ab2 z → InCore₂ p j₂ ab1 ab2 z →
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) j₂ ∧
          ∀ t : ℂ, t ≠ 0 →
            f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) j₁) t ∈
              ⋃ s : Fin (N_u (chartSwap₁_bar j₁) (chartSwap₂_bar j₂)), U_u (chartSwap₁_bar j₁) (chartSwap₂_bar j₂) s)

end ProjectiveTwistorEinsteinGerms.Cards

end
