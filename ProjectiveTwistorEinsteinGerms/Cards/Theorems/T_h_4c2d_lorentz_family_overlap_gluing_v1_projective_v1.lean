module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a2b: Paired Sky-Covering Overlap Gluing (`T_h_4c2d_lorentz_family_overlap_gluing_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) delivering the
paired sky-covering holomorphic overlap gluing around any overlap point `p₀ ∈ Ω₁ ∩ Ω₂` under B7
(`F.base.opParent` sky coverage) and B8 (induced sky-chart membership):

1. **Clause (1) (Direct B7 + B8 sky-covering paired overlap gluing)**: produces an open parameter
   neighborhood `Ω_gl ∋ p₀` (`⊆ Ω₁ ∩ Ω₂`, conjugation-invariant when `h4ConjParamV1 p₀ = p₀`),
   `p`-independent open conic overlap domains `(W_gl, W_gl_bar)`, and unique jointly holomorphic
   normalized unitary comparison families `(P, P_bar)` satisfying
   `IsRootedOpRealFamilyOverlapGluingV1` on BOTH `(Ω_gl, Ω_gl)` and `(Ω_gl_bar, Ω_gl_bar)`
   (with literal equality `W_gl_bar = W_gl ∧ P_bar = P` in the self-conjugate case).
2. **Clause (2) (Closed-core all-pairs strengthening for B5 triple-overlap coverage)**: given
   additionally closed sky-core predicates `(InCore₁, InCore₂)` whose overlapping pairs at `p₀`
   are `F.base.opParent`-covered, ensures every `(InCore₁, InCore₂)` pair on `Ω_gl` lands inside
   `W_gl (chartSwap₁_bar j₁) (chartSwap₂_bar j₂)` (and every self-conjugate barred pair inside
   `W_gl_bar`), enabling non-vacuous B5 `W3` triple-overlap coverage in `s3-4b`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a2b: paired sky-covering holomorphic overlap gluing (`IsRootedOpRealFamilyOverlapGluingV1`
on both `Ω_gl` and `Ω_gl_bar`, with self-conjugate literal symmetry and closed-core all-pairs
strengthening for B5 triple-overlap coverage). -/
def T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1 : Prop :=
  -- (1) Direct B7 + B8 sky-covering paired overlap gluing around `p₀ ∈ Ω₁ ∩ Ω₂`
  (∀ {k : ℕ} {ι V E U C α β : Type}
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
      (p₀ : H1PassiveParameterV1 k),
      let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
      let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
      let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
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
      -- B8 induced sky-chart membership on `R₁, R₁_bar, R₂, R₂_bar`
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
      -- B7 sky-covering `F.base.opParent` overlap hypothesis at `p₀`
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (j₁ : Fin n₁) (j₂ : Fin n₂) (β₁ β₂ : β),
          let i₁ : Fin n₁ := chartSwap₁_bar j₁
          let i₂ : Fin n₂ := chartSwap₂_bar j₂
          let q₁ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
          let q₂ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
          let qbar₁ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₁_bar p₀bar))
              (conjCalibratedAffineHom (J_aff₁_bar p₀bar)) i₁ j₁ q₁
          let qbar₂ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₂_bar p₀bar))
              (conjCalibratedAffineHom (J_aff₂_bar p₀bar)) i₂ j₂ q₂
          AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ ∧
          q₁ ∈ U_sq₁ j₁ ∧ q₂ ∈ U_sq₂ j₂ ∧
          qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) ∧
          qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) ∧
          (F.base.opParent β₁).i = ref₁ j₁ ∧ (F.base.opParent β₁).j = ref₂ j₂ ∧
          p₀ ∈ (F.base.opParent β₁).param ∧
          q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
          (F.base.opParent β₂).i = ref₁_bar i₁ ∧ (F.base.opParent β₂).j = ref₂_bar i₂ ∧
          p₀bar ∈ (F.base.opParent β₂).param ∧
          (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
          (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j) →
      ∃ (Ω_gl : Set (H1PassiveParameterV1 k))
        (W_gl W_gl_bar : Fin n₁ → Fin n₂ → Set F1PhasePt)
        (P P_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym),
        let Ω_gl_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_gl
        IsOpen Ω_gl ∧ p₀ ∈ Ω_gl ∧ Ω_gl ⊆ Ω₁ ∩ Ω₂ ∧
        (p₀bar = p₀ → ∀ p ∈ Ω_gl, h4ConjParamV1 p ∈ Ω_gl) ∧
        (p₀bar = p₀ →
          ref₁_bar = ref₁ → chartSwap₁_bar = chartSwap₁ →
          R₁_bar = R₁ → J_aff₁_bar = J_aff₁ → U_tgt₁_bar = U_tgt₁ →
          JOp₁_bar = JOp₁ → ZOp₁_bar = ZOp₁ → jMod₁_bar = jMod₁ →
          ref₂_bar = ref₂ → chartSwap₂_bar = chartSwap₂ →
          R₂_bar = R₂ → J_aff₂_bar = J_aff₂ → U_tgt₂_bar = U_tgt₂ →
          JOp₂_bar = JOp₂ → ZOp₂_bar = ZOp₂ → jMod₂_bar = jMod₂ →
          W_gl_bar = W_gl ∧ P_bar = P) ∧
        IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl Ω_gl n₁ n₂
          ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
          R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
          JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl_bar P P_bar ∧
        IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl_bar Ω_gl_bar n₁ n₂
          ref₁_bar ref₁ ref₂_bar ref₂ chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂
          R₁_bar R₁ R₂_bar R₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
          JOp₁_bar JOp₂_bar ZOp₁_bar ZOp₂_bar jMod₁_bar jMod₂_bar W_gl_bar W_gl P_bar P) ∧
  -- (2) Closed-core all-pairs strengthening (for B5 non-vacuous `W3` triple-overlap coverage)
  (∀ {k : ℕ} {ι V E U C α β : Type}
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
      (p₀ : H1PassiveParameterV1 k)
      (InCore₁ : H1PassiveParameterV1 k → Fin n₁ → Bool → Bool → ℂ × ℂ → Prop)
      (InCore₂ : H1PassiveParameterV1 k → Fin n₂ → Bool → Bool → ℂ × ℂ → Prop)
      (InCore₁_bar : H1PassiveParameterV1 k → Fin n₁ → Bool → Bool → ℂ × ℂ → Prop)
      (InCore₂_bar : H1PassiveParameterV1 k → Fin n₂ → Bool → Bool → ℂ × ℂ → Prop),
      let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
      let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
      let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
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
      -- B8 induced sky-chart membership on `R₁, R₁_bar, R₂, R₂_bar`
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
      -- B7 sky-covering `F.base.opParent` overlap hypothesis at `p₀`
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (j₁ : Fin n₁) (j₂ : Fin n₂) (β₁ β₂ : β),
          let i₁ : Fin n₁ := chartSwap₁_bar j₁
          let i₂ : Fin n₂ := chartSwap₂_bar j₂
          let q₁ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
          let q₂ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
          let qbar₁ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₁_bar p₀bar))
              (conjCalibratedAffineHom (J_aff₁_bar p₀bar)) i₁ j₁ q₁
          let qbar₂ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₂_bar p₀bar))
              (conjCalibratedAffineHom (J_aff₂_bar p₀bar)) i₂ j₂ q₂
          AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ ∧
          q₁ ∈ U_sq₁ j₁ ∧ q₂ ∈ U_sq₂ j₂ ∧
          qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) ∧
          qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) ∧
          (F.base.opParent β₁).i = ref₁ j₁ ∧ (F.base.opParent β₁).j = ref₂ j₂ ∧
          p₀ ∈ (F.base.opParent β₁).param ∧
          q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
          (F.base.opParent β₂).i = ref₁_bar i₁ ∧ (F.base.opParent β₂).j = ref₂_bar i₂ ∧
          p₀bar ∈ (F.base.opParent β₂).param ∧
          (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
          (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j) →
      -- Closedness of `(InCore₁, InCore₂)` on `Ω₁ ∩ Ω₂` and `(InCore₁_bar, InCore₂_bar)` on `Ωbar₁ ∩ Ωbar₂`
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool),
        IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
          x.1 ∈ Ω₁ ∩ Ω₂ ∧ ¬ (InCore₁ x.1 j₁ ab1 ab2 x.2 ∧ InCore₂ x.1 j₂ ab1 ab2 x.2)}) →
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool),
        IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
          x.1 ∈ Ωbar₁ ∩ Ωbar₂ ∧ ¬ (InCore₁_bar x.1 j₁ ab1 ab2 x.2 ∧ InCore₂_bar x.1 j₂ ab1 ab2 x.2)}) →
      -- Pairwise `opParent` coverage of `(InCore₁, InCore₂)` at `p₀` and `(InCore₁_bar, InCore₂_bar)` at `p₀bar`
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
        InCore₁ p₀ j₁ ab1 ab2 z → InCore₂ p₀ j₂ ab1 ab2 z →
        ∃ (β₁ β₂ : β),
          let i₁ : Fin n₁ := chartSwap₁_bar j₁
          let i₂ : Fin n₂ := chartSwap₂_bar j₂
          let q₁ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
          let q₂ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
          let qbar₁ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₁_bar p₀bar))
              (conjCalibratedAffineHom (J_aff₁_bar p₀bar)) i₁ j₁ q₁
          let qbar₂ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₂_bar p₀bar))
              (conjCalibratedAffineHom (J_aff₂_bar p₀bar)) i₂ j₂ q₂
          AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ ∧
          q₁ ∈ U_sq₁ j₁ ∧ q₂ ∈ U_sq₂ j₂ ∧
          qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) ∧
          qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) ∧
          (F.base.opParent β₁).i = ref₁ j₁ ∧ (F.base.opParent β₁).j = ref₂ j₂ ∧
          p₀ ∈ (F.base.opParent β₁).param ∧
          q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
          (F.base.opParent β₂).i = ref₁_bar i₁ ∧ (F.base.opParent β₂).j = ref₂_bar i₂ ∧
          p₀bar ∈ (F.base.opParent β₂).param ∧
          (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
          (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j) →
      (∀ (i₁ : Fin n₁) (i₂ : Fin n₂) (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
        InCore₁_bar p₀bar i₁ ab1 ab2 z → InCore₂_bar p₀bar i₂ ab1 ab2 z →
        ∃ (β₁ β₂ : β),
          let j₁ : Fin n₁ := chartSwap₁ i₁
          let j₂ : Fin n₂ := chartSwap₂ i₂
          let r₁ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1 ab2 z) i₁) 1
          let r₂ : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R₂_bar p₀bar).phiY ((R₂_bar p₀bar).Q 0 ab1 ab2 z) i₂) 1
          let rbar₁ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₁ p₀))
              (conjCalibratedAffineHom (J_aff₁ p₀)) j₁ i₁ r₁
          let rbar₂ : F1PhasePt :=
            opCompPhaseMap (conjOpTuple (R₂ p₀))
              (conjCalibratedAffineHom (J_aff₂ p₀)) j₂ i₂ r₂
          AtlasInChart (R₁_bar p₀bar).OY ((R₁_bar p₀bar).Q 0 ab1 ab2 z) i₁ ∧
          AtlasInChart (R₂_bar p₀bar).OY ((R₂_bar p₀bar).Q 0 ab1 ab2 z) i₂ ∧
          r₁ ∈ U_sq₁_bar i₁ ∧ r₂ ∈ U_sq₂_bar i₂ ∧
          rbar₁ ∈ f1ConjPhaseSet (U_sq₁ j₁ ∩ U_tgt₁ i₁) ∧
          rbar₂ ∈ f1ConjPhaseSet (U_sq₂ j₂ ∩ U_tgt₂ i₂) ∧
          (F.base.opParent β₁).i = ref₁_bar i₁ ∧ (F.base.opParent β₁).j = ref₂_bar i₂ ∧
          p₀bar ∈ (F.base.opParent β₁).param ∧
          r₁ ∈ (F.base.opParent β₁).U_i ∧ r₂ ∈ (F.base.opParent β₁).U_j ∧
          (F.base.opParent β₂).i = ref₁ j₁ ∧ (F.base.opParent β₂).j = ref₂ j₂ ∧
          p₀ ∈ (F.base.opParent β₂).param ∧
          (conjVec rbar₁.1, conjVec rbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
          (conjVec rbar₂.1, conjVec rbar₂.2) ∈ (F.base.opParent β₂).U_j) →
      ∃ (Ω_gl : Set (H1PassiveParameterV1 k))
        (W_gl W_gl_bar : Fin n₁ → Fin n₂ → Set F1PhasePt)
        (P P_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym),
        let Ω_gl_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_gl
        IsOpen Ω_gl ∧ p₀ ∈ Ω_gl ∧ Ω_gl ⊆ Ω₁ ∩ Ω₂ ∧
        (p₀bar = p₀ → ∀ p ∈ Ω_gl, h4ConjParamV1 p ∈ Ω_gl) ∧
        (p₀bar = p₀ →
          ref₁_bar = ref₁ → chartSwap₁_bar = chartSwap₁ →
          R₁_bar = R₁ → J_aff₁_bar = J_aff₁ → U_tgt₁_bar = U_tgt₁ →
          JOp₁_bar = JOp₁ → ZOp₁_bar = ZOp₁ → jMod₁_bar = jMod₁ →
          ref₂_bar = ref₂ → chartSwap₂_bar = chartSwap₂ →
          R₂_bar = R₂ → J_aff₂_bar = J_aff₂ → U_tgt₂_bar = U_tgt₂ →
          JOp₂_bar = JOp₂ → ZOp₂_bar = ZOp₂ → jMod₂_bar = jMod₂ →
          W_gl_bar = W_gl ∧ P_bar = P) ∧
        IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl Ω_gl n₁ n₂
          ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
          R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
          JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl_bar P P_bar ∧
        IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl_bar Ω_gl_bar n₁ n₂
          ref₁_bar ref₁ ref₂_bar ref₂ chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂
          R₁_bar R₁ R₂_bar R₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
          JOp₁_bar JOp₂_bar ZOp₁_bar ZOp₂_bar jMod₁_bar jMod₂_bar W_gl_bar W_gl P_bar P ∧
        (∀ p ∈ Ω_gl, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∀ (j₁ : Fin n₁) (j₂ : Fin n₂),
            InCore₁ p j₁ ab1 ab2 z → InCore₂ p j₂ ab1 ab2 z →
            AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) j₁ ∧
            AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) j₂ ∧
            ∀ t : ℂ, t ≠ 0 →
              f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) j₁) t ∈
                W_gl (chartSwap₁_bar j₁) (chartSwap₂_bar j₂)) ∧
        (∀ pb ∈ Ω_gl_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∀ (i₁ : Fin n₁) (i₂ : Fin n₂),
            InCore₁_bar pb i₁ ab1 ab2 z → InCore₂_bar pb i₂ ab1 ab2 z →
            AtlasInChart (R₁_bar pb).OY ((R₁_bar pb).Q 0 ab1 ab2 z) i₁ ∧
            AtlasInChart (R₂_bar pb).OY ((R₂_bar pb).Q 0 ab1 ab2 z) i₂ ∧
            ∀ t : ℂ, t ≠ 0 →
              f1ContactToPhase (atlasCoord (R₁_bar pb).phiY ((R₁_bar pb).Q 0 ab1 ab2 z) i₁) t ∈
                W_gl_bar (chartSwap₁ i₁) (chartSwap₂ i₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
