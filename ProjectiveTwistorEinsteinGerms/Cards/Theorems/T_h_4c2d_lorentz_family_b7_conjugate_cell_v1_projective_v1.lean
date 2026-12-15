module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a2b2a: B7 Conjugate Pullback & Single Paired Sky Cell (`T_h_4c2d_lorentz_family_b7_conjugate_cell_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) providing:
1. **Clause (1) (B7 → B7_bar sky pullback)**: derives full B7 `F.base.opParent` sky coverage at
   `p₀bar := h4ConjParamV1 p₀` from B7 at `p₀` (under B8).
2. **Clause (2) (Paired local gluing cell)**: given any sky point `(ab1, ab2, z)` and B7 witness
   `(j₁, j₂, β₁, β₂)` at `p₀`, produces an open paired neighborhood `Ω_c ∋ p₀`, open `W_z ∋ z`,
   open conic tubes `(U_u_c, U_sq_c, U_b_c)`, and jointly holomorphic normalized unitaries
   `(P_u_c, P_b_c)` with `Φ_J1 p` mapping `U_sq_c` into `f1ConjPhaseSet U_b_c` and sky stability
   on `Ω_c ×ˢ W_z`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a2b2a: B7 conjugate sky pullback at `p₀bar` and single paired local gluing cell around a
B7-witnessed sky point `(p₀, ab1, ab2, z)`. -/
def T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1 : Prop :=
  -- (1) B7 at `p₀` implies B7 at `p₀bar := h4ConjParamV1 p₀`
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
      (p₀ : H1PassiveParameterV1 k),
      let Ωbar₁ := h4ConjParamV1 ⁻¹' Ω₁; let Ωbar₂ := h4ConjParamV1 ⁻¹' Ω₂; let p₀bar := h4ConjParamV1 p₀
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
      (∀ pb ∈ Ωbar₂, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₂) (y : P9Pt),
        AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (ref₂_bar j, y) →
        y ∈ (R₂_bar pb).UY j → AtlasInChart (R₂_bar pb).OY ((R₂_bar pb).Q 0 ab1' ab2' z') j) →
      p₀ ∈ Ω₁ ∩ Ω₂ →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (j₁ : Fin n₁) (j₂ : Fin n₂) (β₁ β₂ : β),
          let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
          let q₁ := f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
          let q₂ := f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
          let qbar₁ := opCompPhaseMap (conjOpTuple (R₁_bar p₀bar)) (conjCalibratedAffineHom (J_aff₁_bar p₀bar)) i₁ j₁ q₁
          let qbar₂ := opCompPhaseMap (conjOpTuple (R₂_bar p₀bar)) (conjCalibratedAffineHom (J_aff₂_bar p₀bar)) i₂ j₂ q₂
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
      ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
        ∃ (i₁ : Fin n₁) (i₂ : Fin n₂) (β₁ β₂ : β),
          let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
          let r₁ := f1ContactToPhase (atlasCoord (R₁_bar p₀bar).phiY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁) 1
          let r₂ := f1ContactToPhase (atlasCoord (R₂_bar p₀bar).phiY ((R₂_bar p₀bar).Q 0 ab1' ab2' z') i₂) 1
          let rbar₁ := opCompPhaseMap (conjOpTuple (R₁ (h4ConjParamV1 p₀bar)))
            (conjCalibratedAffineHom (J_aff₁ (h4ConjParamV1 p₀bar))) j₁ i₁ r₁
          let rbar₂ := opCompPhaseMap (conjOpTuple (R₂ (h4ConjParamV1 p₀bar)))
            (conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 p₀bar))) j₂ i₂ r₂
          AtlasInChart (R₁_bar p₀bar).OY ((R₁_bar p₀bar).Q 0 ab1' ab2' z') i₁ ∧
          AtlasInChart (R₂_bar p₀bar).OY ((R₂_bar p₀bar).Q 0 ab1' ab2' z') i₂ ∧
          r₁ ∈ U_sq₁_bar i₁ ∧ r₂ ∈ U_sq₂_bar i₂ ∧
          rbar₁ ∈ f1ConjPhaseSet (U_sq₁ j₁ ∩ U_tgt₁ i₁) ∧
          rbar₂ ∈ f1ConjPhaseSet (U_sq₂ j₂ ∩ U_tgt₂ i₂) ∧
          (F.base.opParent β₁).i = ref₁_bar i₁ ∧ (F.base.opParent β₁).j = ref₂_bar i₂ ∧
          p₀bar ∈ (F.base.opParent β₁).param ∧ r₁ ∈ (F.base.opParent β₁).U_i ∧ r₂ ∈ (F.base.opParent β₁).U_j ∧
          (F.base.opParent β₂).i = ref₁ j₁ ∧ (F.base.opParent β₂).j = ref₂ j₂ ∧
          h4ConjParamV1 p₀bar ∈ (F.base.opParent β₂).param ∧
          (conjVec rbar₁.1, conjVec rbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
          (conjVec rbar₂.1, conjVec rbar₂.2) ∈ (F.base.opParent β₂).U_j) ∧
  -- (2) Single paired local gluing cell around a B7-witnessed sky point `(p₀, ab1, ab2, z)`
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
      (p₀ : H1PassiveParameterV1 k) (ab1 ab2 : Bool) (z : ℂ × ℂ) (j₁ : Fin n₁) (j₂ : Fin n₂) (β₁ β₂ : β),
      let Ωbar₁ := h4ConjParamV1 ⁻¹' Ω₁; let Ωbar₂ := h4ConjParamV1 ⁻¹' Ω₂; let p₀bar := h4ConjParamV1 p₀
      let Rbar₁ := fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
      let Rbar₂ := fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
      let Rbar₁_b := fun pb => conjOpTuple (R₁ (h4ConjParamV1 pb))
      let Rbar₂_b := fun pb => conjOpTuple (R₂ (h4ConjParamV1 pb))
      let J_rev₁ := fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
      let J_rev₂ := fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
      let J_rev₁_b := fun pb => conjCalibratedAffineHom (J_aff₁ (h4ConjParamV1 pb))
      let J_rev₂_b := fun pb => conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
      let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
      let q₁ := f1ContactToPhase (atlasCoord (R₁ p₀).phiY ((R₁ p₀).Q 0 ab1 ab2 z) j₁) 1
      let q₂ := f1ContactToPhase (atlasCoord (R₂ p₀).phiY ((R₂ p₀).Q 0 ab1 ab2 z) j₂) 1
      let qbar₁ := opCompPhaseMap (Rbar₁ p₀) (J_rev₁ p₀) i₁ j₁ q₁
      let qbar₂ := opCompPhaseMap (Rbar₂ p₀) (J_rev₂ p₀) i₂ j₂ q₂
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
      AtlasInChart (R₁ p₀).OY ((R₁ p₀).Q 0 ab1 ab2 z) j₁ →
      AtlasInChart (R₂ p₀).OY ((R₂ p₀).Q 0 ab1 ab2 z) j₂ →
      q₁ ∈ U_sq₁ j₁ → q₂ ∈ U_sq₂ j₂ →
      qbar₁ ∈ f1ConjPhaseSet (U_sq₁_bar i₁ ∩ U_tgt₁_bar j₁) →
      qbar₂ ∈ f1ConjPhaseSet (U_sq₂_bar i₂ ∩ U_tgt₂_bar j₂) →
      (F.base.opParent β₁).i = ref₁ j₁ → (F.base.opParent β₁).j = ref₂ j₂ →
      p₀ ∈ (F.base.opParent β₁).param → q₁ ∈ (F.base.opParent β₁).U_i → q₂ ∈ (F.base.opParent β₁).U_j →
      (F.base.opParent β₂).i = ref₁_bar i₁ → (F.base.opParent β₂).j = ref₂_bar i₂ →
      p₀bar ∈ (F.base.opParent β₂).param →
      (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i →
      (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j →
      ∃ (Ω_c : Set (H1PassiveParameterV1 k)) (W_z : Set (ℂ × ℂ))
        (U_u_c U_sq_c U_b_c : Set F1PhasePt) (P_u_c P_b_c : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω_c ∧ p₀ ∈ Ω_c ∧ Ω_c ⊆ Ω₁ ∩ Ω₂ ∧ IsOpen W_z ∧ z ∈ W_z ∧
        IsOpen U_u_c ∧ f1IsConic U_u_c ∧ U_u_c ⊆ U_sq₁ j₁ ∧
        IsOpen U_sq_c ∧ f1IsConic U_sq_c ∧ U_sq_c ⊆ U_u_c ∧
        IsOpen U_b_c ∧ f1IsConic U_b_c ∧ U_b_c ⊆ U_sq₁_bar i₁ ∧
        f4FamilyIsAnalytic 0 Ω_c U_u_c P_u_c ∧
        f4FamilyIsAnalytic 0 Ω_c U_u_c (fun p => f1ZAdjoint 0 (P_u_c p)) ∧
        f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_c) U_b_c P_b_c ∧
        f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_c) U_b_c (fun pb => f1ZAdjoint 0 (P_b_c pb)) ∧
        (∀ p ∈ Ω_c,
          let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
          U_u_c ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
          U_u_c ⊆ O_p.OOp (ref₁ j₁) (ref₂ j₂) ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂))) U_u_c (U_sq₂ j₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) U_u_c (Obar_p.OOp (ref₁_bar i₁) (ref₂_bar i₂)) ∧
          (∀ q ∈ U_u_c,
            f1ContactSymplect (Obar_p.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (Obar_p.cY (ref₁_bar i₁) (ref₂_bar i₂))
              (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁ q) =
            opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
              (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂)) q)) ∧
          g5IsNormalizedUnitary U_u_c (P_u_c p) ∧
          (∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_u_c →
            Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
              (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂)) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp (ref₁_bar i₁) (ref₂_bar i₂) A))
                (g5Ad (P_u_c p) m (O_p.phiOp (ref₁ j₁) (ref₂ j₂) (JOp₂ p i₂ A)))) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) U_sq_c (f1ConjPhaseSet U_b_c)) ∧
        (∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_c,
          let O_pb := O pb.1 pb.2; let Obar_pb := h4ConjParamOpV1 O pb
          U_b_c ⊆ opCompDtgt (Rbar₁_b pb) (R₁_bar pb) (J_rev₁_b pb) j₁ i₁ ∧
          U_b_c ⊆ O_pb.OOp (ref₁_bar i₁) (ref₂_bar i₂) ∧
          Set.MapsTo (f1ContactSymplect (O_pb.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (O_pb.cY (ref₁_bar i₁) (ref₂_bar i₂))) U_b_c (U_sq₂_bar i₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁_b pb) (J_rev₁_b pb) j₁ i₁) U_b_c (Obar_pb.OOp (ref₁ j₁) (ref₂ j₂)) ∧
          (∀ q ∈ U_b_c,
            f1ContactSymplect (Obar_pb.phiY (ref₁ j₁) (ref₂ j₂)) (Obar_pb.cY (ref₁ j₁) (ref₂ j₂))
              (opCompPhaseMap (Rbar₁_b pb) (J_rev₁_b pb) j₁ i₁ q) =
            opCompPhaseMap (Rbar₂_b pb) (J_rev₂_b pb) j₂ i₂
              (f1ContactSymplect (O_pb.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (O_pb.cY (ref₁_bar i₁) (ref₂_bar i₂)) q)) ∧
          g5IsNormalizedUnitary U_b_c (P_b_c pb) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂_b pb).UOp j₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_b_c →
            Set.MapsTo (fun q => opCompPhaseMap (Rbar₂_b pb) (J_rev₂_b pb) j₂ i₂
              (f1ContactSymplect (O_pb.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (O_pb.cY (ref₁_bar i₁) (ref₂_bar i₂)) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp (ref₁ j₁) (ref₂ j₂) A))
                (g5Ad (P_b_c pb) m (O_pb.phiOp (ref₁_bar i₁) (ref₂_bar i₂) (JOp₂_bar pb j₂ A)))) ∧
        (∀ p ∈ Ω_c, ∀ z' ∈ W_z,
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z') j₁ ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z') j₂ ∧
          ∀ t : ℂ, t ≠ 0 → f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z') j₁) t ∈ U_sq_c))

end ProjectiveTwistorEinsteinGerms.Cards

end
