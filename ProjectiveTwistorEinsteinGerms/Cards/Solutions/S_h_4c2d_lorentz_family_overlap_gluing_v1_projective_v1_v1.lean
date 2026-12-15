module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4a2b (`S_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1_v1`)

Slim assembly proving `T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1` from:
- `s3-4a2b2a` Clause (1): B7 conjugate sky pullback at `p₀bar := h4ConjParamV1 p₀`;
- `s3-4a2b2b` (applied twice, at `p₀` and at `p₀bar`): one-sided compact sky & closed-core gluing
  covers producing paired finite patch families `(U_u1, P_u1, U_c1, P_c1, W_sq1)` and
  `(U_u2, P_u2, U_c2, P_c2, W_sq2)`;
- `s3-4a2b1` Clauses (1)–(2): finite-patch union gluing (with self-conjugate literal unification
  `W_gl_bar = W_gl ∧ P_bar = P`) and full `IsRootedOpRealFamilyOverlapGluingV1` assembly.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma s34b_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (Complex.continuous_conj.comp continuous_snd)

private lemma s34b_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (funext fun i => star_star (p.1 i)) (star_star p.2)

private lemma s34b_f1ConjPhaseSet_mono {A B : Set F1PhasePt} (h : A ⊆ B) :
    f1ConjPhaseSet A ⊆ f1ConjPhaseSet B := fun _ hq => h hq

private lemma s34b_family_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ'o : IsOpen Ω') (hSub : Ω' ⊆ Ω) (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m Ω' U P :=
  ⟨⟨hΩ'o, hP.1.2.1, hP.1.2.2.1, fun p hp => hP.1.2.2.2.1 p (hSub hp),
    fun r => ⟨fun x hx => (hP.1.2.2.2.2 r).1 x ⟨hSub hx.1, hx.2⟩,
      fun p hp => (hP.1.2.2.2.2 r).2 p (hSub hp)⟩⟩,
   fun S K hSc hSsub hKc hKsub => hP.2 S K hSc (hSsub.trans hSub) hKc hKsub⟩

set_option maxHeartbeats 1200000 in
theorem S_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1_v1
    (hUnion : T_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1)
    (hCell : T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1)
    (hOneSide : T_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1) :
    T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1 := by
  have hMain :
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
        (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool),
          IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
            x.1 ∈ Ω₁ ∩ Ω₂ ∧ ¬ (InCore₁ x.1 j₁ ab1 ab2 x.2 ∧ InCore₂ x.1 j₂ ab1 ab2 x.2)}) →
        (∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab1 ab2 : Bool),
          IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
            x.1 ∈ Ωbar₁ ∩ Ωbar₂ ∧ ¬ (InCore₁_bar x.1 j₁ ab1 ab2 x.2 ∧ InCore₂_bar x.1 j₂ ab1 ab2 x.2)}) →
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
                  W_gl_bar (chartSwap₁ i₁) (chartSwap₂ i₂)) := by
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar
      n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
      R₁ R₁_bar R₂ R₂_bar h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
      J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
      JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
      JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
      V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
      phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
      V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
      phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
      p₀ InCore₁ InCore₂ InCore₁_bar InCore₂_bar
    dsimp only
    intro hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀ hB7 hCoreOpen hCoreOpen_b hCoreCov hCoreCov_b
    let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
    let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    have hΩ1_invol : h4ConjParamV1 ⁻¹' Ωbar₁ = Ω₁ := by ext p; simp [Ωbar₁, s34b_h4ConjParam_invol]
    have hΩ2_invol : h4ConjParamV1 ⁻¹' Ωbar₂ = Ω₂ := by ext p; simp [Ωbar₂, s34b_h4ConjParam_invol]
    have hp₀b : p₀bar ∈ Ωbar₁ ∩ Ωbar₂ :=
      ⟨by change h4ConjParamV1 p₀bar ∈ Ω₁; rw [show h4ConjParamV1 p₀bar = p₀ from s34b_h4ConjParam_invol p₀]; exact hp₀.1,
       by change h4ConjParamV1 p₀bar ∈ Ω₂; rw [show h4ConjParamV1 p₀bar = p₀ from s34b_h4ConjParam_invol p₀]; exact hp₀.2⟩
    -- Step 1: Derive conjugate B7 at `p₀bar` via `s3-4a2b2a` Clause (1).
    have hB7_bar := hCell.1 F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
      chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
      h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
      J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
      JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
      JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
      V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
      phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
      V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
      phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
      p₀ hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_2 hB8_2b hp₀ hB7
    -- Step 2: Run one-sided compact sky + closed-core cover (`s3-4a2b2b`) on BOTH sides!
    obtain ⟨Ω_s1, N_u1, U_u1, P_u1, N_c1, U_c1, P_c1, W_sq1, hΩs1_o, hp₀_s1, hΩs1_sub,
      hUu1, hUc1, hWsq1, hSky1, hCr1⟩ :=
      hOneSide F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
        chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
        J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
        JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
        JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
        V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
        phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
        V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
        phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
        p₀ InCore₁ InCore₂ hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀ hB7 hCoreOpen hCoreCov
    obtain ⟨Ω_s2, N_u2, U_u2, P_u2, N_c2, U_c2, P_c2, W_sq2, hΩs2_o, hp₀b_s2, hΩs2_sub,
      hUu2, hUc2, hWsq2, hSky2, hCr2⟩ :=
      hOneSide F f₁ Ωbar₁ Ωbar₂ ρ₁_bar ρ₁ ρ₂_bar ρ₂ n₁ n₂ ref₁_bar ref₁ ref₂_bar ref₂
        chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂ R₁_bar R₁ R₂_bar R₂
        h_to₁_bar h_to₁ h_from₁_bar h_from₁ h_to₂_bar h_to₂ h_from₂_bar h_from₂
        J_aff_orig₁_bar J_aff_orig₁ J_aff_orig₂_bar J_aff_orig₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
        U_tgt₁_bar U_tgt₁ U_sq₁_bar U_sq₁ U_ov₁_bar U_ov₁ U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar U_ov₂
        JOp₁_bar JOp₁ TOp₁_bar TOp₁ ZOp₁_bar ZOp₁ jMod₁_bar jMod₁ comp₁_bar comp₁
        JOp₂_bar JOp₂ TOp₂_bar TOp₂ ZOp₂_bar ZOp₂ jMod₂_bar jMod₂ comp₂_bar comp₂
        V_mod₁_bar V_mod₁ V_mid₁_bar V_mid₁ V_sq₁_bar V_sq₁ q0₁_bar q0₁ rZ₁_bar rTh₁_bar rZ₁ rTh₁
        phi_st₁_bar phi_st₁ straight₁_bar straight₁ iso₁_bar isoInv₁_bar iso₁ isoInv₁ τ_J₁_bar τ_J₁
        V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar V_sq₂ q0₂_bar q0₂ rZ₂_bar rTh₂_bar rZ₂ rTh₂
        phi_st₂_bar phi_st₂ straight₂_bar straight₂ iso₂_bar isoInv₂_bar iso₂ isoInv₂ τ_J₂_bar τ_J₂
        p₀bar InCore₁_bar InCore₂_bar hCh1b (hΩ1_invol.symm ▸ hCh1) hCh2b (hΩ2_invol.symm ▸ hCh2)
        hB8_1b (hΩ1_invol.symm ▸ hB8_1) hB8_2b (hΩ2_invol.symm ▸ hB8_2) hp₀b hB7_bar hCoreOpen_b
        (by simpa only [p₀bar, s34b_h4ConjParam_invol] using hCoreCov_b)
    -- Step 3: Intersect `Ω_s1` & `h4ConjParamV1 ⁻¹' Ω_s2`, symmetrizing when `p₀bar = p₀`!
    let Ω_raw := Ω_s1 ∩ h4ConjParamV1 ⁻¹' Ω_s2
    have hΩraw_o : IsOpen Ω_raw := hΩs1_o.inter (hΩs2_o.preimage s34b_h4ConjParam_cont)
    have hp₀_raw : p₀ ∈ Ω_raw := ⟨hp₀_s1, hp₀b_s2⟩
    let Ω_gl : Set (H1PassiveParameterV1 k) := if p₀bar = p₀ then Ω_raw ∩ h4ConjParamV1 ⁻¹' Ω_raw else Ω_raw
    let Ω_gl_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_gl
    have hΩgl_o : IsOpen Ω_gl := by
      by_cases h : p₀bar = p₀ <;> simp only [Ω_gl, h, ↓reduceIte]
      · exact hΩraw_o.inter (hΩraw_o.preimage s34b_h4ConjParam_cont)
      · exact hΩraw_o
    have hΩglb_o : IsOpen Ω_gl_bar := hΩgl_o.preimage s34b_h4ConjParam_cont
    have hp₀_gl : p₀ ∈ Ω_gl := by
      by_cases h : p₀bar = p₀ <;> simp only [Ω_gl, h, ↓reduceIte]
      · exact ⟨hp₀_raw, by change h4ConjParamV1 p₀ ∈ Ω_raw; rwa [show h4ConjParamV1 p₀ = p₀ from h]⟩
      · exact hp₀_raw
    have hΩgl_sub_raw : Ω_gl ⊆ Ω_raw := by
      by_cases h : p₀bar = p₀ <;> simp only [Ω_gl, h, ↓reduceIte]
      · exact Set.inter_subset_left
      · exact subset_rfl
    have hΩgl_sub1 : Ω_gl ⊆ Ω_s1 := fun _ h => (hΩgl_sub_raw h).1
    have hΩglb_sub2 : Ω_gl_bar ⊆ Ω_s2 := fun pb hpb => by
      have h := (hΩgl_sub_raw hpb).2
      change h4ConjParamV1 (h4ConjParamV1 pb) ∈ Ω_s2 at h
      rwa [s34b_h4ConjParam_invol] at h
    have hΩgl_sub2c : Ω_gl ⊆ h4ConjParamV1 ⁻¹' Ω_s2 := fun _ h => (hΩgl_sub_raw h).2
    have hΩglb_sub1c : Ω_gl_bar ⊆ h4ConjParamV1 ⁻¹' Ω_s1 := fun _ h => hΩgl_sub1 h
    have hΩgl_sym : p₀bar = p₀ → ∀ p ∈ Ω_gl, h4ConjParamV1 p ∈ Ω_gl := fun hEq p hp => by
      simp only [Ω_gl, hEq, ↓reduceIte] at hp ⊢
      exact ⟨hp.2, by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_raw; rw [s34b_h4ConjParam_invol]; exact hp.1⟩
    -- Step 4: Combine unbarred patches (`U_u1 + U_c2`) and barred patches (`U_u2 + U_c1`)!
    let N_A := fun i₁ i₂ => N_u1 i₁ i₂ + N_c2 i₁ i₂
    let U_A : ∀ i₁ i₂, Fin (N_A i₁ i₂) → Set F1PhasePt := fun i₁ i₂ => Fin.addCases (U_u1 i₁ i₂) (U_c2 i₁ i₂)
    let P_A : ∀ i₁ i₂, Fin (N_A i₁ i₂) → H1PassiveParameterV1 k → F1ZSym := fun i₁ i₂ => Fin.addCases (P_u1 i₁ i₂) (P_c2 i₁ i₂)
    let N_B := fun j₁ j₂ => N_u2 j₁ j₂ + N_c1 j₁ j₂
    let U_B : ∀ j₁ j₂, Fin (N_B j₁ j₂) → Set F1PhasePt := fun j₁ j₂ => Fin.addCases (U_u2 j₁ j₂) (U_c1 j₁ j₂)
    let P_B : ∀ j₁ j₂, Fin (N_B j₁ j₂) → H1PassiveParameterV1 k → F1ZSym := fun j₁ j₂ => Fin.addCases (P_u2 j₁ j₂) (P_c1 j₁ j₂)
    have hPatchA : ∀ i₁ i₂ (t : Fin (N_A i₁ i₂)),
        let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
        let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (U_A i₁ i₂ t) ∧ f1IsConic (U_A i₁ i₂ t) ∧ U_A i₁ i₂ t ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_gl (U_A i₁ i₂ t) (P_A i₁ i₂ t) ∧
        f4FamilyIsAnalytic 0 Ω_gl (U_A i₁ i₂ t) (fun p => f1ZAdjoint 0 (P_A i₁ i₂ t p)) ∧
        ∀ p ∈ Ω_gl,
          let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
          let Rbar₁ := conjOpTuple (R₁_bar (h4ConjParamV1 p)); let Rbar₂ := conjOpTuple (R₂_bar (h4ConjParamV1 p))
          let J_rev₁ := conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p)); let J_rev₂ := conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
          U_A i₁ i₂ t ⊆ opCompDtgt Rbar₁ (R₁ p) J_rev₁ i₁ j₁ ∧ U_A i₁ i₂ t ⊆ O_p.OOp b₁ b₂ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (U_A i₁ i₂ t) (U_tgt₂ i₂) ∧
          Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) (U_A i₁ i₂ t) (Obar_p.OOp a₁ a₂) ∧
          (∀ q ∈ U_A i₁ i₂ t, f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂) (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ q) =
            opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) ∧
          g5IsNormalizedUnitary (U_A i₁ i₂ t) (P_A i₁ i₂ t p) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_A i₁ i₂ t →
            Set.MapsTo (fun q => opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A)) (g5Ad (P_A i₁ i₂ t p) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A))) := by
      intro i₁ i₂ t; revert t
      refine Fin.addCases (fun s => ?_) (fun s => ?_)
      · dsimp only [U_A, P_A]; rw [Fin.addCases_left, Fin.addCases_left]
        have h := hUu1 i₁ i₂ s
        exact ⟨h.1, h.2.1, h.2.2.1, s34b_family_mono hΩgl_o hΩgl_sub1 h.2.2.2.1,
          s34b_family_mono hΩgl_o hΩgl_sub1 h.2.2.2.2.1, fun p hp => h.2.2.2.2.2 p (hΩgl_sub1 hp)⟩
      · dsimp only [U_A, P_A]; rw [Fin.addCases_right, Fin.addCases_right]
        have h := hUc2 i₁ i₂ s
        exact ⟨h.1, h.2.1, h.2.2.1, s34b_family_mono hΩgl_o hΩgl_sub2c h.2.2.2.1,
          s34b_family_mono hΩgl_o hΩgl_sub2c h.2.2.2.2.1, fun p hp => h.2.2.2.2.2 p (hΩgl_sub2c hp)⟩
    have hPatchB : ∀ j₁ j₂ (t : Fin (N_B j₁ j₂)),
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (U_B j₁ j₂ t) ∧ f1IsConic (U_B j₁ j₂ t) ∧ U_B j₁ j₂ t ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_gl_bar (U_B j₁ j₂ t) (P_B j₁ j₂ t) ∧
        f4FamilyIsAnalytic 0 Ω_gl_bar (U_B j₁ j₂ t) (fun pb => f1ZAdjoint 0 (P_B j₁ j₂ t pb)) ∧
        ∀ pb ∈ Ω_gl_bar,
          let O_pb := O pb.1 pb.2; let Obar_pb := h4ConjParamOpV1 O pb
          let Rbar₁_b := conjOpTuple (R₁ (h4ConjParamV1 pb)); let Rbar₂_b := conjOpTuple (R₂ (h4ConjParamV1 pb))
          let J_rev₁_b := conjCalibratedAffineHom (J_aff₁ (h4ConjParamV1 pb)); let J_rev₂_b := conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
          U_B j₁ j₂ t ⊆ opCompDtgt Rbar₁_b (R₁_bar pb) J_rev₁_b j₁ i₁ ∧ U_B j₁ j₂ t ⊆ O_pb.OOp a₁ a₂ ∧
          Set.MapsTo (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂)) (U_B j₁ j₂ t) (U_tgt₂_bar j₂) ∧
          Set.MapsTo (opCompPhaseMap Rbar₁_b J_rev₁_b j₁ i₁) (U_B j₁ j₂ t) (Obar_pb.OOp b₁ b₂) ∧
          (∀ q ∈ U_B j₁ j₂ t, f1ContactSymplect (Obar_pb.phiY b₁ b₂) (Obar_pb.cY b₁ b₂) (opCompPhaseMap Rbar₁_b J_rev₁_b j₁ i₁ q) =
            opCompPhaseMap Rbar₂_b J_rev₂_b j₂ i₂ (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) ∧
          g5IsNormalizedUnitary (U_B j₁ j₂ t) (P_B j₁ j₂ t pb) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂_b.UOp j₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_B j₁ j₂ t →
            Set.MapsTo (fun q => opCompPhaseMap Rbar₂_b J_rev₂_b j₂ i₂ (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp b₁ b₂ A)) (g5Ad (P_B j₁ j₂ t pb) m (O_pb.phiOp a₁ a₂ (JOp₂_bar pb j₂ A))) := by
      intro j₁ j₂ t; revert t
      refine Fin.addCases (fun s => ?_) (fun s => ?_)
      · dsimp only [U_B, P_B]; rw [Fin.addCases_left, Fin.addCases_left]
        have h := hUu2 j₁ j₂ s
        exact ⟨h.1, h.2.1, h.2.2.1, s34b_family_mono hΩglb_o hΩglb_sub2 h.2.2.2.1,
          s34b_family_mono hΩglb_o hΩglb_sub2 h.2.2.2.2.1, fun pb hpb => h.2.2.2.2.2 pb (hΩglb_sub2 hpb)⟩
      · dsimp only [U_B, P_B]; rw [Fin.addCases_right, Fin.addCases_right]
        have h := hUc1 j₁ j₂ s
        exact ⟨h.1, h.2.1, h.2.2.1, s34b_family_mono hΩglb_o hΩglb_sub1c h.2.2.2.1,
          s34b_family_mono hΩglb_o hΩglb_sub1c h.2.2.2.2.1, fun pb hpb => h.2.2.2.2.2 pb (hΩglb_sub1c hpb)⟩
    -- Step 5: Branch on self-conjugate case (`W_gl_bar = W_gl ∧ P_bar = P`) vs general case!
    let SelfProp : Prop := p₀bar = p₀ ∧
      ref₁_bar = ref₁ ∧ chartSwap₁_bar = chartSwap₁ ∧ R₁_bar = R₁ ∧ J_aff₁_bar = J_aff₁ ∧ U_tgt₁_bar = U_tgt₁ ∧
      JOp₁_bar = JOp₁ ∧ ZOp₁_bar = ZOp₁ ∧ jMod₁_bar = jMod₁ ∧
      ref₂_bar = ref₂ ∧ chartSwap₂_bar = chartSwap₂ ∧ R₂_bar = R₂ ∧ J_aff₂_bar = J_aff₂ ∧ U_tgt₂_bar = U_tgt₂ ∧
      JOp₂_bar = JOp₂ ∧ ZOp₂_bar = ZOp₂ ∧ jMod₂_bar = jMod₂
    by_cases hSelf : SelfProp
    · rcases hSelf with ⟨hpSelf, href1, hsw1, hR1, hJ1, hUt1, hJO1, hZO1, hjM1, href2, hsw2, hR2, hJ2, hUt2, hJO2, hZO2, hjM2⟩
      have hΩ_eq : Ω_gl_bar = Ω_gl := Set.ext fun p =>
        ⟨fun h => by have := hΩgl_sym hpSelf _ h; rwa [s34b_h4ConjParam_invol] at this, fun h => hΩgl_sym hpSelf p h⟩
      let N_S := fun i₁ i₂ => N_A i₁ i₂ + N_B i₁ i₂
      let U_S : ∀ i₁ i₂, Fin (N_S i₁ i₂) → Set F1PhasePt := fun i₁ i₂ => Fin.addCases (U_A i₁ i₂) (U_B i₁ i₂)
      let P_S : ∀ i₁ i₂, Fin (N_S i₁ i₂) → H1PassiveParameterV1 k → F1ZSym := fun i₁ i₂ => Fin.addCases (P_A i₁ i₂) (P_B i₁ i₂)
      have hGlS : ∀ i₁ i₂, ∃ P_ij : H1PassiveParameterV1 k → F1ZSym,
          let W_ij := ⋃ t : Fin (N_S i₁ i₂), U_S i₁ i₂ t
          let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
          let b₁ := ref₁ (chartSwap₁ i₁); let b₂ := ref₂ (chartSwap₂ i₂)
          IsOpen W_ij ∧ f1IsConic W_ij ∧ W_ij ⊆ f1ConicSector ∧
          f4FamilyIsAnalytic 0 Ω_gl W_ij P_ij ∧
          f4FamilyIsAnalytic 0 Ω_gl W_ij (fun p => f1ZAdjoint 0 (P_ij p)) ∧
          ∀ p ∈ Ω_gl,
            let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
            let Rbar₁ := conjOpTuple (R₁_bar (h4ConjParamV1 p)); let Rbar₂ := conjOpTuple (R₂_bar (h4ConjParamV1 p))
            let J_rev₁ := conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p)); let J_rev₂ := conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
            g5IsNormalizedUnitary W_ij (P_ij p) ∧
            W_ij ⊆ opCompDtgt Rbar₁ (R₁ p) J_rev₁ i₁ (chartSwap₁ i₁) ∧ W_ij ⊆ O_p.OOp b₁ b₂ ∧
            Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W_ij (opCompDtgt Rbar₂ (R₂ p) J_rev₂ i₂ (chartSwap₂ i₂)) ∧
            Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ (chartSwap₁ i₁)) W_ij (Obar_p.OOp a₁ a₂) ∧
            (∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_ij →
              Set.MapsTo (fun q => opCompPhaseMap Rbar₂ J_rev₂ i₂ (chartSwap₂ i₂) (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A)) (g5Ad (P_ij p) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) ∧
            (∀ P' : F1ZSym, g5IsNormalizedUnitary W_ij P' →
              (∀ (V_src V_tgt : Set F1PhasePt),
                IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
                IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_ij →
                Set.MapsTo (fun q => opCompPhaseMap Rbar₂ J_rev₂ i₂ (chartSwap₂ i₂) (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
                ∀ m A, f1ZIsAnalytic m V_src A →
                  f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A)) (g5Ad P' m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
              f1ZEqOn W_ij P' (P_ij p)) := fun i₁ i₂ => by
        obtain ⟨P_ij, h1, h2, h3, h4, h5, _, h7⟩ :=
          hUnion.1 F f₁ Ω₁ Ω₂ Ω_gl ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
            chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
            h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
            J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
            U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
            JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
            JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
            V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
            phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
            V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
            phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
            i₁ i₂ (N_S i₁ i₂) (U_S i₁ i₂) (P_S i₁ i₂) hCh1 hCh1b hCh2 hCh2b hΩgl_o (hΩgl_sub1.trans hΩs1_sub)
            (by
              intro t; revert t
              refine Fin.addCases (fun s => ?_) (fun s => ?_)
              · dsimp only [U_S, P_S]; rw [Fin.addCases_left, Fin.addCases_left]; exact hPatchA i₁ i₂ s
              · dsimp only [U_S, P_S]; rw [Fin.addCases_right, Fin.addCases_right]
                have h := hPatchB i₁ i₂ s
                dsimp only at h ⊢
                simp only [hΩ_eq, href1, hsw1, hR1, hUt2, hJO1, hJO2, href2, hsw2] at h
                simp only [href1, hR1, hJ1, href2, hR2, hJ2]
                exact h)
        exact ⟨P_ij, h1, h2, h3, h4, h5, h7⟩
      choose P_sym hSym using hGlS
      let W_sym := fun i₁ i₂ => ⋃ t : Fin (N_S i₁ i₂), U_S i₁ i₂ t
      have hSubA : ∀ i₁ i₂, ⋃ t : Fin (N_A i₁ i₂), U_A i₁ i₂ t ⊆ W_sym i₁ i₂ := fun i₁ i₂ q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        exact Set.mem_iUnion.mpr ⟨Fin.castAdd _ t, by simpa only [U_S, Fin.addCases_left] using ht⟩
      have hSubB : ∀ j₁ j₂, ⋃ t : Fin (N_B j₁ j₂), U_B j₁ j₂ t ⊆ W_sym j₁ j₂ := fun j₁ j₂ q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        exact Set.mem_iUnion.mpr ⟨Fin.natAdd _ t, by simpa only [U_S, Fin.addCases_right] using ht⟩
      have hSubU1 : ∀ i₁ i₂, ⋃ t : Fin (N_u1 i₁ i₂), U_u1 i₁ i₂ t ⊆ W_sym i₁ i₂ := fun i₁ i₂ q hq =>
        hSubA i₁ i₂ (by rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩; exact Set.mem_iUnion.mpr ⟨Fin.castAdd _ t, by simpa only [U_A, Fin.addCases_left] using ht⟩)
      have hSubC1 : ∀ j₁ j₂, ⋃ t : Fin (N_c1 j₁ j₂), U_c1 j₁ j₂ t ⊆ W_sym j₁ j₂ := fun j₁ j₂ q hq =>
        hSubB j₁ j₂ (by rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩; exact Set.mem_iUnion.mpr ⟨Fin.natAdd _ t, by simpa only [U_B, Fin.addCases_right] using ht⟩)
      have hSubU2 : ∀ j₁ j₂, ⋃ t : Fin (N_u2 j₁ j₂), U_u2 j₁ j₂ t ⊆ W_sym j₁ j₂ := fun j₁ j₂ q hq =>
        hSubB j₁ j₂ (by rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩; exact Set.mem_iUnion.mpr ⟨Fin.castAdd _ t, by simpa only [U_B, Fin.addCases_left] using ht⟩)
      have hOv1 := hUnion.2 F f₁ Ω₁ Ω₂ Ω_gl ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
        chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
        J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
        JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
        JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
        V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
        phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
        V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
        phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
        W_sym W_sym W_sq1 (fun p i₁ i₂ => P_sym i₁ i₂ p) (fun p j₁ j₂ => P_sym j₁ j₂ p)
        hCh1 hCh1b hCh2 hCh2b hΩgl_o (hΩgl_sub1.trans hΩs1_sub) hSym
        (fun j₁ j₂ => by
          have h := hSym j₁ j₂
          exact ⟨h.1, h.2.1, h.2.2.1, fun pb hpb => by
            have hp' := h.2.2.2.2.2 pb (hΩ_eq ▸ hpb)
            simpa only [href1, hsw1, hR1, hJ1, hJO1, href2, hsw2, hR2, hJ2, hJO2] using
              (⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)⟩)
        (fun p hp ab1 ab2 z t ht => by
          obtain ⟨j₁, j₂, h1, h2, hM⟩ := hSky1 p (hΩgl_sub1 hp) ab1 ab2 z t ht
          have hS1 : chartSwap₁ (chartSwap₁_bar j₁) = j₁ := (hCh1.2.2.2.1 j₁).1
          have hS2 : chartSwap₂ (chartSwap₂_bar j₂) = j₂ := (hCh2.2.2.2.1 j₂).1
          exact ⟨chartSwap₁_bar j₁, chartSwap₂_bar j₂, hS1.symm ▸ h1, hS2.symm ▸ h2,
            hSubU1 _ _ ((hWsq1 j₁ j₂).2.2.2.1 (hS1.symm ▸ hM))⟩)
        (fun j₁ j₂ => by
          have h := hWsq1 j₁ j₂
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (hSubU1 _ _), fun p hp =>
            ⟨(h.2.2.2.2 p (hΩgl_sub1 hp)).1, (h.2.2.2.2 p (hΩgl_sub1 hp)).2.1,
             fun q hq => s34b_f1ConjPhaseSet_mono (hSubC1 j₁ j₂) ((h.2.2.2.2 p (hΩgl_sub1 hp)).2.2 hq)⟩⟩)
        (fun p hp => hSky1 p (hΩgl_sub1 hp))
      have hOv2 : IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl_bar Ω_gl_bar n₁ n₂
          ref₁_bar ref₁ ref₂_bar ref₂ chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂
          R₁_bar R₁ R₂_bar R₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
          JOp₁_bar JOp₂_bar ZOp₁_bar ZOp₂_bar jMod₁_bar jMod₂_bar W_sym W_sym
          (fun p i₁ i₂ => P_sym i₁ i₂ p) (fun p j₁ j₂ => P_sym j₁ j₂ p) := by
        simpa only [hΩ_eq, href1, hsw1, hR1, hJ1, hJO1, hZO1, hjM1, href2, hsw2, hR2, hJ2, hJO2, hZO2, hjM2] using hOv1
      refine ⟨Ω_gl, W_sym, W_sym, fun p i₁ i₂ => P_sym i₁ i₂ p, fun p i₁ i₂ => P_sym i₁ i₂ p,
        hΩgl_o, hp₀_gl, hΩgl_sub1.trans hΩs1_sub, hΩgl_sym, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩,
        hOv1, hOv2,
        fun p hp ab1 ab2 z hz1 hz2 j₁ j₂ hc1 hc2 => by
          have h := hCr1 p (hΩgl_sub1 hp) ab1 ab2 z hz1 hz2 j₁ j₂ hc1 hc2
          exact ⟨h.1, h.2.1, fun t ht => hSubU1 _ _ (h.2.2 t ht)⟩,
        fun pb hpb ab1 ab2 z hz1 hz2 i₁ i₂ hc1 hc2 => by
          have h := hCr2 pb (hΩglb_sub2 hpb) ab1 ab2 z hz1 hz2 i₁ i₂ hc1 hc2
          exact ⟨h.1, h.2.1, fun t ht => hSubU2 _ _ (h.2.2 t ht)⟩⟩
    · -- General (non-self-conjugate) case: glue `A` on `Ω_gl` and `B` on `Ω_gl_bar` separately!
      have hGlA : ∀ i₁ i₂, ∃ P_ij : H1PassiveParameterV1 k → F1ZSym,
          let W_ij := ⋃ t : Fin (N_A i₁ i₂), U_A i₁ i₂ t
          let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
          let b₁ := ref₁ (chartSwap₁ i₁); let b₂ := ref₂ (chartSwap₂ i₂)
          IsOpen W_ij ∧ f1IsConic W_ij ∧ W_ij ⊆ f1ConicSector ∧
          f4FamilyIsAnalytic 0 Ω_gl W_ij P_ij ∧
          f4FamilyIsAnalytic 0 Ω_gl W_ij (fun p => f1ZAdjoint 0 (P_ij p)) ∧
          ∀ p ∈ Ω_gl,
            let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
            let Rbar₁ := conjOpTuple (R₁_bar (h4ConjParamV1 p)); let Rbar₂ := conjOpTuple (R₂_bar (h4ConjParamV1 p))
            let J_rev₁ := conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p)); let J_rev₂ := conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
            g5IsNormalizedUnitary W_ij (P_ij p) ∧
            W_ij ⊆ opCompDtgt Rbar₁ (R₁ p) J_rev₁ i₁ (chartSwap₁ i₁) ∧ W_ij ⊆ O_p.OOp b₁ b₂ ∧
            Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W_ij (opCompDtgt Rbar₂ (R₂ p) J_rev₂ i₂ (chartSwap₂ i₂)) ∧
            Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ (chartSwap₁ i₁)) W_ij (Obar_p.OOp a₁ a₂) ∧
            (∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_ij →
              Set.MapsTo (fun q => opCompPhaseMap Rbar₂ J_rev₂ i₂ (chartSwap₂ i₂) (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A)) (g5Ad (P_ij p) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) ∧
            (∀ P' : F1ZSym, g5IsNormalizedUnitary W_ij P' →
              (∀ (V_src V_tgt : Set F1PhasePt),
                IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
                IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_ij →
                Set.MapsTo (fun q => opCompPhaseMap Rbar₂ J_rev₂ i₂ (chartSwap₂ i₂) (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
                ∀ m A, f1ZIsAnalytic m V_src A →
                  f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A)) (g5Ad P' m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
              f1ZEqOn W_ij P' (P_ij p)) := fun i₁ i₂ => by
        obtain ⟨P_ij, h1, h2, h3, h4, h5, _, h7⟩ :=
          hUnion.1 F f₁ Ω₁ Ω₂ Ω_gl ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
            chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
            h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
            J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
            U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
            JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
            JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
            V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
            phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
            V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
            phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
            i₁ i₂ (N_A i₁ i₂) (U_A i₁ i₂) (P_A i₁ i₂) hCh1 hCh1b hCh2 hCh2b hΩgl_o (hΩgl_sub1.trans hΩs1_sub) (hPatchA i₁ i₂)
        exact ⟨P_ij, h1, h2, h3, h4, h5, h7⟩
      have hGlB : ∀ j₁ j₂, ∃ P_ij : H1PassiveParameterV1 k → F1ZSym,
          let W_ij := ⋃ t : Fin (N_B j₁ j₂), U_B j₁ j₂ t
          let a₁ := ref₁_bar (chartSwap₁_bar j₁); let a₂ := ref₂_bar (chartSwap₂_bar j₂)
          let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
          IsOpen W_ij ∧ f1IsConic W_ij ∧ W_ij ⊆ f1ConicSector ∧
          f4FamilyIsAnalytic 0 Ω_gl_bar W_ij P_ij ∧
          f4FamilyIsAnalytic 0 Ω_gl_bar W_ij (fun pb => f1ZAdjoint 0 (P_ij pb)) ∧
          ∀ pb ∈ Ω_gl_bar,
            let O_pb := O pb.1 pb.2; let Obar_pb := h4ConjParamOpV1 O pb
            let Rbar₁_b := conjOpTuple (R₁ (h4ConjParamV1 pb)); let Rbar₂_b := conjOpTuple (R₂ (h4ConjParamV1 pb))
            let J_rev₁_b := conjCalibratedAffineHom (J_aff₁ (h4ConjParamV1 pb)); let J_rev₂_b := conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
            g5IsNormalizedUnitary W_ij (P_ij pb) ∧
            W_ij ⊆ opCompDtgt Rbar₁_b (R₁_bar pb) J_rev₁_b j₁ (chartSwap₁_bar j₁) ∧ W_ij ⊆ O_pb.OOp a₁ a₂ ∧
            Set.MapsTo (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂)) W_ij (opCompDtgt Rbar₂_b (R₂_bar pb) J_rev₂_b j₂ (chartSwap₂_bar j₂)) ∧
            Set.MapsTo (opCompPhaseMap Rbar₁_b J_rev₁_b j₁ (chartSwap₁_bar j₁)) W_ij (Obar_pb.OOp b₁ b₂) ∧
            (∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂_b.UOp j₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_ij →
              Set.MapsTo (fun q => opCompPhaseMap Rbar₂_b J_rev₂_b j₂ (chartSwap₂_bar j₂) (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp b₁ b₂ A)) (g5Ad (P_ij pb) m (O_pb.phiOp a₁ a₂ (JOp₂_bar pb j₂ A)))) ∧
            (∀ P' : F1ZSym, g5IsNormalizedUnitary W_ij P' →
              (∀ (V_src V_tgt : Set F1PhasePt),
                IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂_b.UOp j₂ →
                IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_ij →
                Set.MapsTo (fun q => opCompPhaseMap Rbar₂_b J_rev₂_b j₂ (chartSwap₂_bar j₂) (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) V_tgt V_src →
                ∀ m A, f1ZIsAnalytic m V_src A →
                  f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp b₁ b₂ A)) (g5Ad P' m (O_pb.phiOp a₁ a₂ (JOp₂_bar pb j₂ A)))) →
              f1ZEqOn W_ij P' (P_ij pb)) := fun j₁ j₂ => by
        obtain ⟨P_ij, h1, h2, h3, h4, h5, _, h7⟩ :=
          hUnion.1 F f₁ Ωbar₁ Ωbar₂ Ω_gl_bar ρ₁_bar ρ₁ ρ₂_bar ρ₂ n₁ n₂ ref₁_bar ref₁ ref₂_bar ref₂
            chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂ R₁_bar R₁ R₂_bar R₂
            h_to₁_bar h_to₁ h_from₁_bar h_from₁ h_to₂_bar h_to₂ h_from₂_bar h_from₂
            J_aff_orig₁_bar J_aff_orig₁ J_aff_orig₂_bar J_aff_orig₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
            U_tgt₁_bar U_tgt₁ U_sq₁_bar U_sq₁ U_ov₁_bar U_ov₁ U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar U_ov₂
            JOp₁_bar JOp₁ TOp₁_bar TOp₁ ZOp₁_bar ZOp₁ jMod₁_bar jMod₁ comp₁_bar comp₁
            JOp₂_bar JOp₂ TOp₂_bar TOp₂ ZOp₂_bar ZOp₂ jMod₂_bar jMod₂ comp₂_bar comp₂
            V_mod₁_bar V_mod₁ V_mid₁_bar V_mid₁ V_sq₁_bar V_sq₁ q0₁_bar q0₁ rZ₁_bar rTh₁_bar rZ₁ rTh₁
            phi_st₁_bar phi_st₁ straight₁_bar straight₁ iso₁_bar isoInv₁_bar iso₁ isoInv₁ τ_J₁_bar τ_J₁
            V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar V_sq₂ q0₂_bar q0₂ rZ₂_bar rTh₂_bar rZ₂ rTh₂
            phi_st₂_bar phi_st₂ straight₂_bar straight₂ iso₂_bar isoInv₂_bar iso₂ isoInv₂ τ_J₂_bar τ_J₂
            j₁ j₂ (N_B j₁ j₂) (U_B j₁ j₂) (P_B j₁ j₂) hCh1b (hΩ1_invol.symm ▸ hCh1) hCh2b (hΩ2_invol.symm ▸ hCh2)
            hΩglb_o (hΩglb_sub2.trans hΩs2_sub) (hPatchB j₁ j₂)
        exact ⟨P_ij, h1, h2, h3, h4, h5, h7⟩
      choose P_A_gl hAGl using hGlA
      choose P_B_gl hBGl using hGlB
      let W_gl := fun i₁ i₂ => ⋃ t : Fin (N_A i₁ i₂), U_A i₁ i₂ t
      let W_gl_bar := fun j₁ j₂ => ⋃ t : Fin (N_B j₁ j₂), U_B j₁ j₂ t
      have hSubU1 : ∀ i₁ i₂, ⋃ t : Fin (N_u1 i₁ i₂), U_u1 i₁ i₂ t ⊆ W_gl i₁ i₂ := fun i₁ i₂ q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        exact Set.mem_iUnion.mpr ⟨Fin.castAdd _ t, by simpa only [U_A, Fin.addCases_left] using ht⟩
      have hSubC2 : ∀ i₁ i₂, ⋃ t : Fin (N_c2 i₁ i₂), U_c2 i₁ i₂ t ⊆ W_gl i₁ i₂ := fun i₁ i₂ q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        exact Set.mem_iUnion.mpr ⟨Fin.natAdd _ t, by simpa only [U_A, Fin.addCases_right] using ht⟩
      have hSubU2 : ∀ j₁ j₂, ⋃ t : Fin (N_u2 j₁ j₂), U_u2 j₁ j₂ t ⊆ W_gl_bar j₁ j₂ := fun j₁ j₂ q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        exact Set.mem_iUnion.mpr ⟨Fin.castAdd _ t, by simpa only [U_B, Fin.addCases_left] using ht⟩
      have hSubC1 : ∀ j₁ j₂, ⋃ t : Fin (N_c1 j₁ j₂), U_c1 j₁ j₂ t ⊆ W_gl_bar j₁ j₂ := fun j₁ j₂ q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        exact Set.mem_iUnion.mpr ⟨Fin.natAdd _ t, by simpa only [U_B, Fin.addCases_right] using ht⟩
      have hOv1 := hUnion.2 F f₁ Ω₁ Ω₂ Ω_gl ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
        chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
        h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
        J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
        JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
        JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
        V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
        phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
        V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
        phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
        W_gl W_gl_bar W_sq1 (fun p i₁ i₂ => P_A_gl i₁ i₂ p) (fun pb j₁ j₂ => P_B_gl j₁ j₂ pb)
        hCh1 hCh1b hCh2 hCh2b hΩgl_o (hΩgl_sub1.trans hΩs1_sub) hAGl
        (fun j₁ j₂ => ⟨(hBGl j₁ j₂).1, (hBGl j₁ j₂).2.1, (hBGl j₁ j₂).2.2.1, fun pb hpb =>
          let h := (hBGl j₁ j₂).2.2.2.2.2 pb hpb
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩)
        (fun p hp ab1 ab2 z t ht => by
          obtain ⟨j₁, j₂, h1, h2, hM⟩ := hSky1 p (hΩgl_sub1 hp) ab1 ab2 z t ht
          have hS1 : chartSwap₁ (chartSwap₁_bar j₁) = j₁ := (hCh1.2.2.2.1 j₁).1
          have hS2 : chartSwap₂ (chartSwap₂_bar j₂) = j₂ := (hCh2.2.2.2.1 j₂).1
          exact ⟨chartSwap₁_bar j₁, chartSwap₂_bar j₂, hS1.symm ▸ h1, hS2.symm ▸ h2,
            hSubU1 _ _ ((hWsq1 j₁ j₂).2.2.2.1 (hS1.symm ▸ hM))⟩)
        (fun j₁ j₂ => by
          have h := hWsq1 j₁ j₂
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (hSubU1 _ _), fun p hp =>
            ⟨(h.2.2.2.2 p (hΩgl_sub1 hp)).1, (h.2.2.2.2 p (hΩgl_sub1 hp)).2.1,
             fun q hq => s34b_f1ConjPhaseSet_mono (hSubC1 j₁ j₂) ((h.2.2.2.2 p (hΩgl_sub1 hp)).2.2 hq)⟩⟩)
        (fun p hp => hSky1 p (hΩgl_sub1 hp))
      have hΩgl_invol : h4ConjParamV1 ⁻¹' Ω_gl_bar = Ω_gl := by ext p; simp [Ω_gl_bar, s34b_h4ConjParam_invol]
      have hOv2 := hUnion.2 F f₁ Ωbar₁ Ωbar₂ Ω_gl_bar ρ₁_bar ρ₁ ρ₂_bar ρ₂ n₁ n₂ ref₁_bar ref₁ ref₂_bar ref₂
        chartSwap₁_bar chartSwap₁ chartSwap₂_bar chartSwap₂ R₁_bar R₁ R₂_bar R₂
        h_to₁_bar h_to₁ h_from₁_bar h_from₁ h_to₂_bar h_to₂ h_from₂_bar h_from₂
        J_aff_orig₁_bar J_aff_orig₁ J_aff_orig₂_bar J_aff_orig₂ J_aff₁_bar J_aff₁ J_aff₂_bar J_aff₂
        U_tgt₁_bar U_tgt₁ U_sq₁_bar U_sq₁ U_ov₁_bar U_ov₁ U_tgt₂_bar U_tgt₂ U_sq₂_bar U_sq₂ U_ov₂_bar U_ov₂
        JOp₁_bar JOp₁ TOp₁_bar TOp₁ ZOp₁_bar ZOp₁ jMod₁_bar jMod₁ comp₁_bar comp₁
        JOp₂_bar JOp₂ TOp₂_bar TOp₂ ZOp₂_bar ZOp₂ jMod₂_bar jMod₂ comp₂_bar comp₂
        V_mod₁_bar V_mod₁ V_mid₁_bar V_mid₁ V_sq₁_bar V_sq₁ q0₁_bar q0₁ rZ₁_bar rTh₁_bar rZ₁ rTh₁
        phi_st₁_bar phi_st₁ straight₁_bar straight₁ iso₁_bar isoInv₁_bar iso₁ isoInv₁ τ_J₁_bar τ_J₁
        V_mod₂_bar V_mod₂ V_mid₂_bar V_mid₂ V_sq₂_bar V_sq₂ q0₂_bar q0₂ rZ₂_bar rTh₂_bar rZ₂ rTh₂
        phi_st₂_bar phi_st₂ straight₂_bar straight₂ iso₂_bar isoInv₂_bar iso₂ isoInv₂ τ_J₂_bar τ_J₂
        W_gl_bar W_gl W_sq2 (fun pb j₁ j₂ => P_B_gl j₁ j₂ pb) (fun p i₁ i₂ => P_A_gl i₁ i₂ p)
        hCh1b (hΩ1_invol.symm ▸ hCh1) hCh2b (hΩ2_invol.symm ▸ hCh2) hΩglb_o (hΩglb_sub2.trans hΩs2_sub) hBGl
        (fun i₁ i₂ => ⟨(hAGl i₁ i₂).1, (hAGl i₁ i₂).2.1, (hAGl i₁ i₂).2.2.1, fun p hp =>
          let h := (hAGl i₁ i₂).2.2.2.2.2 p (hΩgl_invol ▸ hp)
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩)
        (fun pb hpb ab1 ab2 z t ht => by
          obtain ⟨i₁, i₂, h1, h2, hM⟩ := hSky2 pb (hΩglb_sub2 hpb) ab1 ab2 z t ht
          have hS1 : chartSwap₁_bar (chartSwap₁ i₁) = i₁ := (hCh1.2.2.2.1 i₁).2
          have hS2 : chartSwap₂_bar (chartSwap₂ i₂) = i₂ := (hCh2.2.2.2.1 i₂).2
          exact ⟨chartSwap₁ i₁, chartSwap₂ i₂, hS1.symm ▸ h1, hS2.symm ▸ h2,
            hSubU2 _ _ ((hWsq2 i₁ i₂).2.2.2.1 (hS1.symm ▸ hM))⟩)
        (fun i₁ i₂ => by
          have h := hWsq2 i₁ i₂
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (hSubU2 _ _), fun pb hpb =>
            ⟨(h.2.2.2.2 pb (hΩglb_sub2 hpb)).1, (h.2.2.2.2 pb (hΩglb_sub2 hpb)).2.1,
             fun q hq => s34b_f1ConjPhaseSet_mono (hSubC2 i₁ i₂) ((h.2.2.2.2 pb (hΩglb_sub2 hpb)).2.2 hq)⟩⟩)
        (fun pb hpb => hSky2 pb (hΩglb_sub2 hpb))
      refine ⟨Ω_gl, W_gl, W_gl_bar, fun p i₁ i₂ => P_A_gl i₁ i₂ p, fun pb j₁ j₂ => P_B_gl j₁ j₂ pb,
        hΩgl_o, hp₀_gl, hΩgl_sub1.trans hΩs1_sub, hΩgl_sym,
        fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
          False.elim (hSelf ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩),
        hOv1, hOv2,
        fun p hp ab1 ab2 z hz1 hz2 j₁ j₂ hc1 hc2 => by
          have h := hCr1 p (hΩgl_sub1 hp) ab1 ab2 z hz1 hz2 j₁ j₂ hc1 hc2
          exact ⟨h.1, h.2.1, fun t ht => hSubU1 _ _ (h.2.2 t ht)⟩,
        fun pb hpb ab1 ab2 z hz1 hz2 i₁ i₂ hc1 hc2 => by
          have h := hCr2 pb (hΩglb_sub2 hpb) ab1 ab2 z hz1 hz2 i₁ i₂ hc1 hc2
          exact ⟨h.1, h.2.1, fun t ht => hSubU2 _ _ (h.2.2 t ht)⟩⟩
  refine ⟨?_, hMain⟩
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar
    n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
    R₁ R₁_bar R₂ R₂_bar h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
    J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
    U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
    JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
    JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
    V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
    phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
    V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
    phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
    p₀
  dsimp only
  intro hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀ hB7
  obtain ⟨Ω_gl, W_gl, W_gl_bar, P, P_bar, h1, h2, h3, h4, h5, h6, h7, _, _⟩ :=
    hMain F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
      chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
      h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
      J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
      JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
      JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
      V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
      phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
      V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
      phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
      p₀ (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => False)
      hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀ hB7
      (fun _ _ _ _ => by convert (hCh1.1.inter hCh2.1).prod isOpen_univ using 1; ext ⟨p, z⟩; simp)
      (fun _ _ _ _ => by convert (hCh1b.1.inter hCh2b.1).prod isOpen_univ using 1; ext ⟨p, z⟩; simp)
      (fun _ _ _ _ _ _ _ hc => hc.elim) (fun _ _ _ _ _ _ _ hc => hc.elim)
  exact ⟨Ω_gl, W_gl, W_gl_bar, P, P_bar, h1, h2, h3, h4, h5, h6, h7⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
