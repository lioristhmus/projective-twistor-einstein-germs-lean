module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a2b1: Finite-Patch Union Gluing & Overlap-Gluing Assembly (`T_h_4c2d_lorentz_family_gluing_patch_union_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) providing two modular
overlap-gluing assembly lemmas for `s3-4a2b`:

1. **Finite-patch union gluing**: given any finite family `α : Fin N` of local jointly holomorphic
   normalized unitary gluings `(U_p α, P_p α)` on `Ω_gl ⊆ Ω₁ ∩ Ω₂` for an index pair `(i₁, i₂)`,
   glues them canonically on `W_gl := ⋃ α, U_p α` into a single jointly holomorphic normalized
   unitary family `P` (`f4FamilyIsAnalytic 0` for both `P` and `f1ZAdjoint 0 ∘ P`, with uniform
   Gevrey-1 bounds on every compact `S × K ⊆ Ω_gl × W_gl`) satisfying full intertwining and
   uniqueness on `W_gl`.
2. **Overlap-gluing package assembly**: combines per-pair glued `(W_gl, P)` on `Ω_gl` and
   `(W_gl_bar, P_bar)` on `h4ConjParamV1 ⁻¹' Ω_gl` with sky-covering `W_gl` and `W_sq_gl`
   (buffered into `U_sq₁`, `U_sq₂`, and `f1ConjPhaseSet (W_gl_bar j₁ j₂)`) via B3 module gluing
   (`s3-4a1m2`) and B4 Design A square cocycle (`s3-4a1b2`) to produce
   `IsRootedOpRealFamilyOverlapGluingV1` verbatim.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a2b1: finite-patch union gluing of local jointly holomorphic normalized comparison units
and full assembly of `IsRootedOpRealFamilyOverlapGluingV1`. -/
def T_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1 : Prop :=
  -- (1) Finite-patch union gluing of local jointly holomorphic normalized units on `⋃ α, U_p α`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω₁ Ω₂ Ω_gl : Set (H1PassiveParameterV1 k)) (ρ₁ ρ₁_bar ρ₂ ρ₂_bar : ℝ)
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
      (i₁ : Fin n₁) (i₂ : Fin n₂) (N : ℕ)
      (U_p : Fin N → Set F1PhasePt) (P_p : Fin N → H1PassiveParameterV1 k → F1ZSym),
      let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
      let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
      let Rbar₁ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁) :=
        fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
      let Rbar₂ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) :=
        fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
      let J_rev₁ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁) :=
        fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
      let J_rev₂ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) :=
        fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
      let j₁ : Fin n₁ := chartSwap₁ i₁
      let j₂ : Fin n₂ := chartSwap₂ i₂
      let a₁ : ι := ref₁_bar i₁
      let a₂ : ι := ref₂_bar i₂
      let b₁ : ι := ref₁ j₁
      let b₂ : ι := ref₂ j₂
      let W_gl : Set F1PhasePt := ⋃ t : Fin N, U_p t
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
      IsOpen Ω_gl → Ω_gl ⊆ Ω₁ ∩ Ω₂ →
      (∀ t : Fin N,
        IsOpen (U_p t) ∧ f1IsConic (U_p t) ∧ U_p t ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_gl (U_p t) (P_p t) ∧
        f4FamilyIsAnalytic 0 Ω_gl (U_p t) (fun p => f1ZAdjoint 0 (P_p t p)) ∧
        ∀ p ∈ Ω_gl,
          let O_p := O p.1 p.2
          let Obar_p := h4ConjParamOpV1 O p
          U_p t ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
          U_p t ⊆ O_p.OOp b₁ b₂ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (U_p t) (U_tgt₂ i₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (U_p t) (Obar_p.OOp a₁ a₂) ∧
          (∀ q ∈ U_p t,
            f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)
              (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁ q) =
            opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
              (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) ∧
          g5IsNormalizedUnitary (U_p t) (P_p t p) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_p t →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A))
                (g5Ad (P_p t p) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
      ∃ P : H1PassiveParameterV1 k → F1ZSym,
        IsOpen W_gl ∧ f1IsConic W_gl ∧ W_gl ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_gl W_gl P ∧
        f4FamilyIsAnalytic 0 Ω_gl W_gl (fun p => f1ZAdjoint 0 (P p)) ∧
        (∀ p ∈ Ω_gl, ∀ t : Fin N, f1ZEqOn (U_p t) (P p) (P_p t p)) ∧
        ∀ p ∈ Ω_gl,
          let O_p := O p.1 p.2
          let Obar_p := h4ConjParamOpV1 O p
          g5IsNormalizedUnitary W_gl (P p) ∧
          W_gl ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
          W_gl ⊆ O_p.OOp b₁ b₂ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W_gl
            (opCompDtgt (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ j₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) W_gl (Obar_p.OOp a₁ a₂) ∧
          (∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A))
                (g5Ad (P p) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) ∧
          (∀ P' : F1ZSym,
            g5IsNormalizedUnitary W_gl P' →
            (∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
              Set.MapsTo (fun q : F1PhasePt =>
                opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                  (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A))
                  (g5Ad P' m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
            f1ZEqOn W_gl P' (P p))) ∧
  -- (2) Full `IsRootedOpRealFamilyOverlapGluingV1` assembly from `(W_gl, W_gl_bar, P, P_bar, W_sq_gl)`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω₁ Ω₂ Ω_gl : Set (H1PassiveParameterV1 k)) (ρ₁ ρ₁_bar ρ₂ ρ₂_bar : ℝ)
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
      (W_gl W_gl_bar W_sq_gl : Fin n₁ → Fin n₂ → Set F1PhasePt)
      (P P_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym),
      let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
      let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
      let Ω_gl_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_gl
      let Rbar₁ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁) :=
        fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
      let Rbar₂ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) :=
        fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
      let Rbar₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁) :=
        fun pb => conjOpTuple (R₁ (h4ConjParamV1 pb))
      let Rbar₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) :=
        fun pb => conjOpTuple (R₂ (h4ConjParamV1 pb))
      let J_rev₁ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁) :=
        fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
      let J_rev₂ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) :=
        fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
      let J_rev₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁) :=
        fun pb => conjCalibratedAffineHom (J_aff₁ (h4ConjParamV1 pb))
      let J_rev₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) :=
        fun pb => conjCalibratedAffineHom (J_aff₂ (h4ConjParamV1 pb))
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
      IsOpen Ω_gl → Ω_gl ⊆ Ω₁ ∩ Ω₂ →
      (∀ i₁ i₂,
        let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
        let b₁ := ref₁ (chartSwap₁ i₁); let b₂ := ref₂ (chartSwap₂ i₂)
        IsOpen (W_gl i₁ i₂) ∧ f1IsConic (W_gl i₁ i₂) ∧ W_gl i₁ i₂ ⊆ f1ConicSector ∧
        f4FamilyIsAnalytic 0 Ω_gl (W_gl i₁ i₂) (fun p => P p i₁ i₂) ∧
        f4FamilyIsAnalytic 0 Ω_gl (W_gl i₁ i₂) (fun p => f1ZAdjoint 0 (P p i₁ i₂)) ∧
        ∀ p ∈ Ω_gl,
          let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
          g5IsNormalizedUnitary (W_gl i₁ i₂) (P p i₁ i₂) ∧
          W_gl i₁ i₂ ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ (chartSwap₁ i₁) ∧
          W_gl i₁ i₂ ⊆ O_p.OOp b₁ b₂ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (W_gl i₁ i₂)
            (opCompDtgt (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂)) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ (chartSwap₁ i₁)) (W_gl i₁ i₂)
            (Obar_p.OOp a₁ a₂) ∧
          (∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl i₁ i₂ →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂)
                (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A))
                (g5Ad (P p i₁ i₂) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) ∧
          (∀ P' : F1ZSym, g5IsNormalizedUnitary (W_gl i₁ i₂) P' →
            (∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl i₁ i₂ →
              Set.MapsTo (fun q : F1PhasePt =>
                opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂)
                  (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp a₁ a₂ A))
                  (g5Ad P' m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
            f1ZEqOn (W_gl i₁ i₂) P' (P p i₁ i₂))) →
      (∀ j₁ j₂,
        let a₁ := ref₁_bar (chartSwap₁_bar j₁); let a₂ := ref₂_bar (chartSwap₂_bar j₂)
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (W_gl_bar j₁ j₂) ∧ f1IsConic (W_gl_bar j₁ j₂) ∧ W_gl_bar j₁ j₂ ⊆ f1ConicSector ∧
        ∀ pb ∈ Ω_gl_bar,
          let O_pb := O pb.1 pb.2; let Obar_pb := h4ConjParamOpV1 O pb
          g5IsNormalizedUnitary (W_gl_bar j₁ j₂) (P_bar pb j₁ j₂) ∧
          W_gl_bar j₁ j₂ ⊆ opCompDtgt (Rbar₁_bar pb) (R₁_bar pb) (J_rev₁_bar pb) j₁ (chartSwap₁_bar j₁) ∧
          W_gl_bar j₁ j₂ ⊆ O_pb.OOp a₁ a₂ ∧
          Set.MapsTo (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂)) (W_gl_bar j₁ j₂)
            (opCompDtgt (Rbar₂_bar pb) (R₂_bar pb) (J_rev₂_bar pb) j₂ (chartSwap₂_bar j₂)) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁_bar pb) (J_rev₁_bar pb) j₁ (chartSwap₁_bar j₁))
            (W_gl_bar j₁ j₂) (Obar_pb.OOp b₁ b₂) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂_bar pb).UOp j₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl_bar j₁ j₂ →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap (Rbar₂_bar pb) (J_rev₂_bar pb) j₂ (chartSwap₂_bar j₂)
                (f1ContactSymplect (O_pb.phiY a₁ a₂) (O_pb.cY a₁ a₂) q)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp b₁ b₂ A))
                (g5Ad (P_bar pb j₁ j₂) m (O_pb.phiOp a₁ a₂ (JOp₂_bar pb j₂ A)))) →
      (∀ p ∈ Ω_gl, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ (i₁ : Fin n₁) (i₂ : Fin n₂),
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) (chartSwap₁ i₁) ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) (chartSwap₂ i₂) ∧
          f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) (chartSwap₁ i₁)) t ∈
            W_gl i₁ i₂) →
      (∀ j₁ j₂,
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        IsOpen (W_sq_gl j₁ j₂) ∧ f1IsConic (W_sq_gl j₁ j₂) ∧ W_sq_gl j₁ j₂ ⊆ f1ConicSector ∧
        W_sq_gl j₁ j₂ ⊆ W_gl i₁ i₂ ∧
        ∀ p ∈ Ω_gl,
          let pbar := h4ConjParamV1 p; let O_p := O p.1 p.2
          W_sq_gl j₁ j₂ ⊆ opPairedRealDsqV1 (R₁ p) (R₁_bar pbar) (J_aff₁ p) (J_aff₁_bar pbar) chartSwap₁_bar j₁ ∧
          Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (W_sq_gl j₁ j₂)
            (opPairedRealDsqV1 (R₂ p) (R₂_bar pbar) (J_aff₂ p) (J_aff₂_bar pbar) chartSwap₂_bar j₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (W_sq_gl j₁ j₂)
            (f1ConjPhaseSet (W_gl_bar j₁ j₂))) →
      (∀ p ∈ Ω_gl, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ (j₁ : Fin n₁) (j₂ : Fin n₂),
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) j₁ ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) j₂ ∧
          f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) j₁) t ∈ W_sq_gl j₁ j₂) →
      IsRootedOpRealFamilyOverlapGluingV1 O Ω_gl Ω_gl n₁ n₂
        ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
        R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
        JOp₁ JOp₂ ZOp₁ ZOp₂ jMod₁ jMod₂ W_gl W_gl_bar P P_bar)

end ProjectiveTwistorEinsteinGerms.Cards

end
