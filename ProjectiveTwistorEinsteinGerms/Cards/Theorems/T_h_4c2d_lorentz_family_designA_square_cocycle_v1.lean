module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.4a1b2: Design A Fiberwise Paired Complex Real-Square Gluing Cocycle
(`T_h_4c2d_lorentz_family_designA_square_cocycle_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing the B4 Design A fiberwise paired complex
real-square gluing cocycle:
`f1ZEqOn W_sq_loc (ZOp₁ j₁) (f1ZProd 0 0 (f1ZProd 0 0 (JOp₁ i₁ (f1ZConj P_bar)) P) (O_p.phiOp b₁ b₂ (ZOp₂ j₂)))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.4a1b2: Design A fiberwise paired complex real-square gluing cocycle (B4). -/
def T_h_4c2d_lorentz_family_designA_square_cocycle_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
    {O_p O_pbar : IndependentOperatorTuple ι}
    {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
    {chartSwap₁ chartSwap₁_bar : Fin n₁ → Fin n₁}
    {chartSwap₂ chartSwap₂_bar : Fin n₂ → Fin n₂}
    {R₁ R₁_bar : IndependentOperatorTuple (Fin n₁)}
    {R₂ R₂_bar : IndependentOperatorTuple (Fin n₂)}
    {J_aff₁ J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_aff₂ J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp₁ JOp₁_bar : Fin n₁ → F1ZSym → F1ZSym}
    {JOp₂ JOp₂_bar : Fin n₂ → F1ZSym → F1ZSym}
    {ZOp₁ : Fin n₁ → F1ZSym} {ZOp₂ : Fin n₂ → F1ZSym}
    {j₁ : Fin n₁} {j₂ : Fin n₂}
    {W_gl W_gl_bar W_sq_loc : Set F1PhasePt} {P P_bar : F1ZSym},
    let i₁ : Fin n₁ := chartSwap₁_bar j₁
    let i₂ : Fin n₂ := chartSwap₂_bar j₂
    let a₁ : ι := ref₁_bar i₁
    let a₂ : ι := ref₂_bar i₂
    let b₁ : ι := ref₁ j₁
    let b₂ : ι := ref₂ j₂
    let Obar_p : IndependentOperatorTuple ι := conjOpTuple O_pbar
    let Obar_pbar : IndependentOperatorTuple ι := conjOpTuple O_p
    let Rbar₁ : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁_bar
    let Rbar₂ : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂_bar
    let Rbar₁_bar : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁
    let Rbar₂_bar : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂
    let J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁_bar
    let J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂_bar
    let J_rev₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁
    let J_rev₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂
    IsIndependentOperatorObjectV2 Lam O_p →
    IsIndependentOperatorObjectV2 (star Lam) O_pbar →
    IsIndependentOperatorObjectV2 Lam R₁ →
    IsIndependentOperatorObjectV2 (star Lam) R₁_bar →
    IsIndependentOperatorObjectV2 Lam R₂ →
    IsIndependentOperatorObjectV2 (star Lam) R₂_bar →
    IsOpFiniteRefinementV2 O_p R₁ ref₁ →
    IsOpFiniteRefinementV2 O_pbar R₁_bar ref₁_bar →
    IsOpFiniteRefinementV2 O_p R₂ ref₂ →
    IsOpFiniteRefinementV2 O_pbar R₂_bar ref₂_bar →
    chartSwap₁ i₁ = j₁ → chartSwap₂ i₂ = j₂ →
    f1IsSheafLocalOpMap (Rbar₁.UOp i₁) (opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁)
      (JOp₁ i₁) (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) →
    f1IsSheafLocalOpMap (Rbar₁_bar.UOp j₁) (opCompDtgt Rbar₁_bar R₁_bar J_rev₁_bar j₁ i₁)
      (JOp₁_bar j₁) (opCompPhaseMap Rbar₁_bar J_rev₁_bar j₁ i₁) →
    f1IsSheafLocalOpMap (Rbar₂.UOp i₂) (opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂)
      (JOp₂ i₂) (opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂) →
    f1IsSheafLocalOpMap (Rbar₂_bar.UOp j₂) (opCompDtgt Rbar₂_bar R₂_bar J_rev₂_bar j₂ i₂)
      (JOp₂_bar j₂) (opCompPhaseMap Rbar₂_bar J_rev₂_bar j₂ i₂) →
    g5IsNormalizedUnitary (opPairedRealDsqV1 R₁ R₁_bar J_aff₁ J_aff₁_bar chartSwap₁_bar j₁)
      (ZOp₁ j₁) →
    (∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ R₁.UOp j₁ →
      IsOpen V_tgt → f1IsConic V_tgt →
      V_tgt ⊆ opPairedRealDsqV1 R₁ R₁_bar J_aff₁ J_aff₁_bar chartSwap₁_bar j₁ →
      V_tgt ⊆ V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₁ i₁ (f1ZConj (JOp₁_bar j₁ (f1ZConj A)))) (g5Ad (ZOp₁ j₁) m A)) →
    g5IsNormalizedUnitary (opPairedRealDsqV1 R₂ R₂_bar J_aff₂ J_aff₂_bar chartSwap₂_bar j₂)
      (ZOp₂ j₂) →
    (∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ R₂.UOp j₂ →
      IsOpen V_tgt → f1IsConic V_tgt →
      V_tgt ⊆ opPairedRealDsqV1 R₂ R₂_bar J_aff₂ J_aff₂_bar chartSwap₂_bar j₂ →
      V_tgt ⊆ V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₂ i₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj A)))) (g5Ad (ZOp₂ j₂) m A)) →
    IsOpen W_gl → f1IsConic W_gl → W_gl ⊆ f1ConicSector →
    g5IsNormalizedUnitary W_gl P →
    W_gl ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ →
    W_gl ⊆ O_p.OOp b₁ b₂ →
    Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W_gl
      (opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂) →
    Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) W_gl (Obar_p.OOp a₁ a₂) →
    (∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
      Set.MapsTo (fun q : F1PhasePt =>
        opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q))
        V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ A))
          (g5Ad P m (O_p.phiOp b₁ b₂ (JOp₂ i₂ A)))) →
    IsOpen W_gl_bar → f1IsConic W_gl_bar → W_gl_bar ⊆ f1ConicSector →
    g5IsNormalizedUnitary W_gl_bar P_bar →
    W_gl_bar ⊆ opCompDtgt Rbar₁_bar R₁_bar J_rev₁_bar j₁ i₁ →
    W_gl_bar ⊆ O_pbar.OOp a₁ a₂ →
    Set.MapsTo (f1ContactSymplect (O_pbar.phiY a₁ a₂) (O_pbar.cY a₁ a₂)) W_gl_bar
      (opCompDtgt Rbar₂_bar R₂_bar J_rev₂_bar j₂ i₂) →
    Set.MapsTo (opCompPhaseMap Rbar₁_bar J_rev₁_bar j₁ i₁) W_gl_bar (Obar_pbar.OOp b₁ b₂) →
    (∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂_bar.UOp j₂ →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl_bar →
      Set.MapsTo (fun q : F1PhasePt =>
        opCompPhaseMap Rbar₂_bar J_rev₂_bar j₂ i₂
          (f1ContactSymplect (O_pbar.phiY a₁ a₂) (O_pbar.cY a₁ a₂) q))
        V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₁_bar j₁ (Obar_pbar.phiOp b₁ b₂ A))
          (g5Ad P_bar m (O_pbar.phiOp a₁ a₂ (JOp₂_bar j₂ A)))) →
    IsOpen W_sq_loc → f1IsConic W_sq_loc → W_sq_loc ⊆ f1ConicSector →
    W_sq_loc ⊆ W_gl →
    W_sq_loc ⊆ opPairedRealDsqV1 R₁ R₁_bar J_aff₁ J_aff₁_bar chartSwap₁_bar j₁ →
    Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W_sq_loc
      (opPairedRealDsqV1 R₂ R₂_bar J_aff₂ J_aff₂_bar chartSwap₂_bar j₂) →
    Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) W_sq_loc (f1ConjPhaseSet W_gl_bar) →
    f1ZEqOn W_sq_loc (ZOp₁ j₁)
      (f1ZProd 0 0
        (f1ZProd 0 0 (JOp₁ i₁ (f1ZConj P_bar)) P)
        (O_p.phiOp b₁ b₂ (ZOp₂ j₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
