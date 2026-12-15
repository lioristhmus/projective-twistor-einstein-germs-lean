module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3 Helper S3.2c: Symplectic Jacobian Local-Darboux Extraction, Overlap Intertwiner `TOp`, `D3` Associator Descent, and `f4FamilyIsAnalytic 0` on `U_ov`
(`T_h_4c2d_lorentz_family_top_descent_and_analytic_v1`)

Pure statement card (imports ONLY already-registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing the complete `TOp` and phase-analyticity engine
for S3 Helper S3.2:

1. **Fiberwise phase-map analyticity, `TOp` existence & uniqueness, and `D3` associator descent**:
   - Analyticity of `opCompPhaseMap` on `(R p).UOp (chartSwap i)` and its inverse `ΦInv` on
     `(Rbar p).UOp i`;
   - Existence and uniqueness of normalized unitary overlap intertwiners `T` on full `opCompDov`;
   - Exact triple-overlap associator descent on full `opCompD3` retaining BOTH `R.COp` and
     `Rbar.COp` for ANY family `TOp` satisfying normalized unitarity & pairwise overlap descent.
2. **Joint holomorphy `f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2)`** for both `TOp p i1 i2` and
   `f1ZAdjoint 0 (TOp p i1 i2)` via local 4-stage `ψ_ov`, `T_f_8` Clause (7), Schwarz reflection,
   `F.base.opParent` local inverses, `T_h_4c2a` Clause (5), and `s3-2a` local-to-global gluing.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.2c: fiberwise phase-map analyticity, `TOp` existence/uniqueness, `D3` associator
descent retaining both `R.COp` and `Rbar.COp`, and joint holomorphy `f4FamilyIsAnalytic 0` of
`TOp` and `f1ZAdjoint 0 TOp` on fixed overlap tubes `U_ov`. -/
def T_h_4c2d_lorentz_family_top_descent_and_analytic_v1_projective_v1 : Prop :=
  -- (1) Fiberwise phase-map analyticity, `TOp` existence & uniqueness, and `D3` associator descent.
  (∀ {n : ℕ} {Lam : ℂ} {R Rbar : IndependentOperatorTuple (Fin n)}
      {J_rev : CalibratedAffineHom (Fin n) (Fin n)} {chartSwap : Fin n → Fin n}
      {JOp JOpInv : Fin n → F1ZSym → F1ZSym} {ΦInv : Fin n → F1PhasePt → F1PhasePt},
      IsIndependentOperatorObjectV2 Lam R →
      IsIndependentOperatorObjectV2 Lam Rbar →
      IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev →
      (∀ i, opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i)) →
      (∀ i,
        f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i))
          (JOp i) (opCompPhaseMap Rbar J_rev i (chartSwap i)) ∧
        f1IsSheafLocalOpMap (opCompDtgt Rbar R J_rev i (chartSwap i)) (Rbar.UOp i)
          (JOpInv i) (ΦInv i) ∧
        Set.MapsTo (opCompPhaseMap Rbar J_rev i (chartSwap i))
          (opCompDtgt Rbar R J_rev i (chartSwap i)) (Rbar.UOp i) ∧
        Set.MapsTo (ΦInv i) (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i)) ∧
        (∀ q ∈ opCompDtgt Rbar R J_rev i (chartSwap i),
          ΦInv i (opCompPhaseMap Rbar J_rev i (chartSwap i) q) = q) ∧
        (∀ w ∈ Rbar.UOp i,
          opCompPhaseMap Rbar J_rev i (chartSwap i) (ΦInv i w) = w) ∧
        (∀ w ∈ Rbar.UOp i, ∀ c : ℂ, c ≠ 0 →
          ΦInv i (w.1, c • w.2) = ((ΦInv i w).1, c • (ΦInv i w).2))) →
      -- (1a) Analyticity of `opCompPhaseMap` and `ΦInv`
      (∀ i, AnalyticOnNhd ℂ (opCompPhaseMap Rbar J_rev i (chartSwap i)) (R.UOp (chartSwap i)) ∧
        AnalyticOnNhd ℂ (ΦInv i) (Rbar.UOp i)) ∧
      -- (1b) Existence of normalized unitary overlap intertwiner `T` on full `opCompDov`
      (∀ i1 i2 : Fin n,
        let Dov := opCompDov Rbar R J_rev i1 i2 (chartSwap i1) (chartSwap i2)
        ∃ T : F1ZSym,
          g5IsNormalizedUnitary Dov T ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap Rbar J_rev i2 (chartSwap i2)
                (f1ContactSymplect (R.phiY (chartSwap i1) (chartSwap i2))
                  (R.cY (chartSwap i1) (chartSwap i2)) q)) V_tgt V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (JOp i1 (Rbar.phiOp i1 i2 P))
                (g5Ad T m (R.phiOp (chartSwap i1) (chartSwap i2) (JOp i2 P)))) ∧
      -- (1c) Triple-overlap associator descent on `opCompD3` for ANY intertwiner family `TOp`
      (∀ (TOp : Fin n → Fin n → F1ZSym),
        (∀ i1 i2 : Fin n,
          let Dov := opCompDov Rbar R J_rev i1 i2 (chartSwap i1) (chartSwap i2)
          g5IsNormalizedUnitary Dov (TOp i1 i2) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap Rbar J_rev i2 (chartSwap i2)
                (f1ContactSymplect (R.phiY (chartSwap i1) (chartSwap i2))
                  (R.cY (chartSwap i1) (chartSwap i2)) q)) V_tgt V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (JOp i1 (Rbar.phiOp i1 i2 P))
                (g5Ad (TOp i1 i2) m (R.phiOp (chartSwap i1) (chartSwap i2) (JOp i2 P)))) →
        ∀ i1 i2 i3 : Fin n,
          let D3 := opCompD3 Rbar R J_rev i1 i2 i3 (chartSwap i1) (chartSwap i2) (chartSwap i3)
          f1ZEqOn D3
            (f1ZProd 0 0
              (f1ZProd 0 0 (TOp i1 i2) (R.phiOp (chartSwap i1) (chartSwap i2) (TOp i2 i3)))
              (R.COp (chartSwap i1) (chartSwap i2) (chartSwap i3)))
            (f1ZProd 0 0 (JOp i1 (Rbar.COp i1 i2 i3)) (TOp i1 i3)))) ∧
  -- (2) Joint holomorphy `f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2)` for `TOp` and `f1ZAdjoint 0 TOp`.
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      {Ω_s : Set (H1PassiveParameterV1 k)} {n : ℕ}
      {ref refBar : Fin n → ι} {chartSwap chartSwapBar : Fin n → Fin n}
      {R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)}
      {J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)}
      {U_tgt U_tgt_bar : Fin n → Set F1PhasePt} {U_ov : Fin n → Fin n → Set F1PhasePt}
      {JOp JOpInv JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym}
      {TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym},
      IsOpen Ω_s → Ω_s ⊆ F.param → h4ConjParamV1 ⁻¹' Ω_s ⊆ F.param →
      (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
      (∀ p ∈ Ω_s,
        let pbar := h4ConjParamV1 p
        let Rbar := conjOpTuple (R_bar pbar)
        let J_rev := conjCalibratedAffineHom (J_aff_bar pbar)
        IsIndependentOperatorObjectV2 (L p.1 p.2) (R p) ∧
        IsIndependentOperatorObjectV2 (L p.1 p.2) Rbar ∧
        IsOpFiniteRefinementV2 (O p.1 p.2) (R p) ref ∧
        IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
        (∀ x y, (R p).phiOp x y = (O p.1 p.2).phiOp (ref x) (ref y)) ∧
        (∀ x y, (R_bar pbar).phiOp x y = (O pbar.1 pbar.2).phiOp (refBar x) (refBar y)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine (R p)) J_rev ∧
        (∀ i, opCompDtgt Rbar (R p) J_rev i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
        (∀ i, opCompDtgt (conjOpTuple (R p)) (R_bar pbar) (conjCalibratedAffineHom (J_aff p)) i (chartSwapBar i) =
          (R_bar pbar).UOp (chartSwapBar i))) →
      (∀ i, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
        (∀ p ∈ Ω_s, U_tgt i ⊆ (R p).UOp (chartSwap i)) ∧
        (∀ c : Fin 3,
          f4FamilyIsAnalytic 0 Ω_s (U_tgt i) (fun p => JOp p i (f1ZCoordY c)) ∧
          f4FamilyIsAnalytic 1 Ω_s (U_tgt i) (fun p => JOp p i (f1ZCoordP c)))) →
      (∀ i, IsOpen (U_tgt_bar i) ∧ f1IsConic (U_tgt_bar i) ∧ U_tgt_bar i ⊆ f1ConicSector ∧
        (∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_s, U_tgt_bar i ⊆ (R_bar pbar).UOp (chartSwapBar i)) ∧
        (∀ c : Fin 3,
          f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_s) (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordY c)) ∧
          f4FamilyIsAnalytic 1 (h4ConjParamV1 ⁻¹' Ω_s) (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordP c)))) →
      (∀ i,
        let Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p => opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p)))
            (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i (chartSwap i)
        let ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p q =>
            let r := opCompPhaseMap (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p))
              (chartSwap i) i (conjVec q.1, conjVec q.2)
            (conjVec r.1, conjVec r.2)
        (∀ p ∈ Ω_s,
          f1IsSheafLocalOpMap ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) ((R p).UOp (chartSwap i)) (JOp p i) (Φ p) ∧
          f1IsSheafLocalOpMap ((R p).UOp (chartSwap i)) ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) (JOpInv p i) (ΦInv p) ∧
          Set.MapsTo (Φ p) ((R p).UOp (chartSwap i)) ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) ∧
          Set.MapsTo (ΦInv p) ((conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) ((R p).UOp (chartSwap i)) ∧
          (∀ q ∈ (R p).UOp (chartSwap i), ΦInv p (Φ p q) = q) ∧
          (∀ w ∈ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i, Φ p (ΦInv p w) = w) ∧
          (∀ V_tgt V_rev V_inv,
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ (R p).UOp (chartSwap i) →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i →
            IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ (R p).UOp (chartSwap i) → V_inv ⊆ V_tgt →
            Set.MapsTo (ΦInv p) V_rev V_tgt → Set.MapsTo (Φ p) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp p i (JOpInv p i P)) P)) ∧
        (∀ Ω'' V_src V_tgt m P,
          IsOpen Ω'' → Ω'' ⊆ Ω_s →
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
          (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))) ∧
        (∀ Ω'' V_tgt V_rev m P,
          IsOpen Ω'' → Ω'' ⊆ Ω_s →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
          IsOpen V_rev → f1IsConic V_rev → (∀ p ∈ Ω'', V_rev ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) →
          (∀ p ∈ Ω'', Set.MapsTo (ΦInv p) V_rev V_tgt) →
          f4FamilyIsAnalytic m Ω'' V_tgt P →
          f4FamilyIsAnalytic m Ω'' V_rev (fun p => JOpInv p i (P p)))) →
      (∀ i pbar, pbar ∈ h4ConjParamV1 ⁻¹' Ω_s →
        f1IsSheafLocalOpMap ((conjOpTuple (R (h4ConjParamV1 pbar))).UOp i) ((R_bar pbar).UOp (chartSwapBar i))
          (JOp_bar pbar i)
          (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pbar)))
            (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) i (chartSwapBar i))) →
      ∀ i1 i2 : Fin n,
        (IsOpen (U_ov i1 i2) ∧ f1IsConic (U_ov i1 i2) ∧ U_ov i1 i2 ⊆ f1ConicSector ∧ U_ov i1 i2 ⊆ U_tgt i1 ∧
          (∀ p ∈ Ω_s,
            let Rbar := conjOpTuple (R_bar (h4ConjParamV1 p))
            let J_rev := conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
            U_ov i1 i2 ⊆ opCompDov Rbar (R p) J_rev i1 i2 (chartSwap i1) (chartSwap i2) ∧
            Set.MapsTo (f1ContactSymplect ((R p).phiY (chartSwap i1) (chartSwap i2))
              ((R p).cY (chartSwap i1) (chartSwap i2))) (U_ov i1 i2) (U_tgt i2) ∧
            Set.MapsTo (opCompPhaseMap Rbar J_rev i1 (chartSwap i1))
              (U_ov i1 i2) (f1ConjPhaseSet (U_tgt_bar (chartSwap i1))) ∧
            Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i2 (chartSwap i2)
              (f1ContactSymplect ((R p).phiY (chartSwap i1) (chartSwap i2))
                ((R p).cY (chartSwap i1) (chartSwap i2)) q))
              (U_ov i1 i2) (f1ConjPhaseSet (U_tgt_bar (chartSwap i2)))) ∧
          ((U_ov i1 i2).Nonempty → ∃ b_R b_L : β,
            (F.base.opParent b_R).i = ref (chartSwap i1) ∧ (F.base.opParent b_R).j = ref (chartSwap i2) ∧
            Ω_s ⊆ (F.base.opParent b_R).param ∧ U_ov i1 i2 ⊆ (F.base.opParent b_R).U_i ∧
            (F.base.opParent b_L).i = refBar i1 ∧ (F.base.opParent b_L).j = refBar i2 ∧
            h4ConjParamV1 ⁻¹' Ω_s ⊆ (F.base.opParent b_L).param ∧
            ∀ p ∈ Ω_s, Set.MapsTo (opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p)))
              (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i1 (chartSwap i1))
              (U_ov i1 i2) (f1ConjPhaseSet (F.base.opParent b_L).U_i))) →
        (∀ p ∈ Ω_s,
          let Rbar := conjOpTuple (R_bar (h4ConjParamV1 p))
          let J_rev := conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
          let Dov := opCompDov Rbar (R p) J_rev i1 i2 (chartSwap i1) (chartSwap i2)
          g5IsNormalizedUnitary Dov (TOp p i1 i2) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i2 →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap Rbar J_rev i2 (chartSwap i2)
                (f1ContactSymplect ((R p).phiY (chartSwap i1) (chartSwap i2))
                  ((R p).cY (chartSwap i1) (chartSwap i2)) q)) V_tgt V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (JOp p i1 (Rbar.phiOp i1 i2 P))
                (g5Ad (TOp p i1 i2) m ((R p).phiOp (chartSwap i1) (chartSwap i2) (JOp p i2 P)))) →
        f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2) (fun p => TOp p i1 i2) ∧
        f4FamilyIsAnalytic 0 Ω_s (U_ov i1 i2) (fun p => f1ZAdjoint 0 (TOp p i1 i2)))

end ProjectiveTwistorEinsteinGerms.Cards

end
