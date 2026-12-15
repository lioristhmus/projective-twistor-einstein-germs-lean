module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b2b: Parameterized `TOp` and `ZOp` Builder from Any Paired Operator Refinement
(`T_h_4c2d_lorentz_family_ref_to_top_zop_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given ANY paired symmetric operator refinement `(Ω', n, ref, refBar, chartSwap, chartSwapBar, R, R_bar,
J_aff, J_aff_bar, U_tgt, U_tgt_bar, U_sq, U_sq_bar, U_ov, U_ov_bar, JOp, JOpInv, JOp_bar, JOpInv_bar)`
satisfying the exact output contract of `T_h_4c2d_lorentz_family_paired_refinement_and_jop_v1`,
constructs `(TOp, TOp_bar, ZOp, ZOp_bar)` on the SAME `Ω'` and `(R, R_bar, JOp, JOp_bar)` satisfying:
1. Joint holomorphy `f4FamilyIsAnalytic 0` of `f4CoordDiff ψ_sq`, `ZOp`, `f1ZAdjoint 0 ZOp`, `TOp`,
   `f1ZAdjoint 0 TOp` and 1-parameter `f4ParamJet N` Euler inner-unit agreement on BOTH `Ω'` and `Ω'bar`;
2. Clause (3) of `IsRootedOpRealFamilyChartV1` verbatim on BOTH `Ω'` and `Ω'bar`;
3. Literal self-conjugate equality `TOp_bar = TOp ∧ ZOp_bar = ZOp` whenever
   `chartSwapBar = chartSwap ∧ R_bar = R ∧ J_aff_bar = J_aff ∧ JOp_bar = JOp`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b2b: deterministic construction of `(TOp, TOp_bar, ZOp, ZOp_bar)` on any paired
symmetric operator refinement with Clauses (2)–(3) of `IsRootedOpRealFamilyChartV1Projective`, 1-parameter
`f4ParamJet N`, and literal self-conjugate equality. -/
def T_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω' : Set (H1PassiveParameterV1 k)) (n : ℕ)
    (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
    (U_ov U_ov_bar : Fin n → Fin n → Set F1PhasePt)
    (JOp JOpInv JOp_bar JOpInv_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym),
    let Ω'bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω'
    let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
      fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
    let Rbar_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
      fun pbar => conjOpTuple (R (h4ConjParamV1 pbar))
    let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
      fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
    let J_rev_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
      fun pbar => conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))
    let ψ_sq : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
      fun j p P => JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))
    let ψ_sq_bar : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
      fun j pbar P => JOp_bar pbar (chartSwap j) (f1ZConj (JOp (h4ConjParamV1 pbar) j (f1ZConj P)))
    IsOpen Ω' → Ω' ⊆ F.param → Ω'bar ⊆ F.param →
    (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
    (∀ p ∈ Ω',
      let pbar := h4ConjParamV1 p
      let O_p := O p.1 p.2
      let Λ_p := L p.1 p.2
      IsIndependentOperatorObjectV2 Λ_p (R p) ∧
      IsIndependentOperatorObjectV2 Λ_p (Rbar p) ∧
      IsOpFiniteRefinementV2 O_p (R p) ref ∧
      IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
      (∀ x y, (R p).phiOp x y = O_p.phiOp (ref x) (ref y)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
      (∀ i : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
      (∀ j : Fin n, opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j = (R p).UOp j)) →
    (∀ pbar ∈ Ω'bar,
      let p := h4ConjParamV1 pbar
      let O_pbar := O pbar.1 pbar.2
      let Λ_pbar := L pbar.1 pbar.2
      IsIndependentOperatorObjectV2 Λ_pbar (R_bar pbar) ∧
      IsIndependentOperatorObjectV2 Λ_pbar (Rbar_bar pbar) ∧
      IsOpFiniteRefinementV2 O_pbar (R_bar pbar) refBar ∧
      IsOpFiniteRefinementV2 (O p.1 p.2) (R p) ref ∧
      (∀ x y, (R_bar pbar).phiOp x y = O_pbar.phiOp (refBar x) (refBar y)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (Rbar_bar pbar)) (opToCalibratedAffine (R_bar pbar)) (J_rev_bar pbar) ∧
      (∀ i : Fin n, opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) = (R_bar pbar).UOp (chartSwapBar i)) ∧
      (∀ j : Fin n, opPairedRealDsqV1 (R_bar pbar) (R p) (J_aff_bar pbar) (J_aff p) chartSwap j = (R_bar pbar).UOp j)) →
    (∀ i : Fin n, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
      ∀ p ∈ Ω', U_tgt i ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) →
    (∀ j : Fin n, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧
      U_sq j ⊆ U_tgt (chartSwapBar j) ∧
      ∀ p ∈ Ω',
        U_sq j ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p))
          (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j ∧
        Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j)
          (U_sq j) (f1ConjPhaseSet (U_tgt_bar j))) →
    (∀ i₁ i₂ : Fin n, IsOpen (U_ov i₁ i₂) ∧ f1IsConic (U_ov i₁ i₂) ∧ U_ov i₁ i₂ ⊆ f1ConicSector ∧
      U_ov i₁ i₂ ⊆ U_tgt i₁ ∧
      (∀ p ∈ Ω', U_ov i₁ i₂ ⊆ opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂) ∧
        Set.MapsTo (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
          ((R p).cY (chartSwap i₁) (chartSwap i₂))) (U_ov i₁ i₂) (U_tgt i₂) ∧
        Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁))
          (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar (chartSwap i₁))) ∧
        Set.MapsTo (fun q => opCompPhaseMap (Rbar p) (J_rev p) i₂ (chartSwap i₂)
          (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
            ((R p).cY (chartSwap i₁) (chartSwap i₂)) q))
          (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar (chartSwap i₂)))) ∧
      ((U_ov i₁ i₂).Nonempty → ∃ b_R b_L : β,
        (F.base.opParent b_R).i = ref (chartSwap i₁) ∧ (F.base.opParent b_R).j = ref (chartSwap i₂) ∧
        Ω' ⊆ (F.base.opParent b_R).param ∧ U_ov i₁ i₂ ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = refBar i₁ ∧ (F.base.opParent b_L).j = refBar i₂ ∧
        Ω'bar ⊆ (F.base.opParent b_L).param ∧
        ∀ p ∈ Ω', Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁))
          (U_ov i₁ i₂) (f1ConjPhaseSet (F.base.opParent b_L).U_i))) →
    (∀ i : Fin n, IsOpen (U_tgt_bar i) ∧ f1IsConic (U_tgt_bar i) ∧ U_tgt_bar i ⊆ f1ConicSector ∧
      ∀ pbar ∈ Ω'bar, U_tgt_bar i ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) →
    (∀ j : Fin n, IsOpen (U_sq_bar j) ∧ f1IsConic (U_sq_bar j) ∧ U_sq_bar j ⊆ f1ConicSector ∧
      U_sq_bar j ⊆ U_tgt_bar (chartSwap j) ∧
      ∀ pbar ∈ Ω'bar,
        U_sq_bar j ⊆ opPairedRealDsqV1 (R_bar pbar) (R (h4ConjParamV1 pbar))
          (J_aff_bar pbar) (J_aff (h4ConjParamV1 pbar)) chartSwap j ∧
        Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) (chartSwap j) j)
          (U_sq_bar j) (f1ConjPhaseSet (U_tgt j))) →
    (∀ i₁ i₂ : Fin n, IsOpen (U_ov_bar i₁ i₂) ∧ f1IsConic (U_ov_bar i₁ i₂) ∧ U_ov_bar i₁ i₂ ⊆ f1ConicSector ∧
      U_ov_bar i₁ i₂ ⊆ U_tgt_bar i₁ ∧
      (∀ pbar ∈ Ω'bar,
        U_ov_bar i₁ i₂ ⊆ opCompDov (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₁ i₂ (chartSwapBar i₁) (chartSwapBar i₂) ∧
        Set.MapsTo (f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
          ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂))) (U_ov_bar i₁ i₂) (U_tgt_bar i₂) ∧
        Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₁ (chartSwapBar i₁))
          (U_ov_bar i₁ i₂) (f1ConjPhaseSet (U_tgt (chartSwapBar i₁))) ∧
        Set.MapsTo (fun q => opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₂ (chartSwapBar i₂)
          (f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
            ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂)) q))
          (U_ov_bar i₁ i₂) (f1ConjPhaseSet (U_tgt (chartSwapBar i₂)))) ∧
      ((U_ov_bar i₁ i₂).Nonempty → ∃ b_R b_L : β,
        (F.base.opParent b_R).i = refBar (chartSwapBar i₁) ∧ (F.base.opParent b_R).j = refBar (chartSwapBar i₂) ∧
        Ω'bar ⊆ (F.base.opParent b_R).param ∧ U_ov_bar i₁ i₂ ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = ref i₁ ∧ (F.base.opParent b_L).j = ref i₂ ∧
        Ω' ⊆ (F.base.opParent b_L).param ∧
        ∀ pbar ∈ Ω'bar, Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₁ (chartSwapBar i₁))
          (U_ov_bar i₁ i₂) (f1ConjPhaseSet (F.base.opParent b_L).U_i))) →
    (∀ i : Fin n,
      let Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p => opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)
      let ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p q =>
          let r := opCompPhaseMap (Rbar_bar (h4ConjParamV1 p)) (J_rev_bar (h4ConjParamV1 p))
            (chartSwap i) i (conjVec q.1, conjVec q.2)
          (conjVec r.1, conjVec r.2)
      (∀ p ∈ Ω',
        f1IsSheafLocalOpMap ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) (JOp p i) (Φ p) ∧
        f1IsSheafLocalOpMap (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ((Rbar p).UOp i) (JOpInv p i) (ΦInv p) ∧
        Set.MapsTo (Φ p) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ((Rbar p).UOp i) ∧
        Set.MapsTo (ΦInv p) ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
        (∀ q ∈ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i), ΦInv p (Φ p q) = q) ∧
        (∀ w ∈ (Rbar p).UOp i, Φ p (ΦInv p w) = w) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar p).UOp i →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
          V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv p) V_rev V_tgt → Set.MapsTo (Φ p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp p i (JOpInv p i P)) P)) ∧
      (∀ c : Fin 3,
        f4FamilyIsAnalytic 0 Ω' (U_tgt i) (fun p => JOp p i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 Ω' (U_tgt i) (fun p => JOp p i (f1ZCoordP c))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' →
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (Rbar p).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
        (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
        IsOpen V_rev → f1IsConic V_rev → (∀ p ∈ Ω'', V_rev ⊆ (Rbar p).UOp i) →
        (∀ p ∈ Ω'', Set.MapsTo (ΦInv p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun p => JOpInv p i (P p)))) →
    (∀ i : Fin n,
      let Φ_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun pbar => opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)
      let ΦInv_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun pbar q =>
          let r := opCompPhaseMap (Rbar (h4ConjParamV1 pbar)) (J_rev (h4ConjParamV1 pbar))
            (chartSwapBar i) i (conjVec q.1, conjVec q.2)
          (conjVec r.1, conjVec r.2)
      (∀ pbar ∈ Ω'bar,
        f1IsSheafLocalOpMap ((Rbar_bar pbar).UOp i)
          (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
          (JOp_bar pbar i) (Φ_bar pbar) ∧
        f1IsSheafLocalOpMap
          (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
          ((Rbar_bar pbar).UOp i) (JOpInv_bar pbar i) (ΦInv_bar pbar) ∧
        Set.MapsTo (Φ_bar pbar)
          (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
          ((Rbar_bar pbar).UOp i) ∧
        Set.MapsTo (ΦInv_bar pbar) ((Rbar_bar pbar).UOp i)
          (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) ∧
        (∀ q ∈ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i),
          ΦInv_bar pbar (Φ_bar pbar q) = q) ∧
        (∀ w ∈ (Rbar_bar pbar).UOp i, Φ_bar pbar (ΦInv_bar pbar w) = w) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt →
          V_tgt ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar_bar pbar).UOp i →
          IsOpen V_inv → f1IsConic V_inv →
          V_inv ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) →
          V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_bar pbar) V_rev V_tgt → Set.MapsTo (Φ_bar pbar) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp_bar pbar i (JOpInv_bar pbar i P)) P)) ∧
      (∀ c : Fin 3,
        f4FamilyIsAnalytic 0 Ω'bar (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 Ω'bar (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordP c))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω'bar →
        IsOpen V_src → f1IsConic V_src → (∀ pbar ∈ Ω'', V_src ⊆ (Rbar_bar pbar).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_bar i →
        (∀ pbar ∈ Ω'', Set.MapsTo (Φ_bar pbar) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => JOp_bar pbar i (P pbar))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω'bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_bar i →
        IsOpen V_rev → f1IsConic V_rev → (∀ pbar ∈ Ω'', V_rev ⊆ (Rbar_bar pbar).UOp i) →
        (∀ pbar ∈ Ω'', Set.MapsTo (ΦInv_bar pbar) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun pbar => JOpInv_bar pbar i (P pbar)))) →
    ∃ (TOp TOp_bar : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym),
      -- (0) Literal self-conjugate equality
      (chartSwapBar = chartSwap → R_bar = R → J_aff_bar = J_aff → JOp_bar = JOp →
        TOp_bar = TOp ∧ ZOp_bar = ZOp) ∧
      -- (1a) Joint holomorphy & 1-parameter `f4ParamJet N` on `Ω'`
      (∀ j : Fin n,
        (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω' (U_sq j) (fun p => f4CoordDiff (ψ_sq j) p c)) ∧
        f4FamilyIsAnalytic 0 Ω' (U_sq j) (fun p => ZOp p j) ∧
        f4FamilyIsAnalytic 0 Ω' (U_sq j) (fun p => f1ZAdjoint 0 (ZOp p j)) ∧
        (∀ p ∈ Ω', f1ZEqOn (U_sq j) (ZOp p j) (f1EulerInnerUnit (f4CoordDiff (ψ_sq j) p))) ∧
        (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → H1PassiveParameterV1 k),
          0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
          (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω') →
          f1JetEqOn N (U_sq j)
            (f4ParamJet N a0 (fun a => ZOp (γ a) j))
            (f4JetEulerInnerUnit N (fun c => f4ParamJet N a0 (fun a => f4CoordDiff (ψ_sq j) (γ a) c))))) ∧
      (∀ i₁ i₂ : Fin n,
        f4FamilyIsAnalytic 0 Ω' (U_ov i₁ i₂) (fun p => TOp p i₁ i₂) ∧
        f4FamilyIsAnalytic 0 Ω' (U_ov i₁ i₂) (fun p => f1ZAdjoint 0 (TOp p i₁ i₂))) ∧
      -- (1b) Joint holomorphy & 1-parameter `f4ParamJet N` on `Ω'bar`
      (∀ j : Fin n,
        (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω'bar (U_sq_bar j) (fun pbar => f4CoordDiff (ψ_sq_bar j) pbar c)) ∧
        f4FamilyIsAnalytic 0 Ω'bar (U_sq_bar j) (fun pbar => ZOp_bar pbar j) ∧
        f4FamilyIsAnalytic 0 Ω'bar (U_sq_bar j) (fun pbar => f1ZAdjoint 0 (ZOp_bar pbar j)) ∧
        (∀ pbar ∈ Ω'bar, f1ZEqOn (U_sq_bar j) (ZOp_bar pbar j) (f1EulerInnerUnit (f4CoordDiff (ψ_sq_bar j) pbar))) ∧
        (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → H1PassiveParameterV1 k),
          0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
          (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω'bar) →
          f1JetEqOn N (U_sq_bar j)
            (f4ParamJet N a0 (fun a => ZOp_bar (γ a) j))
            (f4JetEulerInnerUnit N (fun c => f4ParamJet N a0 (fun a => f4CoordDiff (ψ_sq_bar j) (γ a) c))))) ∧
      (∀ i₁ i₂ : Fin n,
        f4FamilyIsAnalytic 0 Ω'bar (U_ov_bar i₁ i₂) (fun pbar => TOp_bar pbar i₁ i₂) ∧
        f4FamilyIsAnalytic 0 Ω'bar (U_ov_bar i₁ i₂) (fun pbar => f1ZAdjoint 0 (TOp_bar pbar i₁ i₂))) ∧
      -- (2a) Clause (3) of `IsRootedOpRealFamilyChartV1Projective` verbatim on `Ω'`
      (∀ p ∈ Ω',
        let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
        let Dsq : Fin n → Set F1PhasePt :=
          fun j => opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
        (∀ i : Fin n,
          f1IsSheafLocalOpMap ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i))
            (JOp p i) (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) ∧
          f1ZEqOn (Dsq (chartSwap i)) (JOp p i (f1ZConj (ZOp_bar pbar i))) (ZOp p (chartSwap i))) ∧
        (∀ j : Fin n,
          g5IsNormalizedUnitary (Dsq j) (ZOp p j) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (R p).UOp j →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq j → V_tgt ⊆ V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (ψ_sq j p P) (g5Ad (ZOp p j) m P)) ∧
        (∀ i₁ i₂ : Fin n,
          let Dov : Set F1PhasePt :=
            opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂)
          g5IsNormalizedUnitary Dov (TOp p i₁ i₂) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar p).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap (Rbar p) (J_rev p) i₂ (chartSwap i₂)
                (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
                  ((R p).cY (chartSwap i₁) (chartSwap i₂)) q)) V_tgt V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (JOp p i₁ ((Rbar p).phiOp i₁ i₂ P))
                (g5Ad (TOp p i₁ i₂) m ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (JOp p i₂ P)))) ∧
        (∀ i₁ i₂ i₃ : Fin n,
          let D3 : Set F1PhasePt :=
            opCompD3 (Rbar p) (R p) (J_rev p) i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)
          f1ZEqOn D3
            (f1ZProd 0 0
              (f1ZProd 0 0 (TOp p i₁ i₂) ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (TOp p i₂ i₃)))
              ((R p).COp (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)))
            (f1ZProd 0 0 (JOp p i₁ ((Rbar p).COp i₁ i₂ i₃)) (TOp p i₁ i₃)))) ∧
      -- (2b) Clause (3) of `IsRootedOpRealFamilyChartV1Projective` verbatim on `Ω'bar`
      (∀ pbar ∈ Ω'bar,
        let p : H1PassiveParameterV1 k := h4ConjParamV1 pbar
        let Dsq_bar : Fin n → Set F1PhasePt :=
          fun j => opPairedRealDsqV1 (R_bar pbar) (R p) (J_aff_bar pbar) (J_aff p) chartSwap j
        (∀ i : Fin n,
          f1IsSheafLocalOpMap ((Rbar_bar pbar).UOp i)
            (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
            (JOp_bar pbar i) (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) ∧
          f1ZEqOn (Dsq_bar (chartSwapBar i))
            (JOp_bar pbar i (f1ZConj (ZOp p i))) (ZOp_bar pbar (chartSwapBar i))) ∧
        (∀ j : Fin n,
          g5IsNormalizedUnitary (Dsq_bar j) (ZOp_bar pbar j) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (R_bar pbar).UOp j →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq_bar j → V_tgt ⊆ V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (ψ_sq_bar j pbar P) (g5Ad (ZOp_bar pbar j) m P)) ∧
        (∀ i₁ i₂ : Fin n,
          let Dov_bar : Set F1PhasePt :=
            opCompDov (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₁ i₂ (chartSwapBar i₁) (chartSwapBar i₂)
          g5IsNormalizedUnitary Dov_bar (TOp_bar pbar i₁ i₂) ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar_bar pbar).UOp i₂ →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov_bar →
            Set.MapsTo (fun q : F1PhasePt =>
              opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₂ (chartSwapBar i₂)
                (f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
                  ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂)) q)) V_tgt V_src →
            ∀ m P, f1ZIsAnalytic m V_src P →
              f1ZEqOn V_tgt (JOp_bar pbar i₁ ((Rbar_bar pbar).phiOp i₁ i₂ P))
                (g5Ad (TOp_bar pbar i₁ i₂) m ((R_bar pbar).phiOp (chartSwapBar i₁) (chartSwapBar i₂) (JOp_bar pbar i₂ P)))) ∧
        (∀ i₁ i₂ i₃ : Fin n,
          let D3_bar : Set F1PhasePt :=
            opCompD3 (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₁ i₂ i₃
              (chartSwapBar i₁) (chartSwapBar i₂) (chartSwapBar i₃)
          f1ZEqOn D3_bar
            (f1ZProd 0 0
              (f1ZProd 0 0 (TOp_bar pbar i₁ i₂) ((R_bar pbar).phiOp (chartSwapBar i₁) (chartSwapBar i₂) (TOp_bar pbar i₂ i₃)))
              ((R_bar pbar).COp (chartSwapBar i₁) (chartSwapBar i₂) (chartSwapBar i₃)))
            (f1ZProd 0 0 (JOp_bar pbar i₁ ((Rbar_bar pbar).COp i₁ i₂ i₃)) (TOp_bar pbar i₁ i₃))))

end ProjectiveTwistorEinsteinGerms.Cards

end
