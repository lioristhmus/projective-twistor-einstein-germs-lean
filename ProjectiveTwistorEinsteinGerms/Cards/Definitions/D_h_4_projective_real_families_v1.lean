module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_independent_fine_real_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_family_with_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_real_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_fine_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_prescribed_fine_real_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_whole_incidence_moving_v1

/-! Family predicates on actual projective intersections. The fields and
quantifier order are carried over without adding generation assumptions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section

-- Source declarations from D_h_4c2d_lorentz_real_family_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def IsPairedLorentzCompatibleOpFamilyV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k)) : Prop :=
  IsCompact K_sym ∧ K_sym.Nonempty ∧
  K_sym ⊆ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ∧
  (∀ p ∈ K_sym, h4ConjParamV1 p ∈ K_sym) ∧
  IsOpen Ω₀ ∧ K_sym ⊆ Ω₀ ∧ Ω₀ ⊆ F.param ∧
  (∀ p ∈ Ω₀, h4ConjParamV1 p ∈ Ω₀) ∧
  (∀ p ∈ Ω₀,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    L pbar.1 pbar.2 = star (L p.1 p.2) ∧
    ∀ g gbar : MetricField,
      CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
      CalibratedAffineRecovers (opToCalibratedAffine (O pbar.1 pbar.2)) gbar →
      ∀ r : ℕ,
        germPlusRecord (L pbar.1 pbar.2) gbar r =
          recordConjPlus r (germMinusRecord (L p.1 p.2) g r) ∧
        germMinusRecord (L pbar.1 pbar.2) gbar r =
          recordConjMinus r (germPlusRecord (L p.1 p.2) g r))

def IsRealSliceLorentzCompatibleOpFamilyV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (realBase realRetained : Set (Fin k → ℝ)) : Prop :=
  IsOpen realBase ∧ IsCompact realRetained ∧ realRetained.Nonempty ∧
  realRetained ⊆ realBase ∧
  ofRealVec '' realBase ⊆ a.base ∧
  ofRealVec '' realRetained ⊆ a.retained ∧
  IsRealCompatibleDiagram a Tin realBase D ∧
  ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
    let p : H1PassiveParameterV1 k := h4OfRealParamV1 (s, t)
    p ∈ F.param →
    ∀ g : MetricField,
      CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
      IsLorentzRealRecordPair (L p.1 p.2)
        (germPlusRecord (L p.1 p.2) g) (germMinusRecord (L p.1 p.2) g)

def IsRootedOpRealFamilyChartV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
    (h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
    (U_ov : Fin n → Fin n → Set F1PhasePt)
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (V_mod V_mod_bar V_mid V_mid_bar V_sq : Fin n → Set H3ModQ)
    (q0 : Fin n → ℂ × ℂ) (rZ rTh : ℝ)
    (phi_st : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
    (straight : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (iso isoInv isoInv_bar τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec) :
    Prop :=
  let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
    fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
  let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
    fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
  let ψ_sq : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
    fun j p P => JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))
  
  IsOpen Ω_m ∧ Ω_m ⊆ F.param ∧ (∀ p ∈ Ω_m, h4ConjParamV1 p ∈ F.param) ∧
  (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) ∧
  IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar ∧
  0 < rZ ∧ 0 < rTh ∧
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let O_p : IndependentOperatorTuple ι := O p.1 p.2
    let Λ_p : ℂ := L p.1 p.2
    IsIndependentOperatorObjectV2 Λ_p (R p) ∧
    IsIndependentOperatorObjectV2 Λ_p (Rbar p) ∧
    IsOpFiniteRefinementV2 O_p (R p) ref ∧
    IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
    (h_to p).base = id ∧ (h_from p).base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O_p) (opToCalibratedAffine (R p)) (h_to p) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine O_p) (h_from p) ∧
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p)
      (h4CompAffHom (opToCalibratedAffine (R p)) (h_to p) (h_from p))
      (idCalibratedAffineHom (opToCalibratedAffine O_p)) ∧
    CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (R p))
      (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (h_to p))
      (idCalibratedAffineHom (opToCalibratedAffine (R p))) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
    (J_rev p).base 0 = 0 ∧
    (fun x : MPt => (J_rev p).base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
    (fun x : MPt => (J_aff p).base ((J_rev p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
    CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p))
      (J_aff p)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2)))
        (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (J_aff_orig p))
        (conjCalibratedAffineHom (h_to_bar pbar)))) ∧
  
  (∀ i : Fin n, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
    ∀ p ∈ Ω_m, U_tgt i ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
  (∀ j : Fin n, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧
    U_sq j ⊆ U_tgt (chartSwapBar j) ∧
    ∀ p ∈ Ω_m,
      U_sq j ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p))
        (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j) ∧
  (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∃ j : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      let q : F1PhasePt := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t
      q ∈ U_sq j ∧ q ∈ U_tgt (chartSwapBar j) ∧
      opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j q ∈
        f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j)) ∧
  (∀ i₁ i₂ : Fin n, IsOpen (U_ov i₁ i₂) ∧ f1IsConic (U_ov i₁ i₂) ∧ U_ov i₁ i₂ ⊆ f1ConicSector ∧
    ∀ p ∈ Ω_m, U_ov i₁ i₂ ⊆ opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂)) ∧
  (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∀ i₁ i₂ : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁) →
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₂) →
      let q : F1PhasePt :=
        f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁)) t
      q ∈ U_sq (chartSwap i₁) →
      f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
        ((R p).cY (chartSwap i₁) (chartSwap i₂)) q ∈ U_sq (chartSwap i₂) →
      q ∈ U_ov i₁ i₂) ∧
  
  (∀ i : Fin n,
    (∀ c : Fin 3,
      f4FamilyIsAnalytic 0 Ω_m (U_tgt i) (fun p : H1PassiveParameterV1 k => JOp p i (f1ZCoordY c)) ∧
      f4FamilyIsAnalytic 1 Ω_m (U_tgt i) (fun p : H1PassiveParameterV1 k => JOp p i (f1ZCoordP c))) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_m, V_src ⊆ (Rbar p).UOp i) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
      (∀ p ∈ Ω_m, Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω_m V_src P →
      f4FamilyIsAnalytic m Ω_m V_tgt (fun p : H1PassiveParameterV1 k => JOp p i (P p)))) ∧
  (∀ j : Fin n,
    (∀ c : Fin 3,
      f4FamilyIsAnalytic 0 Ω_m (U_sq j) (fun p : H1PassiveParameterV1 k => f4CoordDiff (ψ_sq j) p c)) ∧
    f4FamilyIsAnalytic 0 Ω_m (U_sq j) (fun p : H1PassiveParameterV1 k => ZOp p j) ∧
    f4FamilyIsAnalytic 0 Ω_m (U_sq j) (fun p : H1PassiveParameterV1 k => f1ZAdjoint 0 (ZOp p j)) ∧
    (∀ p ∈ Ω_m, f1ZEqOn (U_sq j) (ZOp p j) (f1EulerInnerUnit (f4CoordDiff (ψ_sq j) p)))) ∧
  (∀ i₁ i₂ : Fin n,
    f4FamilyIsAnalytic 0 Ω_m (U_ov i₁ i₂) (fun p : H1PassiveParameterV1 k => TOp p i₁ i₂) ∧
    f4FamilyIsAnalytic 0 Ω_m (U_ov i₁ i₂)
      (fun p : H1PassiveParameterV1 k => f1ZAdjoint 0 (TOp p i₁ i₂))) ∧
  
  (∀ p ∈ Ω_m,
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
  
  (∀ j : Fin n,
    IsOpen (V_mod j) ∧ IsPreconnected (V_mod j) ∧
    IsOpen (V_mid j) ∧ V_mid j ⊆ V_mod j ∧
    IsOpen (V_sq j) ∧ V_sq j ⊆ V_mid j ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 j x.2)
      (Ω_m ×ˢ h3Tube (V_mod j) rZ rTh) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_m, V_src ⊆ (R p).UOp j) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (V_mod j) rZ rTh →
      (∀ p ∈ Ω_m, Set.MapsTo (phi_st p j) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω_m V_src P →
      f4FamilyIsAnalytic m Ω_m V_tgt (fun p : H1PassiveParameterV1 k => straight p j (P p))) ∧
    (∀ p ∈ Ω_m,
      H1ChosenStraighteningV1 (R p) 0 j (q0 j) (V_mod j) rZ rTh
        (phi_st p j) (straight p j) (iso p j) (isoInv p j) ∧
      h1SymbolCone (V_sq j) ⊆
        opPairedRealDmodSqV1 (R p) (R_bar (h4ConjParamV1 p))
          (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j) ∧
    (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
      h4JointModuleFamilyV1 Ω_m (V_mod j) d w →
      h4JointModuleFamilyV1 Ω_m (V_sq j) d
        (fun p : H1PassiveParameterV1 k =>
          τ_J p (chartSwapBar j) (opModSecConj (τ_J_bar (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
      h4JointModuleFamilyV1 Ω_m (V_sq j) d
        (fun p : H1PassiveParameterV1 k => opStdModAct 0 d (straight p j (ZOp p j)) (w p)) ∧
      ∀ p ∈ Ω_m,
        opModEqOn (h1SymbolCone (V_sq j))
          (τ_J p (chartSwapBar j) (opModSecConj (τ_J_bar (h4ConjParamV1 p) j (opModSecConj (w p)))))
          (opStdModAct 0 d (straight p j (ZOp p j)) (w p)))) ∧
  
  (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ),
    P1P1Same ab1 ab2 z ((R p).modPatch j).1 ((R p).modPatch j).2 (q 0, q 1) ∧ q ∈ V_sq j) ∧
  
  (∀ i : Fin n,
    (∀ p ∈ Ω_m,
      (∀ (d : ℤ) (v : OpModSec),
        opModIsAnalytic d
          (h1SymbolCone {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mod_bar i}) v →
        opModEqOn (h1SymbolCone (V_mid (chartSwap i)))
          (iso p (chartSwap i)
            (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) i (opModSecConj v)))))
          (τ_J p i v)) ∧
      (∀ (d : ℤ) (v : OpModSec),
        opModIsAnalytic d
          (h1SymbolCone {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mid_bar i}) v →
        opModEqOn (h1SymbolCone (V_sq (chartSwap i)))
          (iso p (chartSwap i)
            (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) i (opModSecConj v)))))
          (τ_J p i v))) ∧
    (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
      h4JointModuleFamilyV1 Ω_m
        {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mod_bar i} d w →
      h4JointModuleFamilyV1 Ω_m (V_mid (chartSwap i)) d
        (fun p : H1PassiveParameterV1 k => τ_J p i (w p))) ∧
    (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
      h4JointModuleFamilyV1 Ω_m
        {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mid_bar i} d w →
      h4JointModuleFamilyV1 Ω_m (V_sq (chartSwap i)) d
        (fun p : H1PassiveParameterV1 k => τ_J p i (w p)))) ∧
  
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let DmodSq : Fin n → Set ((ℂ × ℂ) × ℂ) :=
      fun j => opPairedRealDmodSqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
    (∀ i : Fin n,
      (∀ W_src W_tgt, OpCompModPair (Rbar p) (R p) (J_rev p) i (chartSwap i) W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod p i m1) (jMod p i m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (jMod p i (opModAdd m1 m2)) (opModAdd (jMod p i m1) (jMod p i m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod p i (opModSmul c v)) (opModSmul c (jMod p i v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod p i v))) ∧
      (∀ U_src U_tgt W_src W_tgt,
        OpCompModPair (Rbar p) (R p) (J_rev p) i (chartSwap i) W_src W_tgt →
        OpModDomLiftsInto (Rbar p) 0 i U_src W_src →
        OpModDomLiftsInto (R p) 0 (chartSwap i) U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
        Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod p i ((Rbar p).modAct 0 i P v))
            ((R p).modAct 0 (chartSwap i) (JOp p i P) (jMod p i v)))) ∧
    (∀ j : Fin n,
      ∀ W_sq,
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ DmodSq j →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod p (chartSwapBar j) (opModSecConj (jMod_bar pbar j (opModSecConj v))))
            ((R p).modAct 0 j (ZOp p j) v)) ∧
    (∀ i₁ i₂ W_src W_ov,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 (Rbar p) (R p) (J_rev p) i₂ (chartSwap i₂) ∩
        opModDomOv (Rbar p) 0 i₂ i₁ →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
      (∀ pt' ∈ W_ov,
        ∀ q1 : ℂ × ℂ,
          AtlasMapsTo (Rbar p).OY (Rbar p).phiY (R p).OY (R p).phiY (J_rev p).Vsrc (J_rev p).f
            ((Rbar p).Q 0 ((Rbar p).modPatch i₁).1 ((Rbar p).modPatch i₁).2 q1)
            ((R p).Q 0 ((R p).modPatch (chartSwap i₁)).1 ((R p).modPatch (chartSwap i₁)).2 pt'.1) →
          (p1p1Coord ((Rbar p).modPatch i₁) ((Rbar p).modPatch i₂) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (jMod p i₁ ((Rbar p).tauMod 0 i₁ i₂ v))
          ((R p).modAct 0 (chartSwap i₁) (TOp p i₁ i₂)
            ((R p).tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod p i₂ v))))) ∧
  
  
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let keepP : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
    let keepPBar : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple (R_bar pbar)).modDom 0 c
    ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
      (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
      (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
      letI := fγ
      letI := fγBar
      ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
          (fun _ : MPt => (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))).base 0) keepP)
        (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
          (fun _ : MPt => conjOpTuple (R_bar (h4ConjParamV1 p)))
          (fun _ : MPt => (0 : MPt)) keepPBar)
        (old_p : γ → α) (oldBar_p : γBar → α),
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
        h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
        (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧
          (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
        (∀ (c : γ) (s : MPt) (q : H3ModQ),
          (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
        (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
          (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
          (0 : MPt) ∈ Cbar_p.X c ∧
          Cbar_p.V c ⊆
            {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
        (∀ (c : γBar) (q : H3ModQ),
          (Cbar_p.line c).frame.line (0, q) 1 =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line
              (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (c : γBar) (s : MPt) (v : OpModSec),
          Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
        (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
          (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
          (v : H1RootGermRepV1 (conjOpTuple (R_bar pbar)) 0 (Cbar_p.index c) pt),
          v.W ⊆ h1SymbolCone (Cbar_p.V c) →
          h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line
              (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
              opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
                (conjAngular pt.1) (star pt.2))) ∧
        (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          C_p.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (comp p).affHom = J_rev p ∧ (comp p).spin = 1 ∧
        (∀ i : Fin n, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i) ∧
        (∀ i₁ i₂ : Fin n, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂) ∧
        (∀ h_eq : (comp p).affHom.base 0 = (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))).base 0,
          let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (comp p).affHom.base 0) keepP :=
            Eq.rec (motive := fun (x0 : MPt) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => x0) keepP)
              C_p h_eq.symm
          IsRootedOpPhysicalComparisonV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) 1
            (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp p) Cbar_p C_comp) ∧
        (h4ConjParamV1 p = p →
         ∀ (h_R : R_bar (h4ConjParamV1 p) = R p)
           (h_J : J_aff_bar (h4ConjParamV1 p) = J_aff p),
          chartSwapBar = chartSwap →
          JOp_bar p = JOp p → ZOp_bar p = ZOp p → jMod_bar p = jMod p →
          let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
              (fun _ : MPt => conjOpTuple (R p)) (fun _ : MPt => (0 : MPt))
              (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R p)).modDom 0 c) :=
            Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
                (fun _ : MPt => (0 : MPt))
                (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
              Cbar_p h_R
          let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (conjCalibratedAffineHom (J_aff p)).base 0) keepP :=
            Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP)
              C_p h_J
          IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (jMod p)
            Cbar_r C_r ∧
          ∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p)
              (fun i v => opModSmul s (jMod p i v)) Cbar_r C_r))

def IsRealSliceDiagramAndRealAnalyticCompatV1Projective {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ)
    (realBase realRetained : Set (Fin k → ℝ)) (Rrad : ℝ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k))
    (n : ℕ) (chartSwap : Fin M → Fin n → Fin n)
    (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
    (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
    (V_mod V_sq : Fin M → Fin n → Set H3ModQ)
    (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
    (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (ρ_N r_N K_N Tm_N : ℝ)
    (gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let realΩ : Fin M → Set ((Fin k → ℝ) × ℝ) := fun m => h4OfRealParamV1 ⁻¹' Ω m
  let realΩ_cov : Set ((Fin k → ℝ) × ℝ) := ⋃ m : Fin M, realΩ m
  let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
    fun s t => restrictToRealMetric (fun x : Point => gN (h4OfRealParamV1 (s, t), x))
  IsOpen realΩ_cov ∧
  realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realΩ_cov ∧
  (∀ m : Fin M, IsOpen (realΩ m)) ∧
  
  (∀ (m : Fin M),
    let m' : Fin M := paramSwap m
    ∀ j : Fin n,
      (∀ d : ℤ,
        AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
          ZOp m (h4OfRealParamV1 z.1) j d z.2.1 z.2.2) (realΩ m ×ˢ U_sq m j) ∧
        (∀ c : Fin 3,
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
            JOp m (h4OfRealParamV1 z.1) j (f1ZCoordY c) d z.2.1 z.2.2) (realΩ m ×ˢ U_tgt m j) ∧
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
            JOp m (h4OfRealParamV1 z.1) j (f1ZCoordP c) d z.2.1 z.2.2) (realΩ m ×ˢ U_tgt m j)) ∧
        (∀ r : Fin n,
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
            TOp m (h4OfRealParamV1 z.1) j r d z.2.1 z.2.2) (realΩ m ×ˢ U_ov m j r))) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
        h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
        ∀ r : ℕ,
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × H3ModPt =>
            opModToH3Form d (τ_J m (h4OfRealParamV1 z.1) (chartSwap m' j)
              (opModSecConj (τ_J m' (h4OfRealParamV1 z.1) j (opModSecConj (w (h4OfRealParamV1 z.1))))))
              r z.2.1 z.2.2)
            (realΩ m ×ˢ h3ConeDom (V_sq m j)) ∧
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × H3ModPt =>
            opModToH3Form d (opStdModAct 0 d (straight m (h4OfRealParamV1 z.1) j
              (ZOp m (h4OfRealParamV1 z.1) j)) (w (h4OfRealParamV1 z.1))) r z.2.1 z.2.2)
            (realΩ m ×ˢ h3ConeDom (V_sq m j)))) ∧
  
  ∃ (realU : Set ((Fin k → ℝ) × ℝ)) (rReal uReal MReal : ℝ),
    IsOpen realU ∧
    realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realU ∧
    realU ⊆ realΩ_cov ∧
    (∀ st ∈ realU, st.1 ∈ realBase) ∧
    0 < rReal ∧ rReal ≤ ρ_N ∧ rReal ≤ r_N ∧ 0 < uReal ∧ 0 ≤ MReal ∧
    (∀ u ∈ Metric.ball (0 : RealPoint) rReal,
      PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) ρ_N) ∧
    (∀ a b : Fin 4,
      AnalyticOnNhd ℝ (fun v : ((Fin k → ℝ) × ℝ) × RealPoint => gR v.1.1 v.1.2 v.2 a b)
        (realU ×ˢ Metric.ball (0 : RealPoint) rReal)) ∧
    (∀ st ∈ realU,
      let p : H1PassiveParameterV1 k := h4OfRealParamV1 st
      IsLorentzRealGerm (fun x : Point => gN (p, x)) ∧
      IsMarkedRealLorentzEinsteinGerm (L p.1 p.2).re (gR st.1 st.2) ∧
      IsComplexificationOf (fun x : Point => gN (p, x)) (gR st.1 st.2)) ∧
    
    (∀ e : E,
      D.mapBound e ≤ MReal ∧
      AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
          realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
        (realU ×ˢ realSliceSet (D.parent (D.src e))) ∧
      AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
          realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
        (realU ×ˢ realSliceSet (D.parent (D.tgt e))) ∧
      ∀ st ∈ realU,
        (∀ x ∈ realSliceSet (D.core (D.src e)),
          realStepEval D st.1 st.2 (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) ∧
          realStepEval D st.1 st.2 (.bwd e) (realStepEval D st.1 st.2 (.fwd e) x) = x) ∧
        (∀ y ∈ realSliceSet (D.core (D.tgt e)),
          realStepEval D st.1 st.2 (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) ∧
          realStepEval D st.1 st.2 (.fwd e) (realStepEval D st.1 st.2 (.bwd e) y) = y)) ∧
    (∀ u : U, uReal ≤ D.unitLower u ∧ D.unitUpper u ≤ MReal) ∧
    (∀ c : C,
      rReal ≤ D.compBuf c ∧
      AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
          realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
        (realU ×ˢ realSliceSet (D.compDomain c)) ∧
      ∀ st ∈ realU, ∀ x ∈ realSliceSet (D.compDomain c),
        ofRealVec (realPathEval D st.1 st.2 (D.compPath c) x) =
          pathEval D (ofRealVec st.1) (st.2 : ℂ) (D.compPath c) (ofRealVec x) ∧
        Metric.ball (realPathEval D st.1 st.2 (D.compPath c) x) rReal ⊆
          realSliceSet (D.parent (D.compEnd c)) ∧
        Metric.closedBall (realPathEval D st.1 st.2 (D.compPath c) x) (rReal / 2) ⊆
          realSliceSet (D.parent (D.compEnd c))) ∧
    
    (∀ (d : ℕ) (K_v : (v : V) → Set (Fin (D.dim v) → ℝ))
      (K_c : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℝ)),
      (∀ v : V, IsCompact (K_v v) ∧ K_v v ⊆ realSliceSet (D.parent v)) →
      (∀ c : C, IsCompact (K_c c) ∧ K_c c ⊆ realSliceSet (D.compDomain c)) →
      ∃ Cd : ℝ, 0 ≤ Cd ∧
        ∀ j ≤ d, ∀ st ∈ realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad,
          ‖iteratedFDeriv ℝ j (fun q : (Fin k → ℝ) × ℝ => (L (ofRealVec q.1) (q.2 : ℂ)).re) st‖ ≤ Cd ∧
          (∀ e : E,
            (∀ x ∈ K_v (D.src e),
              ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
                realStepEval D v.1.1 v.1.2 (.fwd e) v.2) (st, x)‖ ≤ Cd) ∧
            (∀ y ∈ K_v (D.tgt e),
              ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
                realStepEval D v.1.1 v.1.2 (.bwd e) v.2) (st, y)‖ ≤ Cd)) ∧
          (∀ c : C, ∀ x ∈ K_c c,
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              realPathEval D v.1.1 v.1.2 (D.compPath c) v.2) (st, x)‖ ≤ Cd) ∧
          (∀ x ∈ Metric.closedBall (0 : RealPoint) (rReal / 2), ∀ a b : Fin 4,
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × RealPoint =>
              gR v.1.1 v.1.2 v.2 a b) (st, x)‖ ≤ Cd) ∧
          (∀ x ∈ Metric.closedBall (0 : Point) (rReal / 2), ∀ a b : Index,
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × Point =>
              F_N (h4OfRealParamV1 v.1, v.2) a b) (st, x)‖ ≤ Cd) ∧
          (∀ u ∈ Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
              (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2)),
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
              γ_N (h4OfRealParamV1 v.1, v.2)) (st, u)‖ ≤ Cd ∧
            ∀ a b : Fin 4,
              ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
                P_LT (h4OfRealParamV1 v.1, v.2) a b) (st, u)‖ ≤ Cd))

def IsPairedLorentzRealFamilyLiftV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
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
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
    fun w => (O w.1.1 w.1.2).coneLocSys w.2
  let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
  let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
  let Ω_cov : Set (H1PassiveParameterV1 k) := ⋃ m : Fin M, Ω m
  
  IsOpen S₁ ∧ F.base.pointCore ⊆ S₁ ∧ h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ ∧
  (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
    ∀ I z, z ∈ f1SkyConeSlitDom I →
      (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
        F.base.rootAtlas.flat w I z = f₁ w I z) ∧
  
  IsOpen Ω_cov ∧ K_sym ⊆ Ω_cov ∧ Ω_cov ⊆ Ω₀ ∧
  (∀ m : Fin M,
    paramSwap (paramSwap m) = m ∧
    Ω m ⊆ Ω₀ ∧
    Ω (paramSwap m) = h4ConjParamV1 ⁻¹' (Ω m) ∧
    (∀ p ∈ Ω m, h4ConjParamV1 p = p → paramSwap m = m)) ∧
  (∀ j l : Index,
    AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => G q j l)
      (Ω_cov ×ˢ Metric.ball (0 : Point) r_G)) ∧
  (∀ p ∈ Ω_cov,
    G (p, 0) = FixedTangent.metric ∧
    CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x : Point => G (p, x)) ∧
    IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p, x)) ∧
    ∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g' →
      (fun x : Point => G (p, x)) =ᶠ[𝓝 (0 : Point)] g') ∧
  
  
  (∀ m : Fin M,
    let m' : Fin M := paramSwap m
    IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (ρ_base m) n (ref m) (ref m')
      (chartSwap m) (chartSwap m') (R m) (R m') (h_to m) (h_to m') (h_from m)
      (J_aff_orig m) (J_aff_orig m') (J_aff m) (J_aff m')
      (U_tgt m) (U_tgt m') (U_sq m) (U_sq m') (U_ov m)
      (JOp m) (JOp m') (TOp m) (ZOp m) (ZOp m') (jMod m) (jMod m') (comp m)
      (V_mod m) (V_mod m') (V_mid m) (V_mid m') (V_sq m) (q0 m) (rZ m) (rTh m)
      (phi_st m) (straight m) (iso m) (isoInv m) (isoInv m') (τ_J m) (τ_J m') ∧
    (∀ p ∈ Ω m,
      let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
      (J_aff_orig m p).base =ᶠ[𝓝 (0 : MPt)]
        (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (pbar, y)) (ψ_exp (p, x))) ∧
      
      
      J6LorentzDualityNaturality (L p.1 p.2) (comp m p))) ∧
  
  
  (∀ m₁ m₂ : Fin M,
    let m₁' : Fin M := paramSwap m₁
    let m₂' : Fin M := paramSwap m₂
    IsRootedOpRealFamilyOverlapGluingV1 O (Ω m₁) (Ω m₂) n n
      (ref m₁) (ref m₁') (ref m₂) (ref m₂')
      (chartSwap m₁) (chartSwap m₁') (chartSwap m₂) (chartSwap m₂')
      (R m₁) (R m₁') (R m₂) (R m₂') (J_aff m₁) (J_aff m₁') (J_aff m₂) (J_aff m₂')
      (JOp m₁) (JOp m₂) (ZOp m₁) (ZOp m₂) (jMod m₁) (jMod m₂)
      (W_gl m₁ m₂) (W_gl m₁' m₂') (P_gl m₁ m₂) (P_gl m₁' m₂')) ∧
  (∀ (m₁ m₂ m₃ : Fin M) (p : H1PassiveParameterV1 k),
    p ∈ Ω m₁ ∩ Ω m₂ ∩ Ω m₃ →
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      let m₁' : Fin M := paramSwap m₁
      let m₂' : Fin M := paramSwap m₂
      let m₃' : Fin M := paramSwap m₃
      let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
      let O_p : IndependentOperatorTuple ι := O p.1 p.2
      let Obar_p : IndependentOperatorTuple ι := h4ConjParamOpV1 O p
      ∃ i₁ i₂ i₃ : Fin n,
        let a₁ : ι := ref m₁' i₁
        let a₂ : ι := ref m₂' i₂
        let a₃ : ι := ref m₃' i₃
        let b₁ : ι := ref m₁ (chartSwap m₁ i₁)
        let b₂ : ι := ref m₂ (chartSwap m₂ i₂)
        let b₃ : ι := ref m₃ (chartSwap m₃ i₃)
        let q₁ : F1PhasePt :=
          f1ContactToPhase (atlasCoord (R m₁ p).phiY ((R m₁ p).Q 0 ab1 ab2 z) (chartSwap m₁ i₁)) t
        AtlasInChart (R m₁ p).OY ((R m₁ p).Q 0 ab1 ab2 z) (chartSwap m₁ i₁) ∧
        AtlasInChart (R m₂ p).OY ((R m₂ p).Q 0 ab1 ab2 z) (chartSwap m₂ i₂) ∧
        AtlasInChart (R m₃ p).OY ((R m₃ p).Q 0 ab1 ab2 z) (chartSwap m₃ i₃) ∧
        q₁ ∈ W_gl m₁ m₂ i₁ i₂ ∩ W_gl m₁ m₃ i₁ i₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
        f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q₁ ∈ W_gl m₂ m₃ i₂ i₃ ∧
        opCompPhaseMap (conjOpTuple (R m₁' pbar)) (conjCalibratedAffineHom (J_aff m₁' pbar))
          i₁ (chartSwap m₁ i₁) q₁ ∈ Obar_p.O3Op a₁ a₂ a₃) ∧
  (∀ (m₁ m₂ m₃ : Fin M) (i₁ i₂ i₃ : Fin n),
    let m₁' : Fin M := paramSwap m₁
    let m₂' : Fin M := paramSwap m₂
    let m₃' : Fin M := paramSwap m₃
    let a₁ : ι := ref m₁' i₁
    let a₂ : ι := ref m₂' i₂
    let a₃ : ι := ref m₃' i₃
    let b₁ : ι := ref m₁ (chartSwap m₁ i₁)
    let b₂ : ι := ref m₂ (chartSwap m₂ i₂)
    let b₃ : ι := ref m₃ (chartSwap m₃ i₃)
    ∀ p ∈ Ω m₁ ∩ Ω m₂ ∩ Ω m₃,
      let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
      let O_p : IndependentOperatorTuple ι := O p.1 p.2
      let Obar_p : IndependentOperatorTuple ι := h4ConjParamOpV1 O p
      let W3 : Set F1PhasePt :=
        {q : F1PhasePt |
          q ∈ W_gl m₁ m₂ i₁ i₂ ∩ W_gl m₁ m₃ i₁ i₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
          f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q ∈ W_gl m₂ m₃ i₂ i₃ ∧
          opCompPhaseMap (conjOpTuple (R m₁' pbar)) (conjCalibratedAffineHom (J_aff m₁' pbar))
            i₁ (chartSwap m₁ i₁) q ∈ Obar_p.O3Op a₁ a₂ a₃}
      f1ZEqOn W3
        (f1ZProd 0 0
          (f1ZProd 0 0 (P_gl m₁ m₂ p i₁ i₂) (O_p.phiOp b₁ b₂ (P_gl m₂ m₃ p i₂ i₃)))
          (O_p.COp b₁ b₂ b₃))
        (f1ZProd 0 0 (JOp m₁ p i₁ (Obar_p.COp a₁ a₂ a₃)) (P_gl m₁ m₃ p i₁ i₃))) ∧
  
  (∀ (K_p : Fin M → Set (H1PassiveParameterV1 k))
    (K_sq : Fin M → Fin n → Set F1PhasePt),
    (∀ m, IsCompact (K_p m) ∧ K_p m ⊆ Ω m) →
    (∀ m j, IsCompact (K_sq m j) ∧ K_sq m j ⊆ U_sq m j) →
    ∃ M_bd A_bd : ℝ, ∀ m j,
      f1DropHasUniformGevrey (K_p m) (K_sq m j)
        (fun p : H1PassiveParameterV1 k => f1ToDrop 0 (ZOp m p j)) M_bd A_bd) ∧
  
  IsCurvedLorentzDualityFamilyV1 L Ω_cov r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT ∧
  
  IsLorentzRealFamilyJetsAndDiagramCompatV1 D L M paramSwap Ω n chartSwap U_sq V_mod V_sq
    JOp ZOp straight τ_J ρ_N r_N K_N Tm_N gN F_N γ_N P_LT

end

section

-- Source declarations from D_h_4c2d_lorentz_fine_real_chart_v1
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set

open scoped Topology BigOperators Matrix

def IsH4FineRealSideV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (K Ω₀ : Set (H1PassiveParameterV1 k)) (ε : ℝ) (Ω_s : Set (H1PassiveParameterV1 k))
    {n : ℕ} (C C' : H4FineRealChartV1 (k := k) (ι := ι) n) : Prop :=
  C.center ∈ K ∧ Ω_s ⊆ Ω₀ ∧ (∀ p ∈ Ω_s, dist p C.center < ε) ∧
  IsRootedOpRealFamilyChartV1Projective F f₁ Ω_s C.ρ_base n C.ref C'.ref
      C.chartSwap C'.chartSwap C.R C'.R C.h_to C'.h_to C.h_from
      C.J_aff_orig C'.J_aff_orig C.J_aff C'.J_aff C.U_tgt C'.U_tgt C.U_sq C'.U_sq C.U_ov
      C.JOp C'.JOp C.TOp C.ZOp C'.ZOp C.jMod C'.jMod C.comp
      C.V_mod C'.V_mod C.V_mid C'.V_mid C.V_sq C.q0 C.rZ C.rTh
      C.phi_st C.straight C.iso C.isoInv C'.isoInv C.τ_J C'.τ_J ∧
  (∀ p ∈ Ω_s, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
    AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (C.ref j, y) →
    y ∈ (C.R p).UY j → AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1' ab2' z') j) ∧
  (∀ (j : Fin n) (ab1 ab2 : Bool),
    IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_s ∧ ¬ C.InCore x.1 j ab1 ab2 x.2}) ∧
  (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
    ∃ j : Fin n, C.InCore p j ab1 ab2 z) ∧
  (∀ p ∈ Ω_s, ∀ (j : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ), C.InCore p j ab1 ab2 z →
    let i := C'.chartSwap j
    let q₁ := f1ContactToPhase (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j) 1
    let qbar₁ := opCompPhaseMap (conjOpTuple (C'.R (h4ConjParamV1 p)))
      (conjCalibratedAffineHom (C'.J_aff (h4ConjParamV1 p))) i j q₁
    AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1 ab2 z) j ∧
    q₁ ∈ C.U_sq j ∧
    qbar₁ ∈ f1ConjPhaseSet (C'.U_sq i ∩ C'.U_tgt j) ∧
    (∃ v₁ : H3ModQ, ((C.center, (0 : MPt)), v₁) ∈ F.base.labelledCore (C.ref j) ∧
      dist (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j)
        (atlasCoord (O C.center.1 C.center.2).phiY
          ((O C.center.1 C.center.2).Q 0 ((O C.center.1 C.center.2).modPatch (C.ref j)).1
            ((O C.center.1 C.center.2).modPatch (C.ref j)).2 (v₁ 0, v₁ 1)) (C.ref j)) < ε) ∧
    (∃ v₂ : H3ModQ, ((C'.center, (0 : MPt)), v₂) ∈ F.base.labelledCore (C'.ref i) ∧
      dist (conjVec (f1PhaseToContact qbar₁))
        (atlasCoord (O C'.center.1 C'.center.2).phiY
          ((O C'.center.1 C'.center.2).Q 0 ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).1
            ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).2 (v₂ 0, v₂ 1)) (C'.ref i)) < ε))

end

section

-- Source declarations from D_h_4c2d_independent_fine_real_descent_v1
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set

open scoped Topology BigOperators Matrix

def IsH4FineRealDescentV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k)) (ε : ℝ) : Prop :=
  ∀ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    {r : ℕ} (M n : Fin r → ℕ)
    (Ω : ∀ e, Fin (M e) → Set (H1PassiveParameterV1 k))
    (swap : ∀ e, Fin (M e) → Fin (M e))
    (A : ∀ e, Fin (M e) → H4FineRealChartV1 (k := k) (ι := ι) (n e)),
    (∀ e, K ⊆ ⋃ m, Ω e m) →
    (∀ e m, swap e (swap e m) = m ∧ Ω e (swap e m) = h4ConjParamV1 ⁻¹' Ω e m ∧
      (∀ p ∈ Ω e m, h4ConjParamV1 p = p → swap e m = m) ∧
      IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (Ω e m) (A e m) (A e (swap e m))) →
    ∃ (N : ℕ) (s : Fin N → Fin N) (G : Fin N → Set (H1PassiveParameterV1 k))
      (parent : Fin N → ∀ e, Fin (M e))
      (W : Fin N → Fin N → ∀ e d, Fin (n e) → Fin (n d) → Set F1PhasePt)
      (P : Fin N → Fin N → ∀ e d, H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym),
      let R := fun i e => A e (parent i e)
      K ⊆ ⋃ i, G i ∧
      (∀ i, IsOpen (G i) ∧ s (s i) = i ∧ G (s i) = h4ConjParamV1 ⁻¹' G i ∧
        (∀ p ∈ G i, h4ConjParamV1 p = p → s i = i) ∧
        ∀ e, G i ⊆ Ω e (parent i e) ∧ parent (s i) e = swap e (parent i e)) ∧
      (∀ i j e d, IsH4FineRealEdgeV1 O (G i) (G j)
        (R i e) (R (s i) e) (R j d) (R (s j) d)
        (W i j e d) (W (s i) (s j) e d) (P i j e d) (P (s i) (s j) e d)) ∧
      ∀ i j l e d f, ∀ p ∈ G i ∩ G j ∩ G l,
        IsH4FineRealTripleV1 O p (R i e) (R (s i) e) (R j d) (R (s j) d) (R l f) (R (s l) f)
          (W i j e d) (W j l d f) (W i l e f) (P i j e d) (P j l d f) (P i l e f)

end

section

-- Source declarations from D_h_4c2d_original_fine_lifts_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def IsH4OriginalFineLiftV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (r_G ρ_N r_N K_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (ε : ℝ) (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
    (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
    (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
    (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym) : Prop :=
  (∀ m : Fin M,
    let m' := paramSwap m
    (A m').center = h4ConjParamV1 (A m).center ∧
    IsH4FineRealSideV1Projective F f₁ K F.param ε (Ω m) (A m) (A m') ∧
    IsH4FineRealSideV1Projective F f₁ K F.param ε (h4ConjParamV1 ⁻¹' Ω m) (A m') (A m)) ∧
  (∀ m₁ m₂ : Fin M,
    ∀ p ∈ Ω m₁ ∩ Ω m₂, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
      ∀ j₁ j₂ : Fin n, (A m₁).InCore p j₁ ab1 ab2 z → (A m₂).InCore p j₂ ab1 ab2 z →
        AtlasInChart ((A m₁).R p).OY (((A m₁).R p).Q 0 ab1 ab2 z) j₁ ∧
        AtlasInChart ((A m₂).R p).OY (((A m₂).R p).Q 0 ab1 ab2 z) j₂ ∧
        ∀ t : ℂ, t ≠ 0 →
          f1ContactToPhase (atlasCoord ((A m₁).R p).phiY (((A m₁).R p).Q 0 ab1 ab2 z) j₁) t ∈
            W_gl m₁ m₂ ((A (paramSwap m₁)).chartSwap j₁) ((A (paramSwap m₂)).chartSwap j₂)) ∧
  0 < n ∧
  IsPairedLorentzRealFamilyLiftV1Projective F K Ω₀ f₁ M paramSwap Ω (fun m => (A m).ρ_base) n
    (fun m => (A m).ref) (fun m => (A m).chartSwap) (fun m => (A m).R)
    (fun m => (A m).h_to) (fun m => (A m).h_from) (fun m => (A m).J_aff_orig)
    (fun m => (A m).J_aff) (fun m => (A m).U_tgt) (fun m => (A m).U_sq)
    (fun m => (A m).U_ov) (fun m => (A m).JOp) (fun m => (A m).TOp)
    (fun m => (A m).ZOp) (fun m => (A m).jMod) (fun m => (A m).comp)
    (fun m => (A m).V_mod) (fun m => (A m).V_mid) (fun m => (A m).V_sq)
    (fun m => (A m).q0) (fun m => (A m).rZ) (fun m => (A m).rTh)
    (fun m => (A m).phi_st) (fun m => (A m).straight) (fun m => (A m).iso)
    (fun m => (A m).isoInv) (fun m => (A m).τ_J) W_gl P_gl
    r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT

def IsH4OriginalFineRealCompatV1Projective {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C) (L : GenerationParam k → ℂ → ℂ)
    (realBase realRetained : Set (Fin k → ℝ)) (Rrad ρ_N r_N K_N Tm_N : ℝ)
    (gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
    (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n) : Prop :=
  IsRealSliceDiagramAndRealAnalyticCompatV1Projective D L realBase realRetained Rrad M paramSwap Ω n
    (fun m => (A m).chartSwap) (fun m => (A m).U_tgt) (fun m => (A m).U_sq)
    (fun m => (A m).U_ov) (fun m => (A m).V_mod) (fun m => (A m).V_sq)
    (fun m => (A m).JOp) (fun m => (A m).TOp) (fun m => (A m).ZOp)
    (fun m => (A m).straight) (fun m => (A m).τ_J)
    ρ_N r_N K_N Tm_N gN F_N γ_N P_LT

end

section

-- Source declarations from D_h_1_separation_at_retained_incidence_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

def IsH1SeparatedAtRetainedIncidenceV1Projective
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites) : Prop :=
  let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
  let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
  ∀ u v : ↥S,
    let a := h4c2dRetainedSkyReadV1 O u.val
    let b := h4c2dRetainedSkyReadV1 O v.val
    let P := O u.val.1.1.1 u.val.1.1.2
    u.val.1.1 = v.val.1.1 → ¬ AtlasSame P.OY P.phiY a b →
    ∀ (ha : (u.val.1.1,a.2) ∈ h4c2dActualGermChartV1 O F.param a.1)
      (hb : (v.val.1.1,b.2) ∈ h4c2dActualGermChartV1 O F.param b.1),
      ∃ (U : Set (A a.1)) (V : Set (A b.1)),
        IsOpen U ∧ IsOpen V ∧ ⟨(u.val.1.1,a.2),ha⟩ ∈ U ∧ ⟨(v.val.1.1,b.2),hb⟩ ∈ V ∧
        ∀ x ∈ U, ∀ y ∈ V, x.val.1 = y.val.1 →
          let P' := O x.val.1.1 x.val.1.2
          ¬ AtlasSame P'.OY P'.phiY (a.1,x.val.2) (b.1,y.val.2)

end

section

-- Source declarations from D_h_4c2d_original_separated_representative_v2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

structure H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
    {k : ℕ} {ι V E U C α β Z : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace Z] [T2Space Z]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (Ω : Set (H1PassiveParameterV1 k)) (Kc Kr : Set (H1PassivePointV1 k))
    (realRay : H4RetainedSkyInputV1 k → Prop) where
  P_sky : Set (H1PassivePointV1 k)
  sky : H1RelativeContactSkyCoordinatesV1 F.param P_sky
    (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O)
  chart : ι → Set Z
  cap : ∀ i, Set ↥(h4c2dActualGermChartV1 O Ω i)
  coord : ∀ i, ↥(chart i) ≃ₜ ↥(cap i)
  chart_open : ∀ i, IsOpen (chart i)
  cap_open : ∀ i, IsOpen (cap i)
  same : ∀ i j (x : ↥(chart i)) (y : ↥(chart j)),
    x.val = y.val ↔
    let u := (coord i x).val.val
    let v := (coord j y).val.val
    u.1 = v.1 ∧ AtlasSame (O u.1.1 u.1.2).OY (O u.1.1 u.1.2).phiY
      (i,u.2) (j,v.2)
  original_labelled_reads : ∀ (u : ↥(h4c2dRetainedSkyInputsV1 Kc Kr realRay)) i (v : H3ModQ),
      let P := O u.val.1.1.1 u.val.1.1.2
      let σ := P.modPatch i
      (u.val.1,v) ∈ F.base.labelledCore i →
      P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) →
      ∃ x : ↥(cap i), x.val.val =
        (u.val.1.1, atlasCoord P.phiY (P.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)

end

section

-- Source declarations from D_h_4c2d_prescribed_fine_real_descent_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def IsH4PrescribedFineRealDescentV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K : Set (H1PassiveParameterV1 k)) (ε : ℝ) : Prop :=
  ∀ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    {r : ℕ} (M n : Fin r → ℕ)
    (Ω : ∀ e, Fin (M e) → Set (H1PassiveParameterV1 k))
    (swap : ∀ e, Fin (M e) → Fin (M e))
    (A : ∀ e, Fin (M e) → H4FineRealChartV1 (k := k) (ι := ι) (n e))
    (W_gl : ∀ e, Fin (M e) → Fin (M e) → Fin (n e) → Fin (n e) → Set F1PhasePt)
    (P_gl : ∀ e, Fin (M e) → Fin (M e) → H1PassiveParameterV1 k → Fin (n e) → Fin (n e) → F1ZSym),
    (∀ e, ∃ (Ω₀ : Set (H1PassiveParameterV1 k))
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
        ε (M e) (swap e) (Ω e) (n e) (A e) (W_gl e) (P_gl e)) →
    ∃ (N : ℕ) (s : Fin N → Fin N) (G : Fin N → Set (H1PassiveParameterV1 k))
      (parent : Fin N → ∀ e, Fin (M e))
      (W : Fin N → Fin N → ∀ e d, Fin (n e) → Fin (n d) → Set F1PhasePt)
      (P : Fin N → Fin N → ∀ e d, H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym),
      let R := fun i e => A e (parent i e)
      K ⊆ ⋃ i, G i ∧
      (∀ i, IsOpen (G i) ∧ s (s i) = i ∧ G (s i) = h4ConjParamV1 ⁻¹' G i ∧
        (∀ p ∈ G i, h4ConjParamV1 p = p → s i = i) ∧
        ∀ e, G i ⊆ Ω e (parent i e) ∧ parent (s i) e = swap e (parent i e)) ∧
      (∀ i j e, W i j e e = W_gl e (parent i e) (parent j e) ∧
        P i j e e = P_gl e (parent i e) (parent j e)) ∧
      (∀ i j e d, IsH4FineRealEdgeV1 O (G i) (G j)
        (R i e) (R (s i) e) (R j d) (R (s j) d)
        (W i j e d) (W (s i) (s j) e d) (P i j e d) (P (s i) (s j) e d)) ∧
      ∀ i j l e d f, ∀ p ∈ G i ∩ G j ∩ G l,
        IsH4FineRealTripleV1 O p (R i e) (R (s i) e) (R j d) (R (s j) d) (R l f) (R (s l) f)
          (W i j e d) (W j l d f) (W i l e f) (P i j e d) (P j l d f) (P i l e f)

end

section

-- Source declarations from D_h_4c2d_whole_incidence_moving_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

open scoped BigOperators Matrix

def H4WholeMovingParentV1Projective
    {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
      (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
    (x : Z) (i : Fin 4 × Bool → ι) (V : Fin 4 × Bool → Set Z) (A : Set Z) : Prop :=
  IsOpen A ∧ x ∈ A ∧
  ∃ hV : ∀ b, IsOpen (V b) ∧ x ∈ V b ∧ V b ⊆ H.chart (i b),
    let P := H1PassiveParameterV1 k
    let i₀ := i (0,false)
    let h₀ := (hV (0,false)).2.2 (hV (0,false)).2.1
    let c₀ := (H.coord i₀ ⟨x,h₀⟩).val.val
    let C := fun b (y : ↥(V b)) => (H.coord (i b) ⟨y.val,(hV b).2.2 y.property⟩).val.val
    ∃ (G : Set (P × P9Pt)) (ref : P → P9Pt → Z)
        (U : Fin 4 × Bool → Set (P × P9Pt)) (native : Fin 4 × Bool → P → P9Pt → Z)
        (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
      IsOpen G ∧ c₀ ∈ G ∧ ref c₀.1 c₀.2 = x ∧
      (∀ y : ↥(H.cap i₀), ref y.val.val.1 y.val.val.2 = ((H.coord i₀).symm y).val) ∧
      (∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
        C b ⟨x,(hV b).2.1⟩ ∈ U b ∧
        (∀ y : ↥(V b), native b (C b y).1 (C b y).2 = y.val) ∧
        (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
        (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
        (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v)) ∧
      ∃ (E : H4WholeOrderedBoxesV1 B F.param c₀.1 c₀.2) (R : Set (P × P9Pt)),
        IsOpen R ∧ c₀ ∈ R ∧ R ⊆ G ∧ H4WholeMovingOnV1 B F.param c₀.1 c₀.2 E R ∧
        ∀ y ∈ A, ∃ hy : y ∈ H.chart i₀,
          let c := (H.coord i₀ ⟨y,hy⟩).val.val
          c ∈ R ∧ ref c.1 c.2 = y ∧
          ∀ b, ∃ hb : y ∈ V b, let v := (B b).fromRef c.1 c.2
            (c.1,v) ∈ U b ∧ C b ⟨y,hb⟩ = (c.1,v) ∧ native b c.1 v = y

def H4WholeMovingRefinementV1Projective
    {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
      (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
    (K : Set Z) : Prop :=
  ∀ {I J : Type} [Finite I] [Finite J] (i : I → ι) (j : J → ι)
      (U : I → Set Z) (V : J → Set Z),
    (∀ b, IsOpen (U b) ∧ U b ⊆ H.chart (i b)) →
    (∀ b, IsOpen (V b) ∧ V b ⊆ H.chart (j b)) →
    K ⊆ ⋃ b, U b → K ⊆ ⋃ b, V b →
    ∃ parent : K → (Fin 4 → I × J) → Set Z,
      (∀ (x : K) (tags : Fin 4 → I × J), (∀ l, x.val ∈ U (tags l).1 ∩ V (tags l).2) →
        H4WholeMovingParentV1Projective F H x.val
          (fun b => if b.2 then j (tags b.1).2 else i (tags b.1).1)
          (fun b => if b.2 then V (tags b.1).2 else U (tags b.1).1)
          (parent x tags)) ∧
      let W : Set Z := ⋃ i, H.chart i
      let Kloc : Set W := Subtype.val ⁻¹' K
      Subtype.val '' Kloc = K ∧
      ∃ (n : ℕ) (T : Fin n × (I × J) → Set W) (center : Fin n → Kloc),
        Kloc ⊆ ⋃ a, T a ∧
        (∀ a, IsOpen (T a) ∧ IsCompact (closure (T a)) ∧
          closure (T a) ⊆ Subtype.val ⁻¹' (U a.2.1 ∩ V a.2.2)) ∧
        ∀ (a : Fin n × (I × J)) (t : Fin 4 → Fin n × (I × J)) (y : W),
          y ∈ T a → (∀ l, y ∈ T (t l)) →
          let tags := fun l => (t l).2
          let x : K := ⟨(center a.1).val.val,(center a.1).property⟩
          (∀ l, x.val ∈ U (tags l).1 ∩ V (tags l).2) ∧
          closure (T a) ⊆ Subtype.val ⁻¹' parent x tags ∧
          ∀ l, closure (T (t l)) ⊆ Subtype.val ⁻¹' parent x tags

def H4WholeIncidenceMovingAtV1Projective
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites) : Prop :=
    let P := H1PassiveParameterV1 k
    let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (r : Setoid (Sigma A)) (q : ↥S → Quotient r) (π : Quotient r → P),
      IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      Continuous π ∧ (∀ u, π (q u) = u.val.1.1) ∧ IsCompact (Set.range q) ∧
      (∀ u : ↥S, let y := h4c2dRetainedSkyReadV1 O u.val
            ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
              q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) ∧
      ∃ (W : Set (Quotient r)), IsOpen W ∧ ∃ (keep : ∀ u, q u ∈ W) (hT : T2Space ↥W),
        letI := hT
        let w := fun u => (⟨q u,keep u⟩ : ↥W)
        ∃ H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
            (Z := ↥W) F F.param F.base.pointCore ∅ (fun _ => False),
          F.base.pointCore ⊆ H.P_sky ∧
          (∀ i, H.cap i = h4c2dGermRestrictedLocusV1 r W i) ∧
          (∀ i (x : ↥(H.cap i)),
            ((H.coord i).symm x).val.val = h4c2dGermQuotientChartV1 r i x.val) ∧
          (∀ z : ↥W, z ∈ ⋃ i, H.chart i) ∧ IsCompact (Set.range w) ∧
          (∀ (u : ↥S) (i : ι) (y : P9Pt),
            let B := O u.val.1.1.1 u.val.1.1.2
            AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
            ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y)) ∧
          (∀ u : ↥S,
            let B := O u.val.1.1.1 u.val.1.1.2
            ∃ (i : ι) (v : H3ModQ) (c : α),
              let σ := B.modPatch i
              P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) ∧
              (u.val.1,v) ∈ F.base.labelledCore i ∧ F.base.rootAtlas.index c = i ∧
              (u.val.1,v) ∈ F.base.rootCore c ∧
              ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val =
                (u.val.1.1,atlasCoord B.phiY (B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)) ∧
          (∀ i j (p : P) (y z : P9Pt),
            (p,y) ∈ h4c2dActualGermCapV1 O F.param r W i →
            (p,z) ∈ h4c2dActualGermCapV1 O F.param r W j →
            (∃ (ps : ℕ → P) (ys : ℕ → P9Pt),
              (∀ n, ps n ∈ F.param ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
              Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
              Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
            y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z) ∧
          (∀ {I J : Type} [Finite I] [Finite J] (i : I → ι) (j : J → ι)
              (U : I → Set ↥W) (V : J → Set ↥W),
            (∀ b, IsOpen (U b) ∧ U b ⊆ H.chart (i b)) →
            (∀ b, IsOpen (V b) ∧ V b ⊆ H.chart (j b)) →
            Set.range w ⊆ ⋃ b, U b → Set.range w ⊆ ⋃ b, V b →
            ∃ (n : ℕ) (T : Fin n → Set ↥W) (l : Fin n → I) (m : Fin n → J),
              Set.range w ⊆ ⋃ b, T b ∧ ∀ b, IsOpen (T b) ∧
                IsCompact (h4ClosedStar T b) ∧ h4ClosedStar T b ⊆ U (l b) ∩ V (m b) ∧
                h4ClosedStar T b ⊆ H.chart (i (l b)) ∩ H.chart (j (m b))) ∧
          (∀ (u : ↥S) (i₀ : ι) (h₀ : w u ∈ H.chart i₀)
              {J : Type} [Finite J] (i : J → ι) (V : J → Set ↥W)
              (hV : ∀ b, IsOpen (V b) ∧ w u ∈ V b ∧ V b ⊆ H.chart (i b)),
            let c₀ := (H.coord i₀ ⟨w u,h₀⟩).val.val
            let C := fun b (x : ↥(V b)) => (H.coord (i b) ⟨x.val,(hV b).2.2 x.property⟩).val.val
            ∃ (G : Set (P × P9Pt)) (ref : P → P9Pt → ↥W)
              (U : J → Set (P × P9Pt)) (native : J → P → P9Pt → ↥W)
              (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
              IsOpen G ∧ c₀ ∈ G ∧ ref c₀.1 c₀.2 = w u ∧
              (∀ x : ↥(H.cap i₀), ref x.val.val.1 x.val.val.2 = ((H.coord i₀).symm x).val) ∧
              ∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
                C b ⟨w u,(hV b).2.1⟩ ∈ U b ∧
                (∀ x : ↥(V b), native b (C b x).1 (C b x).2 = x.val) ∧
                (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
                (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
                (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v)) ∧
          (∀ (u : ↥S) (i : ι) (h : w u ∈ H.chart i),
            (H.coord i ⟨w u,h⟩).val.val.1 = u.val.1.1) ∧
          H4WholeMovingRefinementV1Projective F H (Set.range w)

end

section

-- Source declarations from D_h_4c2d_lorentz_fine_family_with_descent_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def H4OriginalLorentzWithDescentAtV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites) : Prop :=
  (∀ (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ →
    ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1Projective F K F.param ε ∧
      IsH4PrescribedFineRealDescentV1Projective F K ε ∧
      ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        (∀ p ∈ K, p ∈ F.param ∧ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ∧
          (p, (0 : MPt)) ∈ F.base.pointCore ∧
          IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
          IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p,x)) ∧
          CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p,x))) ∧
        let lift := fun δ : ℝ =>
          ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
            (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
            (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
            (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
            (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
            IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
              δ M paramSwap Ω n A W_gl P_gl
        (∀ δ : ℝ, 0 < δ → lift δ) ∧ lift ε) ∧
  ∀ (realBase realRetained : Set (Fin k → ℝ)),
    IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
    let K_R := h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
    ∃ Ω₀ : Set (H1PassiveParameterV1 k), IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
      ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1Projective F K_R F.param ε ∧
        IsH4PrescribedFineRealDescentV1Projective F K_R ε ∧
        ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
          (r_G ρ_N r_N K_N Tm_N : ℝ)
          (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
          (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
          (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
          (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
          (∀ p ∈ K_R, p ∈ F.param ∧ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ∧
            (p, (0 : MPt)) ∈ F.base.pointCore ∧
            IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
            IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p,x)) ∧
            CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p,x))) ∧
          let lift := fun δ : ℝ =>
            ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
              (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
              (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
              (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
              (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
              IsH4OriginalFineLiftV1Projective F K_R Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
                δ M paramSwap Ω n A W_gl P_gl ∧
              IsH4OriginalFineRealCompatV1Projective D L realBase realRetained Rrad ρ_N r_N K_N Tm_N
                gN F_N γ_N P_LT M paramSwap Ω n A
          (∀ δ : ℝ, 0 < δ → lift δ) ∧ lift ε

end

section

-- Source declarations from D_h_4c2d_lorentz_real_family_v3
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Topology

def HasH1FaithfulSeparatedGermAtV3Projective
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites) : Prop :=
    let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (r : Setoid (Sigma A)) (q : ↥S → Quotient r),
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      (∀ u : ↥S, let y := h4c2dRetainedSkyReadV1 O u.val
        ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
          q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) ∧
      ∃ (Z : Type) (_ : TopologicalSpace Z),
        T2Space Z ∧ Nonempty (H1FaithfulSeparatedRepresentativeV1 r (Set.range q) Z)

def H4LorentzRealFamilyV3Projective : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    (HasH1FaithfulSeparatedGermAtV3Projective F ↔ IsH1SeparatedAtRetainedIncidenceV1Projective F) ∧
    (HasH1FaithfulSeparatedGermAtV3Projective F →
      H4WholeIncidenceMovingAtV1Projective F ∧ H4OriginalLorentzWithDescentAtV1Projective F)

end

end ProjectiveTwistorEinsteinGerms.Cards
end
