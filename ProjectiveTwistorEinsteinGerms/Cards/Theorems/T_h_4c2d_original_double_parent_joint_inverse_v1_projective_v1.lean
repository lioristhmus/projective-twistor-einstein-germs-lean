module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1



@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- The local chart inverse of the original operator edge on an actual
buffered double parent. This is the fifth quantization clause with its
precise inputs exposed: the old double domain, same phase and analytic
position images. No joint inclusion in any old triple is needed. -/
def T_h_4c2d_original_double_parent_joint_inverse_v1_projective_v1 : Prop :=
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (i j : ι) (opParam : Set (H1PassiveParameterV1 k)) (opUi : Set F1PhasePt)
    (_hParamO : IsOpen opParam) (_hUiO : IsOpen opUi) (_hUiC : f1IsConic opUi)
    (_hActual : ∀ p ∈ opParam, opUi ⊆ (O p.1 p.2).OOp i j)
    (_hPhase : AnalyticOnNhd ℂ
      (fun z : H1PassiveParameterV1 k × F1PhasePt =>
        f1ContactSymplect ((O z.1.1 z.1.2).phiY i j) ((O z.1.1 z.1.2).cY i j) z.2)
      (opParam ×ˢ opUi))
    (_hFor : ∀ l : Fin 3, f4FamilyIsAnalytic 0 opParam opUi
      (fun p => (O p.1 p.2).phiOp i j (f1ZCoordY l)))
    (p₁ : H1PassiveParameterV1 k) (q₁ : F1PhasePt),
    p₁ ∈ opParam → p₁ ∈ F.param → q₁ ∈ opUi →
      ∃ (Ω₁ : Set (H1PassiveParameterV1 k))
        (U_src U_tgt U_rev U_inv : Set F1PhasePt)
        (phiInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        let Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p => f1ContactSymplect ((O p.1 p.2).phiY i j) ((O p.1 p.2).cY i j)
        let ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p => f1ContactSymplect ((O p.1 p.2).phiY j i) ((O p.1 p.2).cY j i)
        IsOpen Ω₁ ∧ p₁ ∈ Ω₁ ∧ Ω₁ ⊆ opParam ∧ Ω₁ ⊆ F.param ∧
        IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ f1ConicSector ∧
        IsOpen U_tgt ∧ f1IsConic U_tgt ∧ U_tgt ⊆ f1ConicSector ∧ U_tgt ⊆ opUi ∧
        IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
        IsOpen U_inv ∧ f1IsConic U_inv ∧ U_inv ⊆ U_tgt ∧ q₁ ∈ U_inv ∧
        (∀ p ∈ Ω₁,
          U_src ⊆ (O p.1 p.2).UOp j ∧
          Set.MapsTo (Φ p) U_tgt U_src ∧
          Set.MapsTo (ΦInv p) U_rev U_tgt ∧
          Set.MapsTo (Φ p) U_inv U_rev ∧
          (∀ q ∈ U_tgt, ΦInv p (Φ p q) = q) ∧
          (∀ z ∈ U_rev, Φ p (ΦInv p z) = z) ∧
          f1IsSheafLocalOpMap U_tgt U_rev (phiInv p) (ΦInv p) ∧
          (∀ V_src V_tgt V_rev : Set F1PhasePt,
            IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
            Set.MapsTo (Φ p) V_tgt V_src → Set.MapsTo (ΦInv p) V_rev V_tgt →
            ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (phiInv p ((O p.1 p.2).phiOp i j P)) P) ∧
          (∀ V_tgt V_rev V_inv : Set F1PhasePt,
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
            IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
            Set.MapsTo (ΦInv p) V_rev V_tgt → Set.MapsTo (Φ p) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv ((O p.1 p.2).phiOp i j (phiInv p P)) P)) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt)
            (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω₁ →
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun p => (O p.1 p.2).phiOp i j (P p))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt)
            (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω₁ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          (∀ p ∈ Ω'', Set.MapsTo (ΦInv p) V_rev V_tgt) →
          f4FamilyIsAnalytic m Ω'' V_tgt P →
          f4FamilyIsAnalytic m Ω'' V_rev (fun p => phiInv p (P p))))

end ProjectiveTwistorEinsteinGerms.Cards
end
