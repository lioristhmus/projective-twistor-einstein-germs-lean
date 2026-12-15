module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- Select both finite sides of the fixed-mark physical round trip at
once. The opposite charts are the actual images of the same chosen
outside charts. Both operator composites have their whole-domain
quantizers, normalized descent, and all their prescribed comparison
units relative to the canonical identity operators. -/
def T_h_4c2c_fixed_roundtrip_same_paired_operators_v1 : Prop :=
  ∀ {Lam : ℂ} {m n : ℕ} {O : IndependentOperatorTuple (Fin m)} {I : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom (Fin m) (Fin n)} {g : CalibratedAffineHom (Fin n) (Fin m)}
    {k : Fin m → Fin n → F1ZSym → F1ZSym} {l : Fin n → Fin m → F1ZSym → F1ZSym},
    ∀ (T : Fin m → Fin m → Fin n → Fin n → F1ZSym)
      (G : Fin n → Fin n → Fin m → Fin m → F1ZSym)
      (P : Fin m → Fin n → F1ZSym) (Q : Fin m → Fin n → F1ZSym),
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine I
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
    h4c2cHasOperatorOverlapUnits O I h k T → h4c2cHasOperatorOverlapUnits I O g l G →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) →
    h.base 0 = 0 → g.base 0 = 0 →
    ∀ (W : Fin m → Set P9Pt) (Z : Fin n → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} →
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} →
      let Φ := opCompPhaseMap O h
      let Ψ := fun c b => opCompPhaseMap I g c b
      let A := fun b c => h4RoundtripPhaseSideV1 O I h g W b c
      let B := fun b c => h4RoundtripPhaseSideV1 I O g h Z c b
      let X := fun b c => A b c ∩ Ψ c b ⁻¹' B b c
      let Y := fun b c => B b c ∩ Φ b c ⁻¹' A b c
      (∀ b c, IsOpen (X b c) ∧ f1IsConic (X b c) ∧ X b c ⊆ opCompDtgt I O g c b ∧
        IsOpen (Y b c) ∧ f1IsConic (Y b c) ∧ Y b c ⊆ opCompDtgt O I h b c ∧
        MapsTo (Ψ c b) (X b c) (Y b c) ∧ MapsTo (Φ b c) (Y b c) (X b c) ∧
        (∀ q ∈ X b c, Φ b c (Ψ c b q) = q) ∧ (∀ q ∈ Y b c, Ψ c b (Φ b c q) = q) ∧
        h4IsRoundtripUnitOnV1 (X b c) (l c b ∘ k b c) (P b c) ∧
        h4IsRoundtripUnitOnV1 (Y b c) (k b c ∘ l c b) (Q b c)) →
      ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p)) (outer : Fin p → Fin m) (mid : Fin p → Fin n),
        let eR := idCalibratedAffineHom (opToCalibratedAffine R)
        let eS := idCalibratedAffineHom (opToCalibratedAffine S)
        let L := fun W : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ W}
        let KR := fun a b A => l (mid b) (outer b) (k (outer a) (mid b) A)
        let KS := fun a b A => k (outer b) (mid b) (l (mid a) (outer b) A)
        let UR := fun a b => f1ZProd 0 0
          (l (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp (mid b) (mid b) (mid b)))
            (f1ZAdjoint 0 (T (outer b) (outer a) (mid b) (mid b)))))
          (P (outer b) (mid b))
        let US := fun a b => f1ZProd 0 0
          (k (outer b) (mid b) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp (outer b) (outer b) (outer b)))
            (f1ZAdjoint 0 (G (mid b) (mid a) (outer b) (outer b)))))
          (Q (outer b) (mid b))
        IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
        IsOpFiniteRefinementV2 O R outer ∧ IsOpFiniteRefinementV2 I S mid ∧
        (∀ a s t z, AtlasInChart O.OY (O.Q 0 s t z) (outer a) →
          atlasCoord O.phiY (O.Q 0 s t z) (outer a) ∈ R.UY a →
          (s ≠ (O.modPatch (outer a)).1 → z.1 ≠ 0) ∧ (t ≠ (O.modPatch (outer a)).2 → z.2 ≠ 0)) ∧
        (∀ a s t z, AtlasInChart I.OY (I.Q 0 s t z) (mid a) →
          atlasCoord I.phiY (I.Q 0 s t z) (mid a) ∈ S.UY a →
          (s ≠ (I.modPatch (mid a)).1 → z.1 ≠ 0) ∧ (t ≠ (I.modPatch (mid a)).2 → z.2 ≠ 0)) ∧
        (∀ a, MapsTo (Ψ (mid a) (outer a)) (L (R.UY a)) (L (S.UY a)) ∧
          MapsTo (Φ (outer a) (mid a)) (L (S.UY a)) (L (R.UY a))) ∧
        (∀ a b, R.modPatch a = O.modPatch (outer a) ∧ S.modPatch b = I.modPatch (mid b)) ∧
        (∀ a b, R.phiOp a b = O.phiOp (outer a) (outer b) ∧ S.phiOp a b = I.phiOp (mid a) (mid b)) ∧
        (∀ a b c, R.COp a b c = O.COp (outer a) (outer b) (outer c) ∧
          S.COp a b c = I.COp (mid a) (mid b) (mid c)) ∧
        (∀ x a, R.modAct x a = O.modAct x (outer a) ∧ S.modAct x a = I.modAct x (mid a)) ∧
        (∀ x a b, R.tauMod x a b = O.tauMod x (outer a) (outer b) ∧
          S.tauMod x a b = I.tauMod x (mid a) (mid b)) ∧
        (∀ a b, R.OOp a b = L (R.OY a b) ∧ S.OOp a b = L (S.OY a b) ∧
          R.OY a b = {x ∈ O.OY (outer a) (outer b) |
            x ∈ R.UY a ∧ O.phiY (outer a) (outer b) x ∈ R.UY b} ∧
          S.OY a b = {y ∈ I.OY (mid a) (mid b) |
            y ∈ S.UY a ∧ I.phiY (mid a) (mid b) y ∈ S.UY b} ∧
          R.phiY a b = O.phiY (outer a) (outer b) ∧ S.phiY a b = I.phiY (mid a) (mid b)) ∧
        (∀ a b c, R.O3Op a b c = L (R.OY a b ∩ R.OY a c) ∧ S.O3Op a b c = L (S.OY a b ∩ S.OY a c)) ∧
        (∀ a b c d, R.O4Op a b c d = L (R.OY a b ∩ R.OY a c ∩ R.OY a d) ∧
          S.O4Op a b c d = L (S.OY a b ∩ S.OY a c ∩ S.OY a d)) ∧
        (∀ a b q, q ∈ R.OOp b a →
          q ∈ X (outer b) (mid b) ∧
          Ψ (mid b) (outer b) q ∈ I.O3Op (mid b) (mid b) (mid b) ∩
            opCompDov O I h (outer b) (outer a) (mid b) (mid b)) ∧
        (∀ a b q, q ∈ S.OOp b a →
          q ∈ Y (outer b) (mid b) ∧
          Φ (outer b) (mid b) q ∈ O.O3Op (outer b) (outer b) (outer b) ∩
            opCompDov I O g (mid b) (mid a) (outer b) (outer b)) ∧
        h4c2cIsQuantizedOperatorArrow R R rho E phi psi eR 1 KR ∧
        h4c2cIsQuantizedOperatorArrow S S rho E phi psi eS 1 KS ∧
        (∃ T_R, h4c2cHasOperatorOverlapUnits R R eR KR T_R) ∧
        (∃ T_S, h4c2cHasOperatorOverlapUnits S S eS KS T_S) ∧
        (∀ a b, g5IsNormalizedUnitary (R.OOp b a) (UR a b) ∧
          ∀ D W, IsOpen D → f1IsConic D → D ⊆ R.UOp a →
            IsOpen W → f1IsConic W → W ⊆ R.OOp b a →
            MapsTo (f1ContactSymplect (R.phiY b a) (R.cY b a)) W D →
            ∀ m A, f1ZIsAnalytic m D A → f1ZEqOn W (KR a b A) (g5Ad (UR a b) m (R.phiOp b a A))) ∧
        ∀ a b, g5IsNormalizedUnitary (S.OOp b a) (US a b) ∧
          ∀ D W, IsOpen D → f1IsConic D → D ⊆ S.UOp a →
            IsOpen W → f1IsConic W → W ⊆ S.OOp b a →
            MapsTo (f1ContactSymplect (S.phiY b a) (S.cY b a)) W D →
            ∀ m A, f1ZIsAnalytic m D A → f1ZEqOn W (KS a b A) (g5Ad (US a b) m (S.phiOp b a A))

end ProjectiveTwistorEinsteinGerms.Cards

end
