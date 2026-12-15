module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- Take the exact middle refinement on the actual contact images of the
already chosen outside charts, using the same finite labels and the same
two phase maps. The module patch normalization uses the old target
projective coordinates at the actual marked sky. -/
def T_h_4c2c_fixed_roundtrip_paired_contact_atlas_v1 : Prop :=
  ∀ {Lam : ℂ} {m n p : ℕ} {O : IndependentOperatorTuple (Fin m)} {I : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom (Fin m) (Fin n)} {g : CalibratedAffineHom (Fin n) (Fin m)}
    {k : Fin m → Fin n → F1ZSym → F1ZSym} {l : Fin n → Fin m → F1ZSym → F1ZSym},
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine I
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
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
        (∀ q ∈ X b c, Φ b c (Ψ c b q) = q) ∧ (∀ q ∈ Y b c, Ψ c b (Φ b c q) = q)) →
      ∀ (Patch : Fin n → Set P9Pt),
        (∀ j, IsOpen (Patch j) ∧
          ∀ (s t : Bool) (z : ℂ × ℂ), AtlasInChart I.OY (I.Q 0 s t z) j →
            (atlasCoord I.phiY (I.Q 0 s t z) j ∈ Patch j ↔
              (s ≠ (I.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (I.modPatch j).2 → z.2 ≠ 0))) →
      ∀ (R : IndependentOperatorTuple (Fin p)) (outer : Fin p → Fin m) (mid : Fin p → Fin n),
        let lift := fun S : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ S}
        IsIndependentOperatorObjectV2 Lam R →
        (∀ s t z a, AtlasInChart R.OY (R.Q 0 s t z) a →
          AtlasSame O.OY O.phiY (O.Q 0 s t z) (outer a,atlasCoord R.phiY (R.Q 0 s t z) a)) →
        (∀ a, lift (R.UY a) ⊆ X (outer a) (mid a) ∧
          MapsTo (fun q => f1PhaseToContact (Ψ (mid a) (outer a) q)) (lift (R.UY a)) (Patch (mid a))) →
        let V := fun a : Fin p => {y : P9Pt | f1ContactToPhase y 1 ∈ Y (outer a) (mid a) ∧
          f1PhaseToContact (Φ (outer a) (mid a) (f1ContactToPhase y 1)) ∈ R.UY a}
        ∃ Q : H4C2cChosenRefinement Lam I mid V,
          let S := Q.object
          (∀ a, IsOpen (V a) ∧ V a ⊆ I.UY (mid a)) ∧
          (∀ a, lift (R.UY a) ⊆ opCompDtgt I O g (mid a) (outer a) ∧
            lift (S.UY a) ⊆ opCompDtgt O I h (outer a) (mid a) ∧
            MapsTo (Ψ (mid a) (outer a)) (lift (R.UY a)) (lift (S.UY a)) ∧
            MapsTo (Φ (outer a) (mid a)) (lift (S.UY a)) (lift (R.UY a)) ∧
            (∀ q ∈ lift (R.UY a), Φ (outer a) (mid a) (Ψ (mid a) (outer a) q) = q) ∧
            (∀ q ∈ lift (S.UY a), Ψ (mid a) (outer a) (Φ (outer a) (mid a) q) = q)) ∧
          (∀ a b, S.OY a b = {y ∈ I.OY (mid a) (mid b) |
            y ∈ V a ∧ I.phiY (mid a) (mid b) y ∈ V b}) ∧
          (∀ a b, S.OOp a b = {q ∈ I.OOp (mid a) (mid b) | f1PhaseToContact q ∈ S.OY a b}) ∧
          (∀ a b c, S.O3Op a b c = {q ∈ I.O3Op (mid a) (mid b) (mid c) |
            q ∈ S.OOp a b ∧ f1ContactSymplect (S.phiY a b) (S.cY a b) q ∈ S.OOp b c ∧
            q ∈ S.OOp a c}) ∧
          (∀ a b c d, S.O4Op a b c d = {q ∈ I.O4Op (mid a) (mid b) (mid c) (mid d) |
            q ∈ S.O3Op a b c ∧ q ∈ S.O3Op a c d ∧ q ∈ S.O3Op a b d ∧
            f1ContactSymplect (S.phiY a b) (S.cY a b) q ∈ S.O3Op b c d}) ∧
          (∀ a b, S.cY a b = I.cY (mid a) (mid b) ∧ S.u1Shift a b = I.u1Shift (mid a) (mid b)) ∧
          (∀ a b, S.phiOp a b = I.phiOp (mid a) (mid b)) ∧
          (∀ a b c, S.COp a b c = I.COp (mid a) (mid b) (mid c)) ∧
          (∀ x a, S.modAct x a = I.modAct x (mid a)) ∧
          ∀ x a b, S.tauMod x a b = I.tauMod x (mid a) (mid b)

end ProjectiveTwistorEinsteinGerms.Cards

end
