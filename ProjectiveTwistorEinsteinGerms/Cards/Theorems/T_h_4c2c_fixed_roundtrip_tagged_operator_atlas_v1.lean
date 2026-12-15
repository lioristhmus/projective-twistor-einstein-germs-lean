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

/-- Tag each outer chart by every admissible intermediate chart before
choosing closed stars. Tagged chart membership alone then certifies the
middle label, even when a common star anchor is outside a small final ball. -/
def T_h_4c2c_fixed_roundtrip_tagged_operator_atlas_v1 : Prop :=
  ∀ {Lam : ℂ} {m n : ℕ} {O : IndependentOperatorTuple (Fin m)} {I : IndependentOperatorTuple (Fin n)}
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
        Y b c ⊆ opCompDtgt O I h b c ∧ MapsTo (Ψ c b) (X b c) (Y b c) ∧
        ∀ q ∈ X b c, Φ b c (Ψ c b q) = q) →
      ∀ (Patch : Fin n → Set P9Pt),
        (∀ j, IsOpen (Patch j) ∧
          ∀ (s t : Bool) (z : ℂ × ℂ), AtlasInChart I.OY (I.Q 0 s t z) j →
            (atlasCoord I.phiY (I.Q 0 s t z) j ∈ Patch j ↔
              (s ≠ (I.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (I.modPatch j).2 → z.2 ≠ 0))) →
      let tag := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).symm
      let ref := fun a => (tag a).1
      let mid := fun a => (tag a).2
      let U := fun a => {y : P9Pt | f1ContactToPhase y 1 ∈ X (ref a) (mid a) ∧
        f1PhaseToContact (Ψ (mid a) (ref a) (f1ContactToPhase y 1)) ∈ Patch (mid a)}
      let lift := fun S : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ S}
      ∃ Q : H4C2cChosenRefinement Lam O ref U,
        (∀ a, lift (Q.object.UY a) ⊆ X (ref a) (mid a)) ∧
        (∀ a b, Q.object.OY a b = {y ∈ O.OY (ref a) (ref b) |
          y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
        (∀ a b, Q.object.cY a b = O.cY (ref a) (ref b) ∧
          Q.object.u1Shift a b = O.u1Shift (ref a) (ref b)) ∧
        (∀ a b, Q.object.phiOp a b = O.phiOp (ref a) (ref b)) ∧
        (∀ a b c, Q.object.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
        (∀ x a, Q.object.modAct x a = O.modAct x (ref a)) ∧
        (∀ x a b, Q.object.tauMod x a b = O.tauMod x (ref a) (ref b)) ∧
        ∀ a, MapsTo (Ψ (mid a) (ref a)) (lift (Q.object.UY a)) (Y (ref a) (mid a)) ∧
          ∀ q ∈ lift (Q.object.UY a), Φ (ref a) (mid a) (Ψ (mid a) (ref a) q) = q ∧
            f1PhaseToContact (Ψ (mid a) (ref a) q) ∈ Patch (mid a)

end ProjectiveTwistorEinsteinGerms.Cards

end
