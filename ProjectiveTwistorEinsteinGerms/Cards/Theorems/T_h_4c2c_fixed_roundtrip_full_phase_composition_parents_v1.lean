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

/-- On one exact finite closed-star refinement of the tagged atlas, both
original arrows have their entire mixed two- and three-chart guards
reserved over the full closed balls. Midpoint labels are fixed before
the refinement and all evaluations use the same original arrows. -/
def T_h_4c2c_fixed_roundtrip_full_phase_composition_parents_v1 : Prop :=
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
      ∀ (outer : Fin p → Fin m) (mid : Fin p → Fin n) (U0 : Fin p → Set P9Pt)
        (Q : H4C2cChosenRefinement Lam O outer U0),
        let J := Q.object
        let lift := fun S : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ S}
        (∀ a, lift (J.UY a) ⊆ X (outer a) (mid a)) →
        let Dh := fun i i' j j' => opCompDov O I h i i' j j'
        let Dg := fun j j' b b' => opCompDov I O g j j' b b'
        let Gh := fun i i' i'' j j' j'' =>
          (((I.O3Op j j' j'' ∩ Dh i i' j j') ∩ Dh i i'' j j'') ∩ (Φ i j ⁻¹' O.O3Op i i' i''))
        let Gg := fun j j' j'' b b' b'' =>
          (((O.O3Op b b' b'' ∩ Dg j j' b b') ∩ Dg j j'' b b'') ∩
            (Ψ j b ⁻¹' I.O3Op j j' j''))
        ∃ (s : ℕ) (ref : Fin s → Fin p) (center : Fin s → P9Pt) (rad : Fin s → ℝ),
          let U := fun a => Metric.ball (center a) (rad a)
          let B := fun a => Metric.closedBall (center a) (rad a)
          ∃ R : H4C2cChosenRefinement Lam J ref U,
            let S := R.object
            let o := outer ∘ ref
            let m := mid ∘ ref
            (∀ a, 0 < rad a ∧ B a ⊆ J.UY (ref a)) ∧
            (∀ a b, S.OY a b = {y ∈ J.OY (ref a) (ref b) |
              y ∈ U a ∧ J.phiY (ref a) (ref b) y ∈ U b}) ∧
            (∀ a, S.UOp a = lift (U a)) ∧
            (∀ a b, S.OOp a b = lift (S.OY a b)) ∧
            (∀ a b c, S.O3Op a b c = lift (S.OY a b ∩ S.OY a c)) ∧
            (∀ a b c d, S.O4Op a b c d = lift (S.OY a b ∩ S.OY a c ∩ S.OY a d)) ∧
            (∀ a b, S.cY a b = J.cY (ref a) (ref b) ∧ S.u1Shift a b = J.u1Shift (ref a) (ref b)) ∧
            (∀ a b, S.phiOp a b = J.phiOp (ref a) (ref b)) ∧
            (∀ a b c, S.COp a b c = J.COp (ref a) (ref b) (ref c)) ∧
            (∀ x a, S.modAct x a = J.modAct x (ref a)) ∧
            (∀ x a b, S.tauMod x a b = J.tauMod x (ref a) (ref b)) ∧
            (∀ a, lift (B a) ⊆ X (o a) (m a)) ∧
            (∀ a b c d e f, (S.OY a b).Nonempty → (S.OY a c).Nonempty →
              (S.OY a d).Nonempty → (S.OY a e).Nonempty → (S.OY a f).Nonempty →
              (lift (B a) ⊆ Gg (m a) (m b) (m c) (o a) (o b) (o c)) ∧
              (MapsTo (Ψ (m a) (o a)) (lift (B a)) (Gh (o d) (o e) (o f) (m a) (m b) (m c))) ∧
              (lift (B a) ⊆ Gg (m d) (m e) (m f) (o a) (o b) (o c))) ∧
            ∀ a b c d, (S.OY a b).Nonempty → (S.OY a c).Nonempty → (S.OY a d).Nonempty →
              MapsTo (Ψ (m a) (o a)) (lift (B a)) (I.O4Op (m a) (m b) (m c) (m d))

end ProjectiveTwistorEinsteinGerms.Cards

end
