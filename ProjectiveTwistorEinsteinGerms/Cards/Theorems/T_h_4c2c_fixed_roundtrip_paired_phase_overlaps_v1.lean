module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- On matched contact refinements with the same labels, chart transitions
of both refinements represent the same two actual points under the known
inverse phases. Reserving the old middle parents at those same images
saturates the middle atlas through quadruple overlaps. -/
def T_h_4c2c_fixed_roundtrip_paired_phase_overlaps_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ ν : Type} {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    (R S : IndependentOperatorTuple ν) (outer : ν → ι) (mid : ν → κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym},
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    IsIndependentOperatorObjectV2 Lam R → IsIndependentOperatorObjectV2 Lam S →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
    let L := fun W : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ W}
    let H := fun a => opCompPhaseMap I g (mid a) (outer a)
    let G := fun a => opCompPhaseMap O h (outer a) (mid a)
    (∀ a, L (R.UY a) ⊆ opCompDtgt I O g (mid a) (outer a) ∧
      L (S.UY a) ⊆ opCompDtgt O I h (outer a) (mid a) ∧
      MapsTo (H a) (L (R.UY a)) (L (S.UY a)) ∧ MapsTo (G a) (L (S.UY a)) (L (R.UY a)) ∧
      (∀ q ∈ L (S.UY a), H a (G a q) = q)) →
    (∀ a b, R.OY a b = {x ∈ O.OY (outer a) (outer b) |
      x ∈ R.UY a ∧ O.phiY (outer a) (outer b) x ∈ R.UY b} ∧
      R.phiY a b = O.phiY (outer a) (outer b)) →
    (∀ a b, S.OY a b = {y ∈ I.OY (mid a) (mid b) |
      y ∈ S.UY a ∧ I.phiY (mid a) (mid b) y ∈ S.UY b} ∧
      S.phiY a b = I.phiY (mid a) (mid b)) →
    (∀ a b, S.OOp a b = {q ∈ I.OOp (mid a) (mid b) | f1PhaseToContact q ∈ S.OY a b}) →
    (∀ a b c, S.O3Op a b c = {q ∈ I.O3Op (mid a) (mid b) (mid c) |
      q ∈ S.OOp a b ∧ f1ContactSymplect (S.phiY a b) (S.cY a b) q ∈ S.OOp b c ∧
      q ∈ S.OOp a c}) →
    (∀ a b c d, S.O4Op a b c d = {q ∈ I.O4Op (mid a) (mid b) (mid c) (mid d) |
      q ∈ S.O3Op a b c ∧ q ∈ S.O3Op a c d ∧ q ∈ S.O3Op a b d ∧
      f1ContactSymplect (S.phiY a b) (S.cY a b) q ∈ S.O3Op b c d}) →
    (∀ a b, (R.OY a b).Nonempty →
      MapsTo (H a) (L (R.UY a)) (I.OOp (mid a) (mid b))) →
    (∀ a b c, (R.OY a b).Nonempty → (R.OY a c).Nonempty →
      MapsTo (H a) (L (R.UY a)) (I.O3Op (mid a) (mid b) (mid c))) →
    (∀ a b c d, (R.OY a b).Nonempty → (R.OY a c).Nonempty → (R.OY a d).Nonempty →
      MapsTo (H a) (L (R.UY a)) (I.O4Op (mid a) (mid b) (mid c) (mid d))) →
    (∀ a b q q', q ∈ L (R.UY a) → q' ∈ L (R.UY b) →
      AtlasSame R.OY R.phiY (a,f1PhaseToContact q) (b,f1PhaseToContact q') →
      AtlasSame S.OY S.phiY (a,f1PhaseToContact (H a q)) (b,f1PhaseToContact (H b q'))) ∧
    (∀ a b q q', q ∈ L (S.UY a) → q' ∈ L (S.UY b) →
      AtlasSame S.OY S.phiY (a,f1PhaseToContact q) (b,f1PhaseToContact q') →
      AtlasSame R.OY R.phiY (a,f1PhaseToContact (G a q)) (b,f1PhaseToContact (G b q'))) ∧
    (∀ a b, S.OOp a b = L (S.OY a b)) ∧
    (∀ a b c, S.O3Op a b c = L (S.OY a b ∩ S.OY a c)) ∧
    ∀ a b c d, S.O4Op a b c d = L (S.OY a b ∩ S.OY a c ∩ S.OY a d)

end ProjectiveTwistorEinsteinGerms.Cards

end
