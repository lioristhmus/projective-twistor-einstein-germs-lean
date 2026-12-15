module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Reindexed composition of the two actual quantizers on the entire
target domain of every comparison cell of the same refined atlas.
The classical phase is the canonical identity comparison phase in
the two specified charts, including off-diagonal cells. -/
def T_h_4c2c_fixed_roundtrip_full_domain_operator_map_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ ν : Type} {O : IndependentOperatorTuple ι}
    {I : IndependentOperatorTuple κ} (R : IndependentOperatorTuple ν)
    (outer : ν → ι) (mid : ν → κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym},
    let C := opToCalibratedAffine R
    let e := idCalibratedAffineHom C
    let Φ := opCompPhaseMap O h
    let Ψ := fun c b => opCompPhaseMap I g c b
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    IsIndependentOperatorObjectV2 Lam R →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
    IsCalibratedAffinePhysicalArrow C C rho E phi psi e 1 →
    (∀ a, R.UOp a ⊆ O.UOp (outer a)) →
    (∀ a b, R.phiY a b = O.phiY (outer a) (outer b) ∧ R.cY a b = O.cY (outer a) (outer b)) →
    (∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b}) →
    (∀ a b c, R.O3Op a b c =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b ∩ R.OY a c}) →
    (∀ a b c d, R.O4Op a b c d =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b ∩ R.OY a c ∩ R.OY a d}) →
    (∀ a b q, q ∈ R.OOp b a →
      q ∈ opCompDtgt I O g (mid b) (outer b) ∧
      Ψ (mid b) (outer b) q ∈ opCompDov O I h (outer b) (outer a) (mid b) (mid b) ∧
      Φ (outer b) (mid b) (Ψ (mid b) (outer b) q) = q) →
    let K := fun a b P => l (mid b) (outer b) (k (outer a) (mid b) P)
    h4c2cIsQuantizedOperatorArrow R R rho E phi psi e 1 K ∧
    (∀ a b, Set.EqOn (fun q => Φ (outer a) (mid b) (Ψ (mid b) (outer b) q))
      (opCompPhaseMap R e a b) (opCompDtgt R R e a b)) ∧
    ∃ T, h4c2cHasOperatorOverlapUnits R R e K T

end ProjectiveTwistorEinsteinGerms.Cards

end
