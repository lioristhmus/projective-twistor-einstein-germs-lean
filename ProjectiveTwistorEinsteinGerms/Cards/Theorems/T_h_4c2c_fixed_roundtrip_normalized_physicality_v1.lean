module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Transfer physicality to the same round-trip maps and descent units on a
saturated finite presentation when their comparison with the identity is
implemented by normalized units on the whole phase and module overlaps. -/
def T_h_4c2c_fixed_roundtrip_normalized_physicality_v1 : Prop :=
  ∀ {Lam : ℂ} {ν : Type} (R : IndependentOperatorTuple ν)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (K : ν → ν → F1ZSym → F1ZSym) (T : ν → ν → ν → ν → F1ZSym)
    (M : ν → ν → OpModSec → OpModSec) (U : ν → ν → F1ZSym),
    let e := idCalibratedAffineHom (opToCalibratedAffine R)
    let c : OpPhysicalComparison ν ν := ⟨e,1,K,T,M⟩
    IsIndependentOperatorObjectV2 Lam R →
    h4c2cIsQuantizedOperatorArrow R R rho E phi psi e 1 K → h4c2cHasOperatorOverlapUnits R R e K T →
    IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) →
    (∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b}) →
    (∀ a b, opCompDtgt R R e a b = R.OOp b a) →
    (∀ a b, g5IsNormalizedUnitary (R.OOp b a) (U a b)) →
    (∀ a b Us Ut, IsOpen Us → f1IsConic Us → Us ⊆ R.UOp a →
      IsOpen Ut → f1IsConic Ut → Ut ⊆ opCompDtgt R R e a b → MapsTo (opCompPhaseMap R e a b) Ut Us →
      ∀ m P, f1ZIsAnalytic m Us P → f1ZEqOn Ut (K a b P) (g5Ad (U a b) m (R.phiOp b a P))) →
    (∀ a b Ws Wt, OpCompModPair R R e a b Ws Wt → ∀ d v, opModIsAnalytic d Ws v →
      opModEqOn Wt (M a b v) (R.modAct 0 b (U a b) (R.tauMod 0 b a v))) →
    (∀ a a' b b', f1ZEqOn (opCompDov R R e a a' b b')
      (f1ZProd 0 0 (T a a' b b') (R.phiOp b b' (U a' b')))
      (f1ZProd 0 0 (U a b) ((h4IdOpComparison R 1).TOp a a' b b'))) →
    IsOpPhysicalComparisonV2 R R rho E phi psi c

end ProjectiveTwistorEinsteinGerms.Cards

end
