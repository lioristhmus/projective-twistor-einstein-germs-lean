module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- The normalized pair operator units and the two retained associators on the
whole specified pair and triple domains of the same physical comparison. -/
def h4c2cHasOperatorOverlapUnits {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (k : ι → κ → F1ZSym → F1ZSym) (T : ι → ι → κ → κ → F1ZSym) : Prop :=
  (∀ i1 i2 j1 j2,
    let D := opCompDov O1 O2 h i1 i2 j1 j2
    f1ZIsAnalytic 0 D (T i1 i2 j1 j2) ∧ f1FirstUnitClass D (T i1 i2 j1 j2) ∧
    f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 (T i1 i2 j1 j2)) (T i1 i2 j1 j2)) f1ZOne ∧
    f1ZEqOn D (f1ZProd 0 0 (T i1 i2 j1 j2) (f1ZAdjoint 0 (T i1 i2 j1 j2))) f1ZOne ∧
    ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O1.UOp i2 →
      IsOpen Vt → f1IsConic Vt → Vt ⊆ D →
      Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) Vt Vs →
      ∀ m P, f1ZIsAnalytic m Vs P →
        f1ZEqOn Vt (k i1 j1 (O1.phiOp i1 i2 P))
          (f1ZProd m 0 (f1ZProd 0 m (T i1 i2 j1 j2) (O2.phiOp j1 j2 (k i2 j2 P))) (f1ZAdjoint 0 (T i1 i2 j1 j2)))) ∧
  ∀ i1 i2 i3 j1 j2 j3,
    g5SatisfiesBothAssocDescent (opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3)
      (k i1 j1) (O2.phiOp j1 j2)
      (T i1 i2 j1 j2) (T i2 i3 j2 j3) (T i1 i3 j1 j3)
      (O2.COp j1 j2 j3) (O1.COp i1 i2 i3)

end ProjectiveTwistorEinsteinGerms.Cards

end
