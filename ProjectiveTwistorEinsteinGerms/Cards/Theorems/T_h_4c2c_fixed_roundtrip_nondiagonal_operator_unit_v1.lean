module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- On a specified common active conic window, a route through the actual
intermediate chart (j) compares the opposite operator composite from (i)
to (b) with the canonical identity representative `O.phiOp b i`.
The implementing unit uses the original forward overlap unit, the actual
intermediate diagonal associator, and the given return unit at (b). -/
def T_h_4c2c_fixed_roundtrip_nondiagonal_operator_unit_v1 : Prop :=
  ∀ {ι κ : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym)
    (T : ι → ι → κ → κ → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    (∀ i j, f1IsSheafLocalOpMap (O.UOp i) (opCompDtgt O I h i j) (k i j) (opCompPhaseMap O h i j)) →
    (∀ j i, f1IsSheafLocalOpMap (I.UOp j) (opCompDtgt I O g j i) (l j i) (opCompPhaseMap I g j i)) →
    h4c2cHasOperatorOverlapUnits O I h k T →
    ∀ (i b : ι) (j : κ) (U V W A : Set F1PhasePt) (P : F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ O.UOp i →
      IsOpen V → f1IsConic V → V ⊆ I.O3Op j j j →
      V ⊆ opCompDov O I h b i j j → V ⊆ opCompDtgt O I h i j → V ⊆ opCompDtgt O I h b j →
      IsOpen W → f1IsConic W → W ⊆ O.OOp b i → W ⊆ opCompDtgt I O g j b →
      W ⊆ A → h4IsRoundtripUnitOnV1 A (l j b ∘ k b j) P →
      Set.MapsTo (opCompPhaseMap O h i j) V U →
      Set.MapsTo (opCompPhaseMap O h b j) V W →
      Set.MapsTo (opCompPhaseMap I g j b) W V →
      Set.MapsTo (f1ContactSymplect (O.phiY b i) (O.cY b i)) W U →
      let S := f1ZProd 0 0 (f1ZAdjoint 0 (I.COp j j j)) (f1ZAdjoint 0 (T b i j j))
      let G := f1ZProd 0 0 (l j b S) P
      g5IsNormalizedUnitary W G ∧
      ∀ m X, f1ZIsAnalytic m U X →
        f1ZEqOn W (l j b (k i j X)) (g5Ad G m (O.phiOp b i X))

end ProjectiveTwistorEinsteinGerms.Cards

end
