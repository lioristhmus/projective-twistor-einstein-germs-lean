module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- The module comparison on a compatible non-diagonal round-trip window,
using the same normalized unit as the operator comparison. The input
module equalities are the selected forward overlap descent, return
semilinearity, and diagonal counit for the very same tables. -/
def T_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1 : Prop :=
  ∀ {ι κ : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym)
    (T : ι → ι → κ → κ → F1ZSym)
    (F : ι → κ → OpModSec → OpModSec) (G : κ → ι → OpModSec → OpModSec),
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cHasOperatorOverlapUnits O I h k T →
    ∀ (i b : ι) (j : κ) (V W : Set F1PhasePt) (U_s U_m U_b : Set ((ℂ × ℂ) × ℂ)) (P : F1ZSym),
      OpModOvPair O 0 b i U_s U_b →
      OpModDomLiftsInto I 0 j V U_m → OpModDomLiftsInto O 0 b W U_b →
      V ⊆ I.O3Op j j j → V ⊆ opCompDov O I h b i j j →
      W ⊆ opCompDtgt I O g j b → Set.MapsTo (opCompPhaseMap I g j b) W V →
      f1IsSheafLocalOpMap (I.UOp j) (opCompDtgt I O g j b) (l j b) (opCompPhaseMap I g j b) →
      f1ZIsAnalytic 0 W P →
      (∀ d v, opModIsAnalytic d U_s v → opModIsAnalytic d U_m (F i j v)) →
      (∀ d v, opModIsAnalytic d U_b v → opModIsAnalytic d U_m (F b j v)) →
      (∀ d v, opModIsAnalytic d U_m v → opModIsAnalytic d U_b (G j b v)) →
      (∀ d v w, opModIsAnalytic d U_m v → opModIsAnalytic d U_m w →
        opModEqOn U_m v w → opModEqOn U_b (G j b v) (G j b w)) →
      (∀ d v, opModIsAnalytic d U_s v →
        opModEqOn U_m (F b j (O.tauMod 0 b i v))
          (I.modAct 0 j (T b i j j) (I.tauMod 0 j j (F i j v)))) →
      (∀ m d X v, f1ZIsAnalytic m V X → opModIsAnalytic d U_m v →
        opModEqOn U_b (G j b (I.modAct 0 j X v)) (O.modAct 0 b (l j b X) (G j b v))) →
      (∀ d v, opModIsAnalytic d U_b v →
        opModEqOn U_b (G j b (F b j v)) (O.modAct 0 b P v)) →
      let S := f1ZProd 0 0 (f1ZAdjoint 0 (I.COp j j j)) (f1ZAdjoint 0 (T b i j j))
      let U := f1ZProd 0 0 (l j b S) P
      ∀ d v, opModIsAnalytic d U_s v →
        opModEqOn U_b (G j b (F i j v)) (O.modAct 0 b U (O.tauMod 0 b i v))

end ProjectiveTwistorEinsteinGerms.Cards

end
