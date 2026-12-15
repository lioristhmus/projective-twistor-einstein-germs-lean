module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- On the same compatible fine window, the identity on actual representatives
identifies the two degree-zero quotients. The root coordinate on the fine
quotient is pulled back from the original calibration. -/
def T_h_1_refined_root_quotient_v1 : Prop :=
  ∀ {ι κ : Type} [Fintype κ] (O : IndependentOperatorTuple ι)
    (R : IndependentOperatorTuple κ) (ref : κ → ι) (x : MPt),
    IsHoloAtlas 5 O.UY O.OY O.phiY →
    IsOpFiniteRefinementV2 O R ref → h4IsOpRefinementNear O R ref x →
    ∀ (a : κ) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ),
      OpModDomLiftsInto R x a U W → ∀ hp : p ∈ W,
      ∃ (hCoarse : OpModDomLiftsInto O x (ref a) U W)
        (e : H1SymbolFiber R x a U W p ≃ H1SymbolFiber O x (ref a) U W p),
        h1SymbolSkyLift R x a p = h1SymbolSkyLift O x (ref a) p ∧
        (∀ v : H1SymbolSection W, e (Quot.mk _ v) = Quot.mk _ v) ∧
        (∀ v : H1SymbolSection W, e.symm (Quot.mk _ v) = Quot.mk _ v) ∧
        ∀ (K : H1GradedRootCalibrationV1 O) (hx : x ∈ K.base),
          ∃ read : H1SymbolFiber R x a U W p → ℂ,
            read = (K.chart x hx (ref a) U W p hCoarse hp).rootRead ∘ e ∧
            ∀ v : H1SymbolSection W,
              read (Quot.mk _ v) =
                (K.chart x hx (ref a) U W p hCoarse hp).rootRead (Quot.mk _ v)

end ProjectiveTwistorEinsteinGerms.Cards

end
