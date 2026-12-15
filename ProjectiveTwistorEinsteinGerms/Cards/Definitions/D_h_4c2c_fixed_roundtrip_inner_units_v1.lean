module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_roundtrip_phase_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normalized unit implementing an identity-phase composite on the
specified analytic domain, with the same coordinate uniqueness from F.8. -/
def h4IsRoundtripUnitOnV1 (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym) (P : F1ZSym) : Prop :=
  f1ZIsAnalytic 0 U P ∧ f1ZIsAnalytic 0 U (f1ZAdjoint 0 P) ∧
  f1FirstUnitClass U P ∧
  f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧
  f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne ∧
  f1ZEqOn U (f1ZAdjoint 0 P) (f1NormUnitInv P) ∧
  (∀ V : Set F1PhasePt, IsOpen V → f1IsConic V → V ⊆ U →
    ∀ m S, f1ZIsAnalytic m V S →
      f1ZEqOn V (ψ S) (f1ZProd m 0 (f1ZProd 0 m P S) (f1ZAdjoint 0 P))) ∧
  ∀ Q, f1ZIsAnalytic 0 U Q → f1FirstUnitClass U Q →
    (∀ i : Fin 3, f1ZEqOn U (ψ (f1ZCoordY i))
      (f1ZProd 0 0 (f1ZProd 0 0 Q (f1ZCoordY i)) (f1NormUnitInv Q))) →
    f1ZEqOn U Q P

end ProjectiveTwistorEinsteinGerms.Cards

end
