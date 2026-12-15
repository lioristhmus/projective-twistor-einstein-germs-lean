module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_raw_reference_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The fixed linear π reference on all raw representatives. It is local on
every open window and recovers the original finite formula on filtered
termwise analytic symbols, for every witness of the upper order. -/
def T_h_5_pi_raw_reference_v1 : Prop :=
  (∀ P Q, h5PiRefRaw (f1ZAdd P Q) = f1ZAdd (h5PiRefRaw P) (h5PiRefRaw Q)) ∧
  (∀ c P, h5PiRefRaw (f1ZSmul c P) = f1ZSmul c (h5PiRefRaw P)) ∧
  (∀ U : Set F1PhasePt, IsOpen U → ∀ P Q, f1ZEqOn U P Q →
    f1ZEqOn {q | h5PiRefPhase q ∈ U} (h5PiRefRaw P) (h5PiRefRaw Q)) ∧
  (∀ U : Set F1PhasePt, ∀ m P, f1ZIsFormalAnalytic m U P →
    f1ZEqOn {q | h5PiRefPhase q ∈ U} (h5PiRefRaw P) (h5PiRefOp m P))

end ProjectiveTwistorEinsteinGerms.Cards
end
