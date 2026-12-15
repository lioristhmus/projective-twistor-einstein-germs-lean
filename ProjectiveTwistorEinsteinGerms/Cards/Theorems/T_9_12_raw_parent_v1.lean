module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_raw_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- One metric per original presentation works simultaneously on all
supplied point parents and for all prescribed frames. On each such parent
it agrees with every other reading of the original vertical pairing wherever
both are defined, including a local parent at any other mark or frame.
No property of the metric outside the supplied parents is asserted. -/
def T_9_12_raw_parent_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι},
    IsIndependentOperatorObjectV2 Λ O →
    ∃ g : MetricField, ∀ (x : MPt) (Z : Set MPt) (e : MPt ≃L[ℂ] MPt),
      Thm912RawParentV1 O x Z e →
      Thm912LocalParentV1 O x Z g e ∧
      (∀ (Z' : Set MPt) (g' : MetricField),
        (∀ y ∈ Z', Thm912PairingInFrameV1 (opToCalibratedAffine O) y 1 (g' y)) →
        EqOn g g' (Z ∩ Z')) ∧
      ∀ (x' : MPt) (Z' : Set MPt) (g' : MetricField) (e' : MPt ≃L[ℂ] MPt),
        Thm912LocalParentV1 O x' Z' g' e' → EqOn g g' (Z ∩ Z')

end ProjectiveTwistorEinsteinGerms.Cards
end
