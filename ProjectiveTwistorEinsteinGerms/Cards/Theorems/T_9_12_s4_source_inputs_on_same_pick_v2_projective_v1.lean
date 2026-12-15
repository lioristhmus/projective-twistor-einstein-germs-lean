module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v1_payload_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude

/-- S4 (4b) consumes the source and independent-domain inputs of the
same named P and pick of the original correspondence. This projection
does not construct a second source selection or conclude S4. -/
def T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
    D_9_12_v1_payload_at_v1_projective_v1 P pick →
    IsP59RepairPresentation P ∧ HasSinglePRoundTrip P ∧
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) ∧
    HasSameRootedIndependentCounit P pick

end ProjectiveTwistorEinsteinGerms.Cards
end
