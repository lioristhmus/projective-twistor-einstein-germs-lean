module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# Unconditional `N = 0` First-Lift Stage Bridge (`FT14FirstLiftStageBridge`)

Statement card asserting `ft14_firstLiftStage_of_invariant`: from `IsGenerationInput a`,
`p ∈ a.base`, and `IsFT14MoserStageInvariant P a p C₀ R₀`, constructs the exact `N = 0`
unrepaired first-lift stage satisfying `FT13FirstLiftStage P (a.input p) C₀`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft14_first_lift_stage_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k},
    IsGenerationInput a →
    ∀ {p : GenerationParam k}, p ∈ a.base →
    ∀ (C₀ : GenerationStage 0) (R₀ : SourceStageReadout),
    IsFT14MoserStageInvariant P a p C₀ R₀ →
    FT13FirstLiftStage P (a.input p) C₀

end ProjectiveTwistorEinsteinGerms.Cards
