module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4b_family_defs_v1

/-!
# Single-`P` Conditioned Finite Diagrams and Bounded Holomorphic Family Common Domains (`T_2_1_single_P_conditioned_diagrams_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) lifting any single presentation `P`
satisfying `IsP59RepairPresentation P` and `HasSinglePRoundTrip P` to the full Definition 2.1
conditioned finite diagram common-domain and finite Taylor jet package
`HasSinglePConditionedDiagramCommonDomain P`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Any fixed presentation `P` carrying `IsP59RepairPresentation P` and `HasSinglePRoundTrip P`
satisfies the complete Definition 2.1 conditioned finite diagram common-domain and finite Taylor
jet package `HasSinglePConditionedDiagramCommonDomain P`. -/
def T_2_1_single_P_conditioned_diagrams_v1 : Prop :=
  ∀ P : GenerationPresentation, IsP59RepairPresentation P → HasSinglePRoundTrip P →
    HasSinglePConditionedDiagramCommonDomain P

end ProjectiveTwistorEinsteinGerms.Cards

end
