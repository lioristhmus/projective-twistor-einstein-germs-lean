module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4b_family_defs_v1

/-!
# Single-`P` Lorentz-Real and Pure-Chiral Family Common Domains (`T_2_1_single_P_real_and_chiral_families_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) deriving both the Lorentz-real bounded
real-analytic family common-domain package (`HasSinglePLorentzRealFamilyCommonDomain P`) and the
pure-chiral bounded holomorphic family alignment package (`HasSinglePChiralAxisFamilyAlignment P`)
on any single fixed presentation `P` carrying `HasSinglePRoundTrip P` and
`HasSinglePConditionedDiagramCommonDomain P`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For any single presentation `P` satisfying `IsP59RepairPresentation P`,
`HasSinglePRoundTrip P`, and `HasSinglePConditionedDiagramCommonDomain P`, both the Lorentz-real
family common-domain package and the pure-chiral axis family alignment package hold for `P`. -/
def T_2_1_single_P_real_and_chiral_families_v1 : Prop :=
  ∀ P : GenerationPresentation, IsP59RepairPresentation P → HasSinglePRoundTrip P →
    HasSinglePConditionedDiagramCommonDomain P →
    HasSinglePLorentzRealFamilyCommonDomain P ∧ HasSinglePChiralAxisFamilyAlignment P

end ProjectiveTwistorEinsteinGerms.Cards

end
