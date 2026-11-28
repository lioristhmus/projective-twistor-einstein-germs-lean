module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Theorem 6.3 (successor normalizations): for every generation presentation `P`, the finite
normalized tuple agrees with the `N`-jet of the analytic normalized tuple as germs at every point
of the stored sky core, whenever the two formal metrics agree coefficientwise
(`LaunchNormalizedJetComparison P`, the third premise of `T_2_4_line223_launch_assembly`). -/
def T_6_3_launch_normalized_jet_comparison : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P → LaunchNormalizedJetComparison P

end ProjectiveTwistorEinsteinGerms.Cards
