module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (§5, nine-direction metric): the rational ten-by-ten system of the
nine flat grid covectors and the trace normalization has `nineGridDecoder` as right inverse. -/
def T_5_2_nine_grid_right_inverse : Prop :=
  nineDirectionSystem nineFlatCovectors * nineGridDecoder = 1

end ProjectiveTwistorEinsteinGerms.Cards
