module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Construction debt of §6.3: for every direct Cartan witness of a generation input there are
formal spatial Taylor jets of its metric at every amplitude order
(`DirectCartanTaylorConstruction` of `D_2_4_assembly_interfaces_v1`). -/
def T_6_3_direct_cartan_taylor_construction : Prop :=
  DirectCartanTaylorConstruction

end ProjectiveTwistorEinsteinGerms.Cards
