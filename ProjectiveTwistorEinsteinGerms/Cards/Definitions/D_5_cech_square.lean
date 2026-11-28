module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Order of the product charts NN, NS, SN, SS used to enumerate faces. -/
def wChartNumber : P1P1Chart → Fin 4
  | (false,false) => 0
  | (false,true) => 1
  | (true,false) => 2
  | (true,true) => 3

/-- The product chart with the specified number. -/
def wChartAt : Fin 4 → P1P1Chart := ![(false,false),(false,true),(true,false),(true,true)]

end ProjectiveTwistorEinsteinGerms.Cards
