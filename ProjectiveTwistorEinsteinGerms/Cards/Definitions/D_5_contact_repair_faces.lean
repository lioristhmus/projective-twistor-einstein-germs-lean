module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cech_square
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech_split

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- NN, SN, NS, SS, the order of the two contour splittings. -/
def contactRepairFaceNumber (s : P1P1Chart) : Fin 4 := wChartNumber s.swap

abbrev contactRepairNN : P1P1Chart := (false,false)

abbrev contactRepairSN : P1P1Chart := (true,false)

abbrev contactRepairNS : P1P1Chart := (false,true)

abbrev contactRepairSS : P1P1Chart := (true,true)

/-- The nonzero increasing edges of the first fixed contraction of C.1.
Each is written in its own source chart, with both contact-line weights. -/
def contactRepairNativeEdges (r : ℝ)
    (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) :
    P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
  let F := fun x w => c contactRepairNN contactRepairNS contactRepairSS (x,w) - c contactRepairNN contactRepairSN contactRepairSS (x,w)
  let N := fun x y => p1LaurentNorth r (F x) y
  fun i j p => match i,j with
    | (false,false),(true,false) => N p.1 p.2
    | (false,true),(true,true) => p.2 ^ 2 * p1LaurentSouth r (F p.1) p.2
    | (true,false),(false,true) => p.1 * (c contactRepairNN contactRepairSN contactRepairNS (p.1⁻¹,p.2) - N p.1⁻¹ p.2)
    | (false,false),(true,true) => N p.1 p.2 - c contactRepairNN contactRepairSN contactRepairSS p
    | _,_ => 0

end ProjectiveTwistorEinsteinGerms.Cards
