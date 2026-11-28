module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_resolution
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- North/south frames of the tautological spinor line at coordinate z. -/
def wSpin (s : Bool) (z : ℂ) (i : Fin 2) : ℂ :=
  if (i = 0) = (s = false) then 1 else z

/-- Rank-one tangent vector in the normalized spinor frames of the product chart. -/
def wNullFrame (s : P1P1Chart) (p : ℂ × ℂ) (i : Index) : ℂ :=
  wSpin s.1 p.1 i.1 * wSpin s.2 p.2 i.2

/-- The normalized pivot of the local frame. -/
def wPivot (s : P1P1Chart) : Index :=
  (if s.1 then 1 else 0, if s.2 then 1 else 0)

end ProjectiveTwistorEinsteinGerms.Cards
