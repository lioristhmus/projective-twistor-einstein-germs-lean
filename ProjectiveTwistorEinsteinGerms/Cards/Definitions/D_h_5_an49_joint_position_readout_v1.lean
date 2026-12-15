module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

abbrev H5PositionArg (k : ℕ) := (GenerationParam k × ℂ) × (MPt × (ℂ × ℂ))

/-- The actual fixed physical hit with the angular coordinates of
`IsPushedForwardSkies`. Its last two coordinates are speed and physical time. -/
def h5AN49PhysicalPositionHit {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (i : K5Chart) (u : H5PositionArg k) :
    P9Pt × ℂ × ℂ :=
  let x := storedEval (B.Y u.1.1 u.1.2) true u.2.1
  skyBranch (W.frame u.1.1 u.1.2) (W.geodesic u.1.1 u.1.2)
    W.timeRadius W.chartRadius x (P.physicalChart i) (-u.2.2.1,-u.2.2.2)

def h5AN49PositionPoint {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (i : K5Chart) (u : H5PositionArg k) : P9Pt :=
  storedMoser (B.Y u.1.1 u.1.2) i true (h5AN49PhysicalPositionHit P W B i u).1

def h5AN49PositionClock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (i : K5Chart) (u : H5PositionArg k) : ℂ :=
  let hit := h5AN49PhysicalPositionHit P W B i u
  an20ChartUnit (B.Y u.1.1 u.1.2) i (h5AN49PositionPoint P W B i u) *
    (-(hit.2.2 * hit.2.1))

end ProjectiveTwistorEinsteinGerms.Cards
end
