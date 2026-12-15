module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Incidence coordinates on one actual chart in a family of calibrated affine objects. -/
def h1RayIncidenceCoord {E ι : Type} (C : E → CalibratedAffineTuple ι)
    (a b : Bool) (i : ι) (s : E) (v : MPt × (ℂ × ℂ)) : Fin 5 → ℂ :=
  atlasCoord (C s).phi ((C s).Q v.1 a b v.2) i

/-- The original affine section in the same chart and incidence coordinates. -/
def h1RayAffineCoord {E ι : Type} (C : E → CalibratedAffineTuple ι)
    (a b : Bool) (i : ι) (s : E) (v : MPt × (ℂ × ℂ)) : ℂ :=
  (C s).tau v.1 a b v.2 i

end ProjectiveTwistorEinsteinGerms.Cards

end
