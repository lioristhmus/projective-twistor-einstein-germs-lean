module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_actual_affine_lift_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set
open scoped Matrix

/-- The actual contact Kodaira covector in the original coordinate directions. -/
def h1SkyKodRowV1 {E ι : Type} (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (a b : Bool) (i : ι) (p : E × (ℂ × ℂ)) (k : Index) : ℂ :=
  skyKod (C p.1).phi (C p.1).alpha (C p.1).Q (site p.1) (Pi.single k (1 : ℂ)) a b p.2 i

/-- The four original chart labels at the four corners, with the affine
coordinates of each corner equal to zero in its own angular chart. -/
def h1SkyKodCornersV1 {E ι : Type} (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (corner : Index → ι) (s : E) : Matrix Index Index ℂ :=
  fun j => h1SkyKodRowV1 C site (decide (j.1 = 1)) (decide (j.2 = 1)) (corner j) (s, (0,0))

/-- The reference covector is evaluated at the actual point (1,1) of the north-north chart. -/
def h1SkyKodReferenceV1 {E ι : Type} (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (ref : ι) (s : E) : Index → ℂ :=
  h1SkyKodRowV1 C site false false ref (s,(1,1))

/-- A frame normalized by the chosen reference. The ratio at the constant Segre monomial
equals the reading of the inverse of diag(ell R⁻¹) R. -/
def h1FivePointSkyPolarV1 {E ι : Type} (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (corner : Index → ι) (ref : ι)
    (a b : Bool) (i : ι) (p : E × (ℂ × ℂ)) : ℂ :=
  let R := h1SkyKodCornersV1 C site corner p.1
  let k := (p1Hat a,p1Hat b)
  ((h1SkyKodRowV1 C site a b i p) ᵥ* R⁻¹) k /
    ((h1SkyKodReferenceV1 C site ref p.1) ᵥ* R⁻¹) k

end ProjectiveTwistorEinsteinGerms.Cards

end
