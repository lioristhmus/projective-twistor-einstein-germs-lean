module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The distinguished nonzero momentum, in the original coordinates when
`target = false` and pulled back by the π cotangent lift when `target = true`. -/
def h5LaurentMomentum (target : Bool) (q : F1PhasePt) : ℂ :=
  if target then q.1 2 * q.2 0 else q.2 0

/-- One homogeneous Laurent monomial in the distinguished momentum. -/
def h5LaurentSymbol (target : Bool) (e : ℤ) : F1DropSym :=
  f1DropQ0 fun q => h5LaurentMomentum target q ^ e

/-- Pure normal-symbol derivative in the indicated source coordinate. -/
def h5MomentumSymbol (i : Fin 3) : F1DropSym :=
  f1DropQ0 fun q => q.2 i

end ProjectiveTwistorEinsteinGerms.Cards
end
