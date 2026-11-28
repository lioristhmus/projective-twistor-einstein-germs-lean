module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Pull back the base of the incidence by `F`. The atlas, its contact and bundle
data, and the two angular labels in each sky are read in their original charts. -/
def rayBasePullback {ι : Type} (F : MPt → MPt) (S : RayTuple ι) : RayTuple ι :=
  match S with
  | (U, O, φ, α, c, Q, G, H, I, Y, T) =>
    (U, O, φ, α, c, fun x => Q (F x), G, H, I, Y, T)

/-- Coefficients of the pullback of the reconstructed connection. -/
def rayPullbackConnection (F : MPt → MPt)
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
  fun x l k => (A (F x) l k).comp (fderiv ℂ F x)

end ProjectiveTwistorEinsteinGerms.Cards
