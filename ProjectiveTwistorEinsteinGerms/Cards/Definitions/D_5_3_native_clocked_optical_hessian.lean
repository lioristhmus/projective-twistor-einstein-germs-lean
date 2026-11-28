module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Native angular Hessian along the same clocked auxiliary point, at the
angle read from the source ray. The angle is constant in the ray time. -/
def nativeClockedOpticalHessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × (MPt × K5Dir) → ℂ) (X : E × ℂ → MPt)
    (angle : E → K5Dir) (u : E × ℂ) : Fin 2 → Fin 2 → ℂ :=
  nativeAngleHessian (fun q => G (u.1,X u,q)) (angle u.1)

end ProjectiveTwistorEinsteinGerms.Cards
