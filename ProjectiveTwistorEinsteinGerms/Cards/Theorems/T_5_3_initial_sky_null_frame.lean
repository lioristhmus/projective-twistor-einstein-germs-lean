module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- On each marked projective spin chart, its actual null generator
extends to a normalized null frame for the given metric at the basepoint. -/
def T_5_3_initial_sky_null_frame : Prop :=
  ∀ (M A : Matrix Index Index ℂ), A.transpose*M*A = metric →
    ∀ (c : Bool × Bool) (z : ℂ × ℂ), ∃ B : Matrix Index Index ℂ,
      B.col (0,0) = A.mulVec (nullDir c z) ∧ B.det ≠ 0 ∧
      B.transpose*M*B =
        Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0)

end ProjectiveTwistorEinsteinGerms.Cards
