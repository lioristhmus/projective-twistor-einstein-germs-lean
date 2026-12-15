module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_affine_lift

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The prescribed affine torsor has exactly one holomorphic lift of the
original compact central sky. The lift satisfies the original point maps. -/
def T_d_7_raw_central_affine_lift : Prop :=
  ∀ (ι : Type) (seed : RawCentralContactSeed ι) (A : RawAffineCocycle seed),
    ∃! τ : Bool → Bool → (ℂ × ℂ) → ι → ℂ, A.IsCentralLift τ

end ProjectiveTwistorEinsteinGerms.Cards
