module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_polarized_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude

/-- Internal auxiliary card (§5, direction-chart change in `T_Q`): if `x, mid ∈ A_{n+1}` agree
after restriction to `A_n`, then `x - mid` is the highest displacement
`(sign s · c) • h` with `c = sign s · jetCoeff (n+1) (x - mid) (n+1)`. -/
def T_5_finite_polarized_displacement : Prop :=
  ∀ (n : ℕ) (s : Bool) (x mid : JetAlgebra (n+1)), restriction n x = restriction n mid →
    (let c := polarizedFrameSign s * jetCoeff (n+1) (x-mid) (n+1)
    x-mid = (polarizedFrameSign s * c) • highestGenerator n)

end ProjectiveTwistorEinsteinGerms.Cards
