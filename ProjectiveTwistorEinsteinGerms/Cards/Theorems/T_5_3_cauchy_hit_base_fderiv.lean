module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The derivative of the actual affine cut coordinates is the same
linear coordinate extraction used by the Hilbert form. -/
def T_5_3_cauchy_hit_base_fderiv : Prop :=
  ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
    (HasFDerivAt (hitBase c) (ContinuousLinearMap.pi (fun j : Index => hitCoordCLM c j)) w)

end ProjectiveTwistorEinsteinGerms.Cards
