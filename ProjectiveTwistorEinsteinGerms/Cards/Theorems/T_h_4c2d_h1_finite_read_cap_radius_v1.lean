module

public import Mathlib.Topology.MetricSpace.Thickening
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology Metric

/-- Before making any cells, bound every later closed ball in a finite list of
old chart images by one positive radius. Empty chart cores are harmless. -/
def T_h_4c2d_h1_finite_read_cap_radius_v1 : Prop :=
  ∀ {ι Y X : Type} [Fintype ι] [TopologicalSpace Y] [MetricSpace X]
    (K : ι → Set Y) (U : ι → Set X) (read : ι → Y → X),
    (∀ i, IsCompact (K i)) → (∀ i, IsOpen (U i)) →
    (∀ i, ContinuousOn (read i) (K i)) →
    (∀ i, MapsTo (read i) (K i) (U i)) →
    ∃ δ > (0 : ℝ), ∀ i s, s ∈ K i → ∀ r ≤ δ, closedBall (read i s) r ⊆ U i

end ProjectiveTwistorEinsteinGerms.Cards
end
