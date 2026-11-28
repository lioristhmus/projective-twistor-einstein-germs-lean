module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The `j`-th column of a frame field along the radial line through `x`. -/
def radialFrameColumn (E : Point → Matrix Index Index ℂ) (x : Point) (j : Index)
    (t : ℂ) : Point :=
  fun m => E (t • x) m j

/-- The connection of `g` at `y` contracted with the direction `x`, as a linear operator. -/
def radialConnectionOperator (g : MetricField) (x y : Point) : Point →L[ℂ] Point :=
  ∑ a : Index, ∑ b : Index, ∑ m : Index,
    (connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m * x a) •
      (ContinuousLinearMap.proj b).smulRight (Pi.single m (1 : ℂ))

end ProjectiveTwistorEinsteinGerms.Cards
