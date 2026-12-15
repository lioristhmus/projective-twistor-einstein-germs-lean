module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Existence of a controlled local chart clock for a given central sky graph,
radius bound `R > 1`, and open conic phase parent `U` containing the reference axis. -/
def T_h_3_actual_chart_clock_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ}
    {i : ι} (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (R : ℝ) (U : Set F1PhasePt),
    1 < R → IsOpen U → f1IsConic U → U ⊆ f1ConicSector → h4ReferenceSkyPhaseV1 0 1 ∈ U →
    Nonempty (H3ActualChartClockV1 G R U)

end ProjectiveTwistorEinsteinGerms.Cards
