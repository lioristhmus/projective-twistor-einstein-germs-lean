module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_physical_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Filter
open scoped Topology

/-- A prescribed chartwise refinement reads both parts of the same calibrated
incidence in the parent coordinates. Its physical vertical generator is unchanged
for the same physical metric in these coordinates. -/
def T_h_5_refined_vertical_incidence_v1 : Prop :=
  ∀ {ι κ : Type} [Fintype κ] (C : CalibratedAffineTuple ι) (C' : CalibratedAffineTuple κ)
    (ref : κ → ι) (g : MetricField),
    IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
    IsSkyIncidence C'.U C'.O C'.phi C'.alpha C'.c C'.Q →
    h4IsCalibratedAffineFiniteRefinement C C' ref →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (q : ℂ × ℂ) (i : κ),
      AtlasInChart C'.O (C'.Q x a b q) i →
      AtlasInChart C.O (C.Q x a b q) (ref i) ∧
      h5IncidencePoint C' a b i =ᶠ[𝓝 (x,q)] h5IncidencePoint C a b (ref i) ∧
      h5IncidenceClock C' a b i =ᶠ[𝓝 (x,q)] h5IncidenceClock C a b (ref i) ∧
      h5VerticalDensityEval C' g x a b q i = h5VerticalDensityEval C g x a b q (ref i)

end ProjectiveTwistorEinsteinGerms.Cards
end
