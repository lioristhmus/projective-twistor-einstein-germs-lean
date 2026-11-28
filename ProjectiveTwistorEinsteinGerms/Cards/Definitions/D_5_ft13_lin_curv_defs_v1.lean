module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

/-!
# Definitions for Linearized Curvature, Ricci, Einstein Trace, and Schouten (FT13)

Pure definition card (zero `C_*` imports) collecting:
* `ft13IterCoordPartial`
* `ft13LinRicci`
* `ft13LinEinsteinTrace`
* `ft13LinSchoutenTF`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open scoped BigOperators

/-- Iterated coordinate partial derivative `∂_{a₁} ⋯ ∂_{a_r} f` in `List.foldr` order,
matching `d5IterPD`. -/
def ft13IterCoordPartial : List Index → (MPt → ℂ) → MPt → ℂ
  | [], f => f
  | a :: l, f => coordPartial a (ft13IterCoordPartial l f)

/-- Linearized Ricci tensor `η^{ad} R⁽¹⁾(h)_{abcd}` of a metric perturbation `h`. -/
def ft13LinRicci (h : MetricField) (x : MPt) (b c : Index) : ℂ :=
  ∑ a : Index, ∑ d : Index,
    FixedTangent.metricInverse a d * CoordinateCurvature.linear (metricSecond h x) a b c d

/-- Linearized Einstein trace `(1/4) η^{bc} Ric⁽¹⁾(h)_{bc}`. -/
def ft13LinEinsteinTrace (h : MetricField) (x : MPt) : ℂ :=
  (∑ b : Index, ∑ c : Index, FixedTangent.metricInverse b c * ft13LinRicci h x b c) / 4

/-- Linearized trace-free Schouten tensor `(1/2)(Ric⁽¹⁾(h)_{bc} - Λ⁽¹⁾(h) η_{bc})`. -/
def ft13LinSchoutenTF (h : MetricField) (x : MPt) (b c : Index) : ℂ :=
  (ft13LinRicci h x b c - ft13LinEinsteinTrace h x * FixedTangent.metric b c) / 2

end ProjectiveTwistorEinsteinGerms.Cards

end
