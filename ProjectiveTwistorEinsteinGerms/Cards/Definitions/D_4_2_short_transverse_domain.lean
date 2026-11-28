module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Incidence of a transverse hit with a short geodesic class. The transverse
base itself may be outside the inner ball. The representative is inside it. -/
def shortChartIncidence (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (r R K T : ℝ) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (A : Quotient (Relation.EqvGen.setoid (shortFlowStep g γ r R K T))) : Prop :=
  let f := γ (hitBase c w) (canonDir F c w)
  ∃ (t : ℂ) (P : ShortDirection g r), ‖t‖ < T/2 ∧
    shortRep P (f t) (deriv f t) ∧ Quotient.mk _ P = A

/-- The part of a buffered transverse parent whose rays meet the inner ball. -/
def shortTransverseDomain (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (r R K T δ : ℝ) (c : Bool × Bool) : Set (Fin 5 → ℂ) :=
  {w | w ∈ canonChart δ c ∧ ∃ A, shortChartIncidence g F γ r R K T c w A}
end ProjectiveTwistorEinsteinGerms.Cards
