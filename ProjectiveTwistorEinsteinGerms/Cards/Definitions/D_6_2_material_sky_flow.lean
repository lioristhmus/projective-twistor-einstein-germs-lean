module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators

abbrev MaterialSkyParameter (E : Type) := E × (Point × (ℂ × ℂ))

/-- The family parameter, space point and retained affine spin directions. -/
def materialSkyDomain {E : Type} (Ω : Set E) (r : ℝ) : Set (MaterialSkyParameter E) :=
  {q | q.1 ∈ Ω ∧ ‖q.2.1‖ < r / 5 ∧ ‖q.2.2.1‖ < 5 / 4 ∧ ‖q.2.2.2‖ < 5 / 4}

def materialSkyVelocity {E : Type} (F : E × Point → Matrix Index Index ℂ)
    (c : Bool × Bool) (q : MaterialSkyParameter E) : Point :=
  (F (q.1, q.2.1)).mulVec (nullDir c q.2.2)

/-- The geodesic with the initial velocity from the same marked frame. -/
def materialSkyFlow {E : Type} (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (c : Bool × Bool)
    (qt : MaterialSkyParameter E × ℂ) : Point :=
  Γ (qt.1.1, qt.1.2.1, materialSkyVelocity F c qt.1, qt.2)

/-- The existing physical branch in one fixed spin chart. -/
def materialSkyBranch {E : Type} (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (Tm r : ℝ) (c : Bool × Bool)
    (q : MaterialSkyParameter E) : (Fin 5 → ℂ) × ℂ × ℂ :=
  skyBranch (fun y => F (q.1,y)) (fun x k t => Γ (q.1,x,k,t)) Tm r q.2.1 c q.2.2

end ProjectiveTwistorEinsteinGerms.Cards
