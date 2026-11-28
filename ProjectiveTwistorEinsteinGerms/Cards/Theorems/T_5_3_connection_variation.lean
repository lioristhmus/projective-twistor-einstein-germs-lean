module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The full directional derivative of the actual Levi-Civita Christoffel
action, allowing both input vectors and their base point to move. -/
def T_5_3_connection_variation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : MetricField) (X P Q : E → Point) (u : E),
    (∀ i j, AnalyticAt ℂ (fun x => g x i j) (X u)) → (g (X u)).det ≠ 0 →
    DifferentiableAt ℂ X u → DifferentiableAt ℂ P u → DifferentiableAt ℂ Q u →
    let C := fun e => christoffelAction g (X e) (P e) (Q e)
    DifferentiableAt ℂ C u ∧ ∀ (d : E) (m : Index),
      fderiv ℂ C u d m =
        (∑ a, fderiv ℂ X u d a * ∑ b, ∑ c, P u b * Q u c * coordPartial a
          (fun y => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) (X u)) +
        christoffelAction g (X u) (fderiv ℂ P u d) (Q u) m +
        christoffelAction g (X u) (P u) (fderiv ℂ Q u d) m

end ProjectiveTwistorEinsteinGerms.Cards
