module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Along differentiable position, velocity and screen vectors, each tidal
component is complex differentiable at all regular analytic metric points. -/
def T_5_3_metric_tidal_regularity : Prop :=
  ∀ (g : MetricField) (f k : ℂ → Point) (E : ℂ → Fin 2 → Point) (t : ℂ),
    (∀ i j, AnalyticAt ℂ (fun x => g x i j) (f t)) → (g (f t)).det ≠ 0 →
    DifferentiableAt ℂ f t → DifferentiableAt ℂ k t →
    (∀ l, DifferentiableAt ℂ (fun s => E s l) t) → ∀ i j,
    DifferentiableAt ℂ (fun s => opticalScreenCurvature g (f s) (k s) (E s) i j) t

end ProjectiveTwistorEinsteinGerms.Cards
