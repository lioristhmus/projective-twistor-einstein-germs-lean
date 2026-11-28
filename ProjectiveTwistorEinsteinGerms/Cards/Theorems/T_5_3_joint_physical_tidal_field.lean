module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Internal auxiliary card (moser-field, Checks.JointPhysicalTidalField.jointPhysicalTidalField): the optical screen curvature of a jointly analytic nondegenerate metric family along analytic data is analytic. -/
def T_5_3_joint_physical_tidal_field : Prop :=
  ∀ {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup E] [NormedSpace ℂ E] (g : Q → MetricField) (q : E → Q) (x k : E → Point) (screen : E → Fin 2 → Point) (v : E),
    (∀ a b, AnalyticAt ℂ (fun y : Q × Point => g y.1 y.2 a b) (q v,x v)) →
    ((g (q v) (x v)).det ≠ 0) →
    (AnalyticAt ℂ q v) →
    (AnalyticAt ℂ x v) →
    (AnalyticAt ℂ k v) →
    (∀ i j, AnalyticAt ℂ (fun y => screen y i j) v) →
    ∀ (i j : Fin 2),
    (AnalyticAt ℂ (fun y => opticalScreenCurvature (g (q y)) (x y) (k y) (screen y) i j) v)

end ProjectiveTwistorEinsteinGerms.Cards
