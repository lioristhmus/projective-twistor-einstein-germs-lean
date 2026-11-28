module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- Differentiate the jointly analytic geodesic in its actual time variable. -/
def T_6_3_material_sky_flow_time_derivative : Prop :=
  ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ {F : E × Point → Matrix Index Index ℂ}, ∀ {Γ : E × (Point × Point × ℂ) → Point}, ∀ {c : Bool × Bool}, ∀ {q : MaterialSkyParameter E}, ∀ {t : ℂ}, (AnalyticAt ℂ (materialSkyFlow F Γ c) (q,t)) → HasDerivAt (fun t : ℂ => Γ (q.1,q.2.1,materialSkyVelocity F c q,t))
      (fderiv ℂ (materialSkyFlow F Γ c) (q,t) (0,1)) t

end ProjectiveTwistorEinsteinGerms.Cards
