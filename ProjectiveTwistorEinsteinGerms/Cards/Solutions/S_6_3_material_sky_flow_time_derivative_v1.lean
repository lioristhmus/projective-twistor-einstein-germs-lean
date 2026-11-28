module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_material_sky_flow_time_derivative

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Differentiate the jointly analytic geodesic in its actual time variable. -/
private theorem materialSkyFlow_timeDerivative
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {c : Bool × Bool} {q : MaterialSkyParameter E} {t : ℂ}
    (joint : AnalyticAt ℂ (materialSkyFlow F Γ c) (q,t)) :
    HasDerivAt (fun t : ℂ => Γ (q.1,q.2.1,materialSkyVelocity F c q,t))
      (fderiv ℂ (materialSkyFlow F Γ c) (q,t) (0,1)) t := by
  have ins : HasDerivAt (fun s : ℂ => (q,s)) (0,1) t :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) q t).hasDerivAt
  exact joint.differentiableAt.hasFDerivAt.comp_hasDerivAt t ins

/-- The card `T_6_3_material_sky_flow_time_derivative`. -/
theorem S_6_3_material_sky_flow_time_derivative_v1 :
    T_6_3_material_sky_flow_time_derivative := by
  unfold T_6_3_material_sky_flow_time_derivative
  intro E x_2 x_3 F Γ c q t joint
  exact @materialSkyFlow_timeDerivative E x_2 x_3 F Γ c q t joint

end ProjectiveTwistorEinsteinGerms.Cards
