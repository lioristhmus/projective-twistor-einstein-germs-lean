module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_rechart_hit_angle_analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem rechartHitAngleAnalytic (a b : Bool) (s : ℂ) (unit : a ≠ b → s ≠ 0) :
    AnalyticAt ℂ (rechartHitAngle a b) s := by
  by_cases h : a = b
  · have eqf : rechartHitAngle a b = id := funext fun z => ite_eq_left h
    rw [eqf]
    exact analyticAt_id
  · have eqf : rechartHitAngle a b = fun z : ℂ => z⁻¹ := funext fun z => ite_eq_right h
    rw [eqf]
    exact analyticAt_id.inv (unit h)

/-- The card `T_6_3_rechart_hit_angle_analytic`. -/
theorem S_6_3_rechart_hit_angle_analytic_v1 :
    T_6_3_rechart_hit_angle_analytic := by
  unfold T_6_3_rechart_hit_angle_analytic
  intro a b s unit
  exact @rechartHitAngleAnalytic a b s unit

end ProjectiveTwistorEinsteinGerms.Cards
