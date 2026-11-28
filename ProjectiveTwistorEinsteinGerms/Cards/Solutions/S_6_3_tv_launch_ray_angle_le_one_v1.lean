module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_ray_angle_le_one
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

/-- The angle of a point of the stored sky core of `.hitTime i j` has norm at most one. -/
private theorem tvLaunchRayAngle_le_one {i j : K5Chart} {x : P9Pt}
    (hx : x ∈ StoredSkyCore (.hitTime i j)) : ‖launchRayAngle x‖ ≤ 1 := by
  obtain ⟨⟨-, h2, h4⟩, -, -⟩ := hx
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
  fin_cases l
  · show ‖x 2‖ ≤ 1
    exact h2
  · show ‖x 4‖ ≤ 1
    exact h4

/-- The card `T_6_3_tv_launch_ray_angle_le_one`. -/
theorem S_6_3_tv_launch_ray_angle_le_one_v1 :
    T_6_3_tv_launch_ray_angle_le_one := by
  unfold T_6_3_tv_launch_ray_angle_le_one
  intro i j x hx
  exact @tvLaunchRayAngle_le_one i j x hx

end ProjectiveTwistorEinsteinGerms.Cards
