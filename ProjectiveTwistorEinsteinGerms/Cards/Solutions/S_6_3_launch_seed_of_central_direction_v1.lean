module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- The central value of the stored direction inverse gives the seed in every chart. -/
private theorem launchSeedOfCentralDirection {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (dom : HasCommonSkyBuffer D) (h : CentralDirectionStorage Y) (i : K5Chart) :
    ∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle Y i q‖ < D.directionRadius := by
  have pos : 0 < D.directionRadius := zero_lt_one.trans dom.2.1
  have hz : centralStoredAngle Y i 0 = 0 := by
    funext s
    fin_cases s
    · exact h i 0
    · exact h i 1
  refine ⟨0, ?_, ?_⟩
  · rw [norm_zero]
    exact pos
  · rw [hz, norm_zero]
    exact pos

/-- The card `T_6_3_launch_seed_of_central_direction`. -/
theorem S_6_3_launch_seed_of_central_direction_v1 :
    T_6_3_launch_seed_of_central_direction := by
  unfold T_6_3_launch_seed_of_central_direction
  intro D Y dom h i
  exact @launchSeedOfCentralDirection D Y dom h i

end ProjectiveTwistorEinsteinGerms.Cards
