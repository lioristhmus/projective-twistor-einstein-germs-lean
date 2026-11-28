module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_3_taylor_hasSum_v1 : T_6_3_taylor_hasSum := by
  unfold T_6_3_taylor_hasSum
  intro E _ _ _ Y r z hd hz
  have h := Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr hz)
  convert h using 1
  funext n
  unfold ampTaylorCoeff
  rw [sub_zero]
  exact smul_comm _ _ _

end ProjectiveTwistorEinsteinGerms.Cards
