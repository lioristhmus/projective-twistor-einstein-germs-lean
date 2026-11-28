module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_four_point_angle_bound
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

private theorem fourPointAngleBound (j : Fin 4) : ‖fourPointDirection j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro k
  fin_cases j <;> fin_cases k <;> simp [fourPointDirection]

/-- The card `T_6_3_four_point_angle_bound`. -/
theorem S_6_3_four_point_angle_bound_v1 :
    T_6_3_four_point_angle_bound := by
  unfold T_6_3_four_point_angle_bound
  intro j
  exact @fourPointAngleBound j

end ProjectiveTwistorEinsteinGerms.Cards
