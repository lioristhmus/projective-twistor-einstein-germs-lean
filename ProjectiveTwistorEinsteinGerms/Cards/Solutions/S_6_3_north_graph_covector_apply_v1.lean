module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_north_graph_covector_apply

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

private theorem northGraphCovector_apply (q : K5Dir) (v : MPt) :
    northGraphCovector q v = v (0, 0) + q 0 * v (1, 0) + q 1 * v (0, 1) + q 0 * q 1 * v (1, 1) :=
  rfl

/-- The card `T_6_3_north_graph_covector_apply`. -/
theorem S_6_3_north_graph_covector_apply_v1 :
    T_6_3_north_graph_covector_apply := by
  unfold T_6_3_north_graph_covector_apply
  intro q v
  exact @northGraphCovector_apply q v

end ProjectiveTwistorEinsteinGerms.Cards
