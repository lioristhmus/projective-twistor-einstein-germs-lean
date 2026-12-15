module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_frame_velocity

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_3_fiber_frame_velocity_v1 : T_4_3_fiber_frame_velocity := by
  intro e f B v s hf he
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => ((hasDerivAt_pi.mp hf) k).smul (he k))
  convert h using 1
  simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_smul, add_smul, Finset.sum_smul]
  rw [add_comm, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by rw [mul_comm]))

end ProjectiveTwistorEinsteinGerms.Cards
