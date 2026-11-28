module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedDeriv_cauchy_bound
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_holo_iteratedDeriv_cauchy_bound_v1 : T_holo_iteratedDeriv_cauchy_bound := by
  unfold T_holo_iteratedDeriv_cauchy_bound
  intro f c R R' K hR hRR' hf hK n
  have hd : DiffContOnCl ℂ f (Metric.ball c R) :=
    hf.diffContOnCl_ball (Metric.closedBall_subset_ball hRR')
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hd
    (fun z hz => hK z (Metric.sphere_subset_closedBall hz))

end ProjectiveTwistorEinsteinGerms.Cards
