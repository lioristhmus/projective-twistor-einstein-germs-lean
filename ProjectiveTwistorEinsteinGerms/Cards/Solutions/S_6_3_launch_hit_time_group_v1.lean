module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_time_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_hit_time_slices_groups
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_inverse_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_ray_jet_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_density_group
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem tz_hitTimeGroupSlices (tv_launchHitTimeSlices_groups : T_6_jet_inverse_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_jet_multivariate_comp_vec → T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_6_3_launch_ray_jet_slices → T_6_3_launch_moser_group → T_6_3_launch_contact_group → T_6_3_launch_graph_density_group → T_6_3_launch_joint_finite_metric_from_storage → T_6_3_tv_launch_hit_time_slices_groups)
    (inv : T_6_jet_inverse_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (compv : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (reads : T_6_jet_coeff_trunc_formula)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (rayStmt : TVRayJetSlicesStatement) (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    (moserG : LaunchMoserGroupSlices) (contactG : LaunchContactGroupSlices)
    (graphG : LaunchGraphDensityGroupSlices) : TZHitTimeGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp metric i j x hx
  exact tv_launchHitTimeSlices_groups inv coeff series tail compv clm reads branch est localBranch
    rayStmt moserG contactG graphG jointFromStorage present hF hW hB hJ N p hp metric i j x hx

/-- The card `T_6_3_launch_hit_time_group`. -/
theorem S_6_3_launch_hit_time_group_v1
    (h1 : T_6_3_tv_launch_hit_time_slices_groups)
    (h2 : T_6_jet_inverse_congruent)
    (h3 : T_6_3_taylor_coeff_bound)
    (h4 : T_6_3_taylor_hasSum)
    (h5 : T_6_3_geometric_tail)
    (h6 : T_6_jet_multivariate_comp_vec)
    (h7 : T_6_jet_coeff_clm_comp)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_4_2_sky_branch)
    (h10 : T_4_2_hit_estimates)
    (h11 : T_4_2_sky_local)
    (h12 : T_6_3_launch_ray_jet_slices)
    (h13 : T_6_3_launch_joint_finite_metric_from_storage)
    (h14 : T_6_3_launch_moser_group)
    (h15 : T_6_3_launch_contact_group)
    (h16 : T_6_3_launch_graph_density_group) :
    T_6_3_launch_hit_time_group := by
  unfold T_6_3_launch_hit_time_group
  exact @tz_hitTimeGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h1) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

end ProjectiveTwistorEinsteinGerms.Cards
