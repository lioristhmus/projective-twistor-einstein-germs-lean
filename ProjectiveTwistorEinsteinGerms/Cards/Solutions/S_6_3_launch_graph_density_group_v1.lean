module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_density_slices_of_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_evaluated_graph_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_pre_evaluation_group
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- Groups 3 and 4 of the slice hypothesis of Theorem 6.3 on the successor normalizations,
from the pre-evaluation group. -/
private theorem launchGraphDensityGroupSlices (launchDensitySlicesOfStorage : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_jet_trunc_ring_hom → T_6_jet_trunc_matrix_inv → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_jet_trunc_inv → T_6_3_metric_coefficient_comparison → T_4_1_family_radial_frame → T_5_jet_coeff_basic → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_6_3_launch_joint_finite_metric_from_storage → T_6_3_launch_density_slices_of_storage) (launchEvaluatedGraphSlices : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_3_launch_evaluated_graph_slices) (comp : T_6_jet_multivariate_comp_vec)
    (res : T_6_jet_trunc_residue) (ring : T_6_jet_trunc_ring_hom)
    (matInv : T_6_jet_trunc_matrix_inv) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (inv : T_6_jet_trunc_inv)
    (formal : T_6_3_metric_coefficient_comparison) (familyFrame : T_4_1_family_radial_frame)
    (basic : T_5_jet_coeff_basic) (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    (pre : LaunchPreEvaluationGroupSlices) : LaunchGraphDensityGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp
  obtain ⟨hpre, hw⟩ := pre P a E F W B J present hF hW hB hJ N p hp
  have ev := launchEvaluatedGraphSlices comp res hF hB N p hp hpre
  exact ⟨hpre, hw, ev.2, ev.1, launchDensitySlicesOfStorage comp res ring matInv commute reads inv
    formal familyFrame basic clm ode coeff series tail holoderiv jointFromStorage present hF hW hB
    hJ N p hp hpre⟩

/-- The card `T_6_3_launch_graph_density_group`. -/
theorem S_6_3_launch_graph_density_group_v1
    (h1 : T_6_3_launch_density_slices_of_storage)
    (h2 : T_6_3_launch_evaluated_graph_slices)
    (h3 : T_6_jet_multivariate_comp_vec)
    (h4 : T_6_jet_trunc_residue)
    (h5 : T_6_jet_trunc_ring_hom)
    (h6 : T_6_jet_trunc_matrix_inv)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_6_jet_trunc_inv)
    (h10 : T_6_3_metric_coefficient_comparison)
    (h11 : T_4_1_family_radial_frame)
    (h12 : T_5_jet_coeff_basic)
    (h13 : T_6_jet_coeff_clm_comp)
    (h14 : T_6_jet_ode_congruent)
    (h15 : T_6_3_taylor_coeff_bound)
    (h16 : T_6_3_taylor_hasSum)
    (h17 : T_6_3_geometric_tail)
    (h18 : T_holo_series_fderiv)
    (h19 : T_6_3_launch_joint_finite_metric_from_storage)
    (h20 : T_6_3_launch_pre_evaluation_group) :
    T_6_3_launch_graph_density_group := by
  unfold T_6_3_launch_graph_density_group
  exact @launchGraphDensityGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h1) (fun _ _ => h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20

end ProjectiveTwistorEinsteinGerms.Cards
