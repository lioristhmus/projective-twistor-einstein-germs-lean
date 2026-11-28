module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_material_position
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_material_sky_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_canonical_transverse_hit_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem selectedMaterialPositionComparison (finiteCartanMaterialSkyJets : T_6_3_metric_coefficient_comparison → T_4_1_family_radial_frame → T_4_2_family_geodesic_flow → T_4_2_geodesic_unique → T_6_jet_trunc_residue → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_4_2_hit_implicit → T_4_2_sky_branch_estimates → T_4_2_sky_branch → T_holo_osgood → T_6_3_canonical_transverse_hit_jet → T_6_jet_multivariate_comp_lift → T_6_jet_multivariate_comp_vec → T_6_3_finite_cartan_material_sky_jets)
    (formal : T_6_3_metric_coefficient_comparison)
    (familyFrame : T_4_1_family_radial_frame) (familyFlow : T_4_2_family_geodesic_flow)
    (unique : T_4_2_geodesic_unique) (res : T_6_jet_trunc_residue)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (mul : T_6_jet_trunc_ring_hom) (inv : T_6_jet_trunc_inv)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (hitImplicit : T_4_2_hit_implicit) (estimates : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch) (osgood : T_holo_osgood)
    (transverse : T_6_3_canonical_transverse_hit_jet)
    (compLift : T_6_jet_multivariate_comp_lift) (compVec : T_6_jet_multivariate_comp_vec) : MaterialPositionFromSelectedMetric := by
  intro k N P a W J D L A p hp hW hJ transport H finite finiteRead analyticL
  obtain ⟨α,r,hα,hr,branches⟩ := finiteCartanMaterialSkyJets formal familyFrame familyFlow unique res
    commute reads basic mul inv clm ode coeff series tail holoderiv hitImplicit estimates branch osgood
    transverse compLift compVec p hp hW hJ transport H finite finiteRead analyticL
  refine ⟨α,r,hα,hr,?_⟩
  intro i
  have h := branches i
  exact ⟨h.1,h.2.1,fun x z hx h₁ h₂ => (h.2.2 x z hx h₁ h₂).1⟩

/-- The card `T_6_3_launch_material_position`. -/
theorem S_6_3_launch_material_position_v1
    (h1 : T_6_3_finite_cartan_material_sky_jets)
    (h2 : T_6_3_metric_coefficient_comparison)
    (h3 : T_4_1_family_radial_frame)
    (h4 : T_4_2_family_geodesic_flow)
    (h5 : T_4_2_geodesic_unique)
    (h6 : T_6_jet_trunc_residue)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_5_jet_coeff_basic)
    (h10 : T_6_jet_trunc_ring_hom)
    (h11 : T_6_jet_trunc_inv)
    (h12 : T_6_jet_coeff_clm_comp)
    (h13 : T_6_jet_ode_congruent)
    (h14 : T_6_3_taylor_coeff_bound)
    (h15 : T_6_3_taylor_hasSum)
    (h16 : T_6_3_geometric_tail)
    (h17 : T_holo_series_fderiv)
    (h18 : T_4_2_hit_implicit)
    (h19 : T_4_2_sky_branch_estimates)
    (h20 : T_4_2_sky_branch)
    (h21 : T_holo_osgood)
    (h22 : T_6_3_canonical_transverse_hit_jet)
    (h23 : T_6_jet_multivariate_comp_lift)
    (h24 : T_6_jet_multivariate_comp_vec) :
    T_6_3_launch_material_position := by
  unfold T_6_3_launch_material_position
  exact @selectedMaterialPositionComparison (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h1) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24

end ProjectiveTwistorEinsteinGerms.Cards
