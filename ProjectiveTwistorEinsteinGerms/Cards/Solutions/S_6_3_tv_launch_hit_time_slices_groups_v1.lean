module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_hit_time_slices_groups
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_hit_time_slices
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
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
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

private theorem tv_launchHitTimeSlices_groups (tv_launchHitTimeSlices : T_6_jet_inverse_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_jet_multivariate_comp_vec → T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_6_3_tv_launch_hit_time_slices)
    (inv : T_6_jet_inverse_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (compv : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (reads : T_6_jet_coeff_trunc_formula)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (rayStmt : TVRayJetSlicesStatement) (moserG : LaunchMoserGroupSlices)
    (contactG : LaunchContactGroupSlices) (graphG : LaunchGraphDensityGroupSlices)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {J : CartanMetricJets k}
    (present : IsGenerationPresentation P)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hWit : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B) (hJ : IsCartanMetricJets a W J)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (metric : TVLaunchMetricComparison P a E F W N p)
    (i j : K5Chart) (x : P9Pt) (hx : x ∈ StoredSkyCore (.hitTime i j)) :
    F.X N p (.hitTime i j) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y) := by
  have hxS : CompactModelSkyOverlap i j x := hx
  obtain ⟨hM, -⟩ := moserG P a E F W B J present hF hWit hB hJ N p hp
  obtain ⟨hC, -⟩ := contactG P a E F W B J present hF hWit hB hJ N p hp
  obtain ⟨-, -, hGraph, hEval, hDens⟩ := graphG P a E F W B J present hF hWit hB hJ N p hp
  have hMoser : ∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y) :=
    fun i' j' x' hx' => hM i' false j' x' hx'
  exact tv_launchHitTimeSlices inv coeff series tail compv clm reads branch est localBranch
    hF hWit hB N p hp hMoser hEval hC i j x hx
    (rayStmt present jointFromStorage hF hWit hB N p hp hMoser hGraph hEval hDens metric i x hxS.1)

/-- The card `T_6_3_tv_launch_hit_time_slices_groups`. -/
theorem S_6_3_tv_launch_hit_time_slices_groups_v1
    (h1 : T_6_3_tv_launch_hit_time_slices)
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
    (h13 : T_6_3_launch_moser_group)
    (h14 : T_6_3_launch_contact_group)
    (h15 : T_6_3_launch_graph_density_group)
    (h16 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_tv_launch_hit_time_slices_groups := by
  unfold T_6_3_tv_launch_hit_time_slices_groups
  intro k P a E F W B J present hF hWit hB hJ N p hp metric i j x hx
  exact @tv_launchHitTimeSlices_groups (fun _ _ _ _ _ _ _ _ _ _ => h1) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 k P a E F W B J present hF hWit hB hJ N p hp metric i j x hx

end ProjectiveTwistorEinsteinGerms.Cards
