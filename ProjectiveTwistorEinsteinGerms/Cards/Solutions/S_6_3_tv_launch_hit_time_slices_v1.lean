module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_hit_time_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr4_launch_hit_time_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_ray_angle_le_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_ray_field_ne_zero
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

/-- The hit-time germ of Theorem 6.3 at a point of the compact model overlap, with `hV0`
discharged. Remaining hypotheses: the germs of groups 1 (`.moser`), 2 (`.contact`) and 3
(`.evaluation`), and the ray statement `ray`. -/
private theorem tv_launchHitTimeSlices (tr4_launchHitTimeSlices : T_6_jet_inverse_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_jet_multivariate_comp_vec → T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_tr4_launch_hit_time_slices) (tvLaunchRayAngle_le_one : T_6_3_tv_launch_ray_angle_le_one) (tv_launchRayField_ne_zero : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_6_3_tv_launch_ray_field_ne_zero)
    (inv : T_6_jet_inverse_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (compv : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (reads : T_6_jet_coeff_trunc_formula)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hWit : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (hMoser : ∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y))
    (hEval : ∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y))
    (hContact : ∀ (i j : K5Chart) (q : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.contact i j q) →
      F.X N p (.contact i j q) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y))
    (i j : K5Chart) (x : P9Pt) (hx : x ∈ StoredSkyCore (.hitTime i j))
    (ray : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) :
    F.X N p (.hitTime i j) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y) :=
  tr4_launchHitTimeSlices inv coeff series tail compv clm reads hF hB N p hp hMoser hEval hContact
    i j x hx ray
    (tv_launchRayField_ne_zero branch est localBranch hWit hB hp.2 i (launchRayAngle x)
      (tvLaunchRayAngle_le_one hx))

/-- The card `T_6_3_tv_launch_hit_time_slices`. -/
theorem S_6_3_tv_launch_hit_time_slices_v1
    (h1 : T_6_3_tr4_launch_hit_time_slices)
    (h2 : T_6_3_tv_launch_ray_angle_le_one)
    (h3 : T_6_3_tv_launch_ray_field_ne_zero)
    (h4 : T_6_jet_inverse_congruent)
    (h5 : T_6_3_taylor_coeff_bound)
    (h6 : T_6_3_taylor_hasSum)
    (h7 : T_6_3_geometric_tail)
    (h8 : T_6_jet_multivariate_comp_vec)
    (h9 : T_6_jet_coeff_clm_comp)
    (h10 : T_6_jet_coeff_trunc_formula)
    (h11 : T_4_2_sky_branch)
    (h12 : T_4_2_hit_estimates)
    (h13 : T_4_2_sky_local) :
    T_6_3_tv_launch_hit_time_slices := by
  unfold T_6_3_tv_launch_hit_time_slices
  intro k P a E F W B hF hWit hB N p hp hMoser hEval hContact i j x hx ray
  exact @tv_launchHitTimeSlices (fun _ _ _ _ _ _ _ => h1) h2 (fun _ _ _ => h3) h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 k P a E F W B hF hWit hB N p hp hMoser hEval hContact i j x hx ray

end ProjectiveTwistorEinsteinGerms.Cards
