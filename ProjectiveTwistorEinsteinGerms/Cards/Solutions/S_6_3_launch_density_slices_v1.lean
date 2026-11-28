module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_density_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_four_point_angle_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_inv_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_read_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_four_evaluation_laws_of_normalizer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_density_jet_of_matrix_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_pullback_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_evaluation_and_graph_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tg_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback

open scoped Topology

/-- The point clauses of the successor chart normalization used for the density. -/
private theorem launchChartDensityClauses (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (physical normalized : RayTuple K5Chart)
    (h : IsLaunchChartNormalization P D Y physical normalized)
    (x : MPt) (hx : x ∈ ball (0 : MPt) D.pointRadius) :
    Y (.density false) x * Y (.density true) x = 1 ∧ (x = 0 → Y (.density false) x = 1) := by
  rcases physical with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases normalized with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  have a := h.2.2 x hx
  exact ⟨a.2.2.1, a.2.2.2.1⟩

/-- Joint analyticity of a stored density at the mark. -/
private theorem storedDensityJoint {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k)
    (hp : p ∈ base) (Tc : ℝ) (hTc : 0 ≤ Tc) (D : GenerationDomains)
    (W : GenerationParam k → ℂ → StoredRayTuple ℂ) (dom : HasCommonSkyBuffer D)
    (reg : ∀ s, StoredRayAnalyticOn base Tc D W s) (inv : Bool) :
    AnalyticAt ℂ (fun z : ℂ × MPt => W p z.1 (.density inv) z.2) (0, 0) := by
  obtain ⟨hr,_,_,_,_,_,_,core,_,_,parent⟩ := dom
  have at0 := core 0 (mem_ball_self hr)
  have amp : (0:ℂ) ∈ closedBall 0 Tc := by simpa using hTc
  have mem := (parent (.density inv)).2.2.1 (at0.2.1 inv)
  exact ((reg (.density inv)) (p,0,0) ⟨hp,amp,mem⟩).comp
    (f := fun z : ℂ × MPt => (p,z)) (analyticAt_const.prod analyticAt_id)

/-- Amplitude slices near the mark of a jointly analytic function, and its value at zero
amplitude near its value at the mark. -/
private theorem densitySlicesNearMark {σ : ℂ × MPt → ℂ} (h : AnalyticAt ℂ σ (0, 0)) (one : σ (0, 0) = 1) :
    ∀ᶠ x in 𝓝 (0:MPt), AnalyticAt ℂ (fun ε => σ (ε, x)) 0 ∧ ‖σ (0, x) - 1‖ < 1 := by
  have ins : ContinuousAt (fun x : MPt => ((0:ℂ), x)) 0 := continuousAt_const.prodMk continuousAt_id
  have an : ∀ᶠ x in 𝓝 (0:MPt), AnalyticAt ℂ (fun ε => σ (ε, x)) 0 := by
    filter_upwards [ins.tendsto.eventually h.eventually_analyticAt] with x hx
    exact hx.comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
  have ct : ContinuousAt (fun x : MPt => σ (0, x)) 0 := h.continuousAt.comp (f := fun x : MPt => ((0:ℂ), x)) ins
  have near : ∀ᶠ x in 𝓝 (0:MPt), ‖σ (0, x) - 1‖ < 1 := by
    have t := ct.tendsto
    simp only [one] at t
    filter_upwards [t.eventually (ball_mem_nhds (1:ℂ) one_pos)] with x hx
    rwa [dist_eq_norm] at hx
  exact an.and near

/-- Group 4 of the slice hypothesis of Theorem 6.3, on the successor normalizations. -/
private theorem launchDensitySlices (fourPointAngleBound : T_6_3_four_point_angle_bound) (jetTrunc_inv_congr : T_6_jet_trunc_inv → T_6_3_jet_trunc_inv_congr) (launchFiniteReadGerm : T_6_3_launch_finite_read_germ) (launchFourEvaluationLawsOfNormalizer : T_6_3_launch_four_evaluation_laws_of_normalizer) (markedDensityJetOfMatrixJets : T_6_jet_trunc_ring_hom → T_6_jet_trunc_residue → T_6_jet_trunc_matrix_inv → T_6_3_marked_density_jet_of_matrix_jets) (pullbackMetricJets : T_6_jet_multivariate_comp_vec → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_jet_trunc_ring_hom → T_6_3_pullback_metric_jets) (storedEvaluationAndGraphJets : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_3_stored_evaluation_and_graph_jets) (tgJetTrunc_congr_germ : T_6_3_tg_jet_trunc_congr_germ) (comp : T_6_jet_multivariate_comp_vec)
    (res : T_6_jet_trunc_residue) (ring : T_6_jet_trunc_ring_hom)
    (matInv : T_6_jet_trunc_matrix_inv) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (inv : T_6_jet_trunc_inv)
    {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    (present : IsGenerationPresentation P)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (pre : ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y))
    (metric : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j) (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) :
    ∀ (inv' : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv') →
      F.X N p (.density inv') =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv') y) := by
  obtain ⟨dF,_,L,A,Q,Y,witness⟩ := hF.2.2 N p hp.1
  dsimp only at witness
  obtain ⟨_,_,_,tF,cF,rF,sF,coF,readF⟩ := witness
  have joint := jointFromStorage P present Y Q dF tF cF rF
    (sF.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  obtain ⟨r, hr, an, gj⟩ := metric L A tF coF joint
  let physical := generationPhysicalRay P (a.label p) L A
  have fcharts : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (Q ε) :=
    sF.mono fun _ h => h.2.1
  let baseF : Set (GenerationParam 0) := Set.univ
  let liftF := fun (_ : GenerationParam 0) => Y
  have lf := launchFourEvaluationLawsOfNormalizer baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p)
    liftF physical Q dF rF cF fcharts
  have dF' := dF
  obtain ⟨hrF,_,_,_,_,_,_,_,_,_,_⟩ := dF'
  obtain ⟨_,dB,tc,_,_,rB,_,_,storage⟩ := hB
  have pos : 0 < B.Tc := lt_trans zero_lt_one tc
  have cb := (storage p hp.2 0 (mem_closedBall_self pos.le)).2.2.2.2.2.2.1
  have bcharts : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) := by
    filter_upwards [ball_mem_nhds (0:ℂ) pos] with ε he
    exact (storage p hp.2 ε (ball_subset_closedBall he)).2.2.1
  have baux : ∀ᶠ ε in 𝓝 (0:ℂ), IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) := by
    filter_upwards [ball_mem_nhds (0:ℂ) pos] with ε he
    exact (storage p hp.2 ε (ball_subset_closedBall he)).2.2.2.1
  have lc := launchFourEvaluationLawsOfNormalizer B.nearby p hp.2 B.Tc pos.le P B.D B.Y
    (W.ray p) (B.ray p) dB rB cb bcharts
  have dB' := dB
  obtain ⟨hrB,_,_,_,_,_,_,_,_,_,_⟩ := dB'
  have fr := launchFiniteReadGerm hF N p hp.1 dF Y readF
  have four (j : Fin 4) : ∀ᶠ x in 𝓝 (0:MPt),
      jetTrunc N (fun s => preEvalGraph Y (false,false) (fourPointDirection j) (s,x)) =
      jetTrunc N (fun s => preEvalGraph (B.Y p) (false,false) (fourPointDirection j) (s,x)) := by
    have ins : ContinuousAt (fun x : MPt => (x,fourPointDirection j)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hx : ((0:MPt),fourPointDirection j) ∈ StoredSkyCore (.graphBeforeEvaluation (false,false)) :=
      ⟨rfl,fourPointAngleBound j⟩
    exact ins.tendsto.eventually ((fr _ _ hx).symm.trans (pre _ _ hx))
  obtain ⟨_,bw,_⟩ := storedEvaluationAndGraphJets comp res N Y (B.Y p) lf lc four (false,false)
    (fourPointDirection 0) (fourPointAngleBound 0) (four 0)
  have pj := pullbackMetricJets comp commute reads ring N (storedEvalFamily Y true)
    (storedEvalFamily (B.Y p) true) (lf.evalAnalytic true) (lc.evalAnalytic true)
    lf.inverseOrigin lc.inverseOrigin bw L.metric (W.metric p) r hr
    (fun i j => (an i j).1) (fun i j => (an i j).2) gj
  -- the mark
  have markF : Y 0 (.density false) 0 = 1 :=
    (launchChartDensityClauses P (F.domain N p) (Y 0) (physical 0) (Q 0) fcharts.self_of_nhds 0
      (mem_ball_self hrF)).2 rfl
  have markB : B.Y p 0 (.density false) 0 = 1 :=
    (launchChartDensityClauses P B.D (B.Y p 0) (W.ray p 0) (B.ray p 0) bcharts.self_of_nhds 0
      (mem_ball_self hrB)).2 rfl
  have sF' := densitySlicesNearMark (σ := fun z : ℂ × MPt => Y z.1 (.density false) z.2)
    (storedDensityJoint baseF 0 (Set.mem_univ _) 0 le_rfl (F.domain N p) liftF dF rF false) markF
  have sB' := densitySlicesNearMark (σ := fun z : ℂ × MPt => B.Y p z.1 (.density false) z.2)
    (storedDensityJoint B.nearby p hp.2 B.Tc pos.le B.D B.Y dB rB false) markB
  -- the density jets near the mark
  have dj : ∀ᶠ x in 𝓝 (0:MPt),
      jetTrunc N (fun ε => Y ε (.density false) x) = jetTrunc N (fun ε => B.Y p ε (.density false) x) ∧
      jetTrunc N (fun ε => Y ε (.density true) x) = jetTrunc N (fun ε => B.Y p ε (.density true) x) := by
    filter_upwards [pj, sF', sB', ball_mem_nhds (0:MPt) hrF, ball_mem_nhds (0:MPt) hrB]
      with x hm hsf hsb hxF hxB
    have tf : ∀ᶠ ε in 𝓝 (0:ℂ),
        ((Y ε (.density false) x) ^ 2 •
          pullback (fun y => storedEvalFamily Y true (ε, y)) (L.metric ε) x).det ≠ 0 ∧
        (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (((Y ε (.density false) x) ^ 2 •
          pullback (fun y => storedEvalFamily Y true (ε, y)) (L.metric ε) x)⁻¹) i j) = 4 := by
      filter_upwards [sF] with ε h
      exact ⟨(h.2.2.1 x hxF).1, (h.2.2.1 x hxF).2.1⟩
    have tc : ∀ᶠ ε in 𝓝 (0:ℂ),
        ((B.Y p ε (.density false) x) ^ 2 •
          pullback (fun y => storedEvalFamily (B.Y p) true (ε, y)) (W.metric p ε) x).det ≠ 0 ∧
        (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (((B.Y p ε (.density false) x) ^ 2 •
          pullback (fun y => storedEvalFamily (B.Y p) true (ε, y)) (W.metric p ε) x)⁻¹) i j) = 4 := by
      filter_upwards [baux] with ε h
      exact ⟨(h x hxB).1, (h x hxB).2.1⟩
    have j0 := markedDensityJetOfMatrixJets ring res matInv N
      (fun ε => Y ε (.density false) x) (fun ε => B.Y p ε (.density false) x)
      (fun ε => pullback (fun y => storedEvalFamily Y true (ε, y)) (L.metric ε) x)
      (fun ε => pullback (fun y => storedEvalFamily (B.Y p) true (ε, y)) (W.metric p ε) x)
      hsf.1 hsb.1 (fun i j => (hm i j).1) (fun i j => (hm i j).2.1) (fun i j => (hm i j).2.2)
      tf tc hsf.2 hsb.2
    refine ⟨j0, ?_⟩
    have nz (u : ℂ) (hu : ‖u - 1‖ < 1) : u ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, norm_one] at hu
      exact lt_irrefl _ hu
    have ef : (fun ε => Y ε (.density true) x) =ᶠ[𝓝 0] fun ε => (Y ε (.density false) x)⁻¹ := by
      filter_upwards [fcharts] with ε h
      have c := (launchChartDensityClauses P _ _ _ _ h x hxF).1
      exact (eq_inv_of_mul_eq_one_right c)
    have ec : (fun ε => B.Y p ε (.density true) x) =ᶠ[𝓝 0]
        fun ε => (B.Y p ε (.density false) x)⁻¹ := by
      filter_upwards [bcharts] with ε h
      have c := (launchChartDensityClauses P _ _ _ _ h x hxB).1
      exact (eq_inv_of_mul_eq_one_right c)
    rw [tgJetTrunc_congr_germ N ef, tgJetTrunc_congr_germ N ec]
    exact jetTrunc_inv_congr inv N hsf.1 hsb.1 (nz _ hsf.2) (nz _ hsb.2) j0
  intro inv' x hx
  change x = 0 at hx
  subst x
  apply (fr (.density inv') 0 rfl).trans
  cases inv'
  · exact dj.mono fun x h => h.1
  · exact dj.mono fun x h => h.2

/-- The card `T_6_3_launch_density_slices`. -/
theorem S_6_3_launch_density_slices_v1
    (h1 : T_6_3_four_point_angle_bound)
    (h2 : T_6_3_jet_trunc_inv_congr)
    (h3 : T_6_3_launch_finite_read_germ)
    (h4 : T_6_3_launch_four_evaluation_laws_of_normalizer)
    (h5 : T_6_3_marked_density_jet_of_matrix_jets)
    (h6 : T_6_3_pullback_metric_jets)
    (h7 : T_6_3_stored_evaluation_and_graph_jets)
    (h8 : T_6_3_tg_jet_trunc_congr_germ)
    (h9 : T_6_jet_multivariate_comp_vec)
    (h10 : T_6_jet_trunc_residue)
    (h11 : T_6_jet_trunc_ring_hom)
    (h12 : T_6_jet_trunc_matrix_inv)
    (h13 : T_6_amp_coeff_spatial_deriv)
    (h14 : T_6_jet_coeff_trunc_formula)
    (h15 : T_6_jet_trunc_inv)
    (h16 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_launch_density_slices := by
  unfold T_6_3_launch_density_slices
  intro k P a E W F B present hF hB N p hp pre metric
  exact @launchDensitySlices h1 (fun _ => h2) h3 h4 (fun _ _ _ => h5) (fun _ _ _ _ => h6) (fun _ _ => h7) h8 h9 h10 h11 h12 h13 h14 h15 k P a E W F B present h16 hF hB N p hp pre metric

end ProjectiveTwistorEinsteinGerms.Cards
