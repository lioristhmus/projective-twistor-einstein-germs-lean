module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_pre_evaluation_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_four_point_angle_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_read_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_four_evaluation_laws_of_normalizer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_direction_jets_after_four_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_evaluation_and_graph_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_material_position
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- The return law `E ∘ E⁻¹ = id` of the successor chart normalization. -/
private theorem launchChartReturn (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (physical normalized : RayTuple K5Chart)
    (h : IsLaunchChartNormalization P D Y physical normalized)
    (x : MPt) (hx : x ∈ ball (0 : MPt) D.pointRadius) :
    storedEval Y false (storedEval Y true x) = x := by
  rcases physical with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases normalized with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact (h.2.2 x hx).1

/-- Group 3, pre-evaluation part, of the slice hypothesis of Theorem 6.3 on the successor
normalizations. -/
private theorem launchPreEvaluationGroupSlices (finiteCartanPreEvaluationSkyJetsAtChart : T_6_3_launch_material_position → T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_jet_trunc_ring_hom → T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_glue → T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart) (fourPointAngleBound : T_6_3_four_point_angle_bound) (launchFiniteReadGerm : T_6_3_launch_finite_read_germ) (launchFourEvaluationLawsOfNormalizer : T_6_3_launch_four_evaluation_laws_of_normalizer) (launchSeedOfCentralDirection : T_6_3_launch_seed_of_central_direction) (storedDirectionJets_after_fourEvaluation : T_6_jet_multivariate_comp_vec → T_6_3_stored_direction_jets_after_four_evaluation) (storedEvaluationAndGraphJets : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_3_stored_evaluation_and_graph_jets)
    (material : MaterialPositionFromSelectedMetric) (moser : LaunchMoserGroupSlices)
    (joint : LaunchJointFiniteMetricFromItsStorage)
    (comp : T_6_jet_multivariate_comp_vec) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (branch : T_4_2_sky_branch)
    (est : T_4_2_hit_estimates) (glue : T_4_2_sky_glue) :
    LaunchPreEvaluationGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp
  obtain ⟨dom,metric,L,A,S,Y,witness⟩ := hF.2.2 N p hp.1
  dsimp only at witness
  obtain ⟨_,_,_,transport,center,reg,st,finiteRead,rawRead⟩ := witness
  have jointL := joint P present Y S dom transport center reg
    (st.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  have read := launchFiniteReadGerm hF N p hp.1 dom Y rawRead
  have mo := moser P a E F W B J present hF hW hB hJ N p hp
  have forward (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) : ∀ᶠ v in 𝓝 z,
      jetTruncVec N (fun ε => moserAtAmplitude Y i false (ε,v)) =
        jetTruncVec N (fun ε => moserAtAmplitude (B.Y p) i false (ε,v)) := by
    have each (j : Fin 5) : ∀ᶠ v in 𝓝 z,
        jetTrunc N (fun ε => Y ε (.moser i false j) v) =
          jetTrunc N (fun ε => B.Y p ε (.moser i false j) v) :=
      (read (.moser i false j) z hz).symm.trans (mo.1 i false j z hz)
    exact (eventually_all.mpr each).mono fun _ h => funext h
  have stores := st.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.2.1)
  have seedF (i : K5Chart) :=
    launchSeedOfCentralDirection dom st.self_of_nhds.2.2.2.2.2.2.2.2.1 i
  have hB' := hB
  obtain ⟨_,domB,TcB,_,_,regB,_,_,lawsB⟩ := hB'
  have posC := zero_lt_one.trans TcB
  have s0 := lawsB p hp.2 0 (mem_closedBall_self posC.le)
  have seedC (i : K5Chart) :=
    launchSeedOfCentralDirection domB s0.2.2.2.2.2.2.2.2.2.2.2.1 i
  have raw (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1) :=
    finiteCartanPreEvaluationSkyJetsAtChart material comp res ringJet branch est glue p hp.2 hW hJ hB
      transport Y S dom center reg stores (F.formalMetric N p) metric finiteRead jointL i (seedF i)
      (seedC i) (forward i) q hq
  have pre (i : K5Chart) (x : MPt × K5Dir) (hx : x ∈ StoredSkyCore (.graphBeforeEvaluation i)) :
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y) := by
    rcases x with ⟨x,q⟩
    obtain ⟨rfl,hq⟩ := hx
    exact (read (.graphBeforeEvaluation i) (0,q) ⟨rfl,hq⟩).trans ((raw i q hq).2.2.mono fun _ h => h.2)
  refine ⟨pre, ?_⟩
  -- the stored direction inverse at the evaluated point
  let physical := generationPhysicalRay P (a.label p) L A
  have fcharts : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (S ε) :=
    st.mono fun _ h => h.2.1
  have bcharts : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) := by
    filter_upwards [ball_mem_nhds (0:ℂ) posC] with ε he
    exact (lawsB p hp.2 ε (ball_subset_closedBall he)).2.2.1
  let baseF : Set (GenerationParam 0) := Set.univ
  let liftF := fun (_ : GenerationParam 0) => Y
  have lf := launchFourEvaluationLawsOfNormalizer baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p)
    liftF physical S dom reg center fcharts
  have lc := launchFourEvaluationLawsOfNormalizer B.nearby p hp.2 B.Tc posC.le P B.D B.Y
    (W.ray p) (B.ray p) domB regB s0.2.2.2.2.2.2.1 bcharts
  have four (j : Fin 4) : ∀ᶠ x in 𝓝 (0:MPt),
      jetTrunc N (fun s => preEvalGraph Y (false,false) (fourPointDirection j) (s,x)) =
      jetTrunc N (fun s => preEvalGraph (B.Y p) (false,false) (fourPointDirection j) (s,x)) := by
    have ins : ContinuousAt (fun x : MPt => (x,fourPointDirection j)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hx : ((0:MPt),fourPointDirection j) ∈ StoredSkyCore (.graphBeforeEvaluation (false,false)) :=
      ⟨rfl,fourPointAngleBound j⟩
    exact ins.tendsto.eventually ((read _ _ hx).symm.trans (pre _ _ hx))
  obtain ⟨_,bw,_⟩ := storedEvaluationAndGraphJets comp res N Y (B.Y p) lf lc four (false,false)
    (fourPointDirection 0) (fourPointAngleBound 0) (four 0)
  have hrF := dom.1
  have hrB := domB.1
  intro i s x hx
  rcases x with ⟨x,q⟩
  obtain ⟨rfl,hq⟩ := hx
  obtain ⟨auF,auC,ev⟩ := raw i q hq
  let b : MPt × K5Dir := (0,q)
  have fstT : Tendsto (fun z : ℂ × (MPt × K5Dir) => z.1) (𝓝 ((0:ℂ),b)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have ptT : Tendsto (fun z : ℂ × (MPt × K5Dir) => z.2.1) (𝓝 ((0:ℂ),b)) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto
  have relF : ∀ᶠ z : ℂ × (MPt × K5Dir) in 𝓝 ((0:ℂ),b),
      preEvaluationOldAngle (Y z.1) i (storedEval (Y z.1) true z.2.1) z.2.2 =
        fun j => Y z.1 (.graphDirectionInverse i j) z.2 := by
    filter_upwards [fstT.eventually fcharts, ptT.eventually (ball_mem_nhds (0:MPt) hrF)] with z hc hz
    funext j
    show Y z.1 (.graphDirectionInverse i j)
        (storedEval (Y z.1) false (storedEval (Y z.1) true z.2.1), z.2.2) =
      Y z.1 (.graphDirectionInverse i j) (z.2.1, z.2.2)
    rw [launchChartReturn P _ _ _ _ hc z.2.1 hz]
  have relC : ∀ᶠ z : ℂ × (MPt × K5Dir) in 𝓝 ((0:ℂ),b),
      preEvaluationOldAngle (B.Y p z.1) i (storedEval (B.Y p z.1) true z.2.1) z.2.2 =
        fun j => B.Y p z.1 (.graphDirectionInverse i j) z.2 := by
    filter_upwards [fstT.eventually bcharts, ptT.eventually (ball_mem_nhds (0:MPt) hrB)] with z hc hz
    funext j
    show B.Y p z.1 (.graphDirectionInverse i j)
        (storedEval (B.Y p z.1) false (storedEval (B.Y p z.1) true z.2.1), z.2.2) =
      B.Y p z.1 (.graphDirectionInverse i j) (z.2.1, z.2.2)
    rw [launchChartReturn P _ _ _ _ hc z.2.1 hz]
  have dir := storedDirectionJets_after_fourEvaluation comp N i q Y (B.Y p)
    (fun t => preEvaluationOldAngle (Y t.1) i t.2.1 t.2.2)
    (fun t => preEvaluationOldAngle (B.Y p t.1) i t.2.1 t.2.2)
    lf.inverseOrigin (lf.evalAnalytic true) (lc.evalAnalytic true) auF auC bw
    (ev.mono fun _ h => h.1) relF relC
  exact (read (.graphDirectionInverse i s) (0,q) ⟨rfl,hq⟩).trans (dir.mono fun _ h => h s)

/-- The card `T_6_3_launch_pre_evaluation_group`. -/
theorem S_6_3_launch_pre_evaluation_group_v1
    (h1 : T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart)
    (h2 : T_6_3_four_point_angle_bound)
    (h3 : T_6_3_launch_finite_read_germ)
    (h4 : T_6_3_launch_four_evaluation_laws_of_normalizer)
    (h5 : T_6_3_launch_seed_of_central_direction)
    (h6 : T_6_3_stored_direction_jets_after_four_evaluation)
    (h7 : T_6_3_stored_evaluation_and_graph_jets)
    (h8 : T_6_3_launch_material_position)
    (h9 : T_6_3_launch_moser_group)
    (h10 : T_6_3_launch_joint_finite_metric_from_storage)
    (h11 : T_6_jet_multivariate_comp_vec)
    (h12 : T_6_jet_trunc_residue)
    (h13 : T_6_jet_trunc_ring_hom)
    (h14 : T_4_2_sky_branch)
    (h15 : T_4_2_hit_estimates)
    (h16 : T_4_2_sky_glue) :
    T_6_3_launch_pre_evaluation_group := by
  unfold T_6_3_launch_pre_evaluation_group
  exact @launchPreEvaluationGroupSlices (fun _ _ _ _ _ _ _ => h1) h2 h3 h4 h5 (fun _ => h6) (fun _ _ => h7) h8 h9 h10 h11 h12 h13 h14 h15 h16

end ProjectiveTwistorEinsteinGerms.Cards
